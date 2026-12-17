import ErdosStraus.QuadraticWitness
import ErdosStraus.FiniteSieve
import ErdosStraus.ReciprocalSieve

namespace ErdosStraus
namespace QuadraticDensity

noncomputable def countWhere (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical exact ((Finset.range X).filter P).card

theorem countWhere_eq (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    countWhere P X = ((Finset.range X).filter P).card := by
  unfold countWhere
  apply congrArg Finset.card
  ext j
  simp

/-- Eventually at most an ε fraction of the first X indices fail P. -/
def ErrorAtMost (P : ℕ → Prop) (ε : ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, (countWhere (fun j => ¬ P j) X : ℝ) ≤ ε*X

def DensityOne (P : ℕ → Prop) : Prop := ∀ ε : ℝ, 0 < ε → ErrorAtMost P ε

theorem ErrorAtMost.mono {P R : ℕ → Prop} {ε : ℝ}
    (hP : ErrorAtMost P ε) (h : ∀ j, P j → R j) : ErrorAtMost R ε := by
  classical
  obtain ⟨X₀,h₀⟩ := hP
  refine ⟨X₀,fun X hX => le_trans ?_ (h₀ X hX)⟩
  have sub : ((Finset.range X).filter (fun j => ¬ R j)) ⊆
      ((Finset.range X).filter (fun j => ¬ P j)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
      fun hp => (Finset.mem_filter.mp hj).2 (h j hp)⟩
  simp only [countWhere_eq]
  exact_mod_cast Finset.card_le_card sub

theorem ErrorAtMost.inter {P R : ℕ → Prop} {ε δ : ℝ}
    (hP : ErrorAtMost P ε) (hR : ErrorAtMost R δ) :
    ErrorAtMost (fun j => P j ∧ R j) (ε+δ) := by
  classical
  obtain ⟨X₁,h₁⟩ := hP
  obtain ⟨X₂,h₂⟩ := hR
  refine ⟨max X₁ X₂,fun X hX => ?_⟩
  have hs : ((Finset.range X).filter (fun j => ¬ (P j ∧ R j))) ⊆
      ((Finset.range X).filter (fun j => ¬ P j)) ∪ ((Finset.range X).filter (fun j => ¬ R j)) := by
    intro j hj
    simp only [Finset.mem_filter,Finset.mem_union] at hj ⊢
    by_cases hp : P j
    · exact Or.inr ⟨hj.1,fun hr => hj.2 ⟨hp,hr⟩⟩
    · exact Or.inl ⟨hj.1,hp⟩
  have hn := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hn' : countWhere (fun j => ¬(P j ∧ R j)) X ≤
      countWhere (fun j => ¬P j) X + countWhere (fun j => ¬R j) X := by
    simp only [countWhere_eq]
    exact hn
  have hb := add_le_add (h₁ X ((le_max_left ..).trans hX)) (h₂ X ((le_max_right ..).trans hX))
  rw [add_mul]
  exact le_trans (by exact_mod_cast hn') hb

private theorem bounded_local_witness (P : ℕ → ℕ → Prop) (Q a M B : ℕ)
    (hQ : 0 < Q) (ha : a < Q) (hcop : a.Coprime Q)
    (hlocal : ∀ q : ℕ, q.Prime → q%Q=a → M < q →
      ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → P j q)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℕ, ErrorAtMost (fun j =>
      ∃ q : ℕ, B < q ∧ q ≤ C ∧ P j q) ε := by
  classical
  obtain ⟨S,hS,hprod⟩ := exists_small_prime_avoidance_product Q a (max B M)
    hQ ha hcop (half_pos hε)
  have hres (q : ℕ) (hq : q ∈ S) : ∃ b : ℕ, ∀ j : ℕ, j%q = b%q → P j q := by
    obtain ⟨hp,ha',hsize⟩ := hS q hq
    exact hlocal q hp ha' ((le_max_right ..).trans_lt hsize)
  let b (q : ℕ) := if hq : q ∈ S then (hres q hq).choose else 0
  have hb (q : ℕ) (hq : q ∈ S) (j : ℕ) (hj : j%q = b q % q) :=
    (hres q hq).choose_spec j (by simpa [b,hq] using hj)
  obtain ⟨X₀,h₀⟩ := eventually_count_avoiding_prime_residues S (fun q hq => (hS q hq).1)
    b (half_pos hε)
  refine ⟨S.sup id,X₀,fun X hX => ?_⟩
  have hs : ((Finset.range X).filter (fun j => ¬ ∃ q : ℕ,
      B < q ∧ q ≤ S.sup id ∧ P j q)) ⊆
      ((Finset.range X).filter (fun j => ∀ q ∈ S, j%q ≠ b q % q)) := by
    intro j hj
    obtain ⟨hjX,hn⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjX,fun q hq hjq => hn
      ⟨q,(le_max_left ..).trans_lt (hS q hq).2.2,Finset.le_sup (f:=id) hq,hb q hq j hjq⟩⟩
  apply le_trans (b := ((((Finset.range X).filter
    (fun j => ∀ q ∈ S, j%q ≠ b q % q)).card : ℕ) : ℝ))
  · simp only [countWhere_eq]
    exact_mod_cast Finset.card_le_card hs
  · exact (h₀ X hX).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private theorem bounded_many_witnesses (P : ℕ → ℕ → Prop)
    (one : ∀ B : ℕ, ∀ {ε : ℝ}, 0 < ε → ∃ C : ℕ, ErrorAtMost (fun j =>
      ∃ q : ℕ, B < q ∧ q ≤ C ∧ P j q) ε) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ErrorAtMost (fun j => ∃ T : Finset ℕ, T.card = L ∧
      ∀ q ∈ T, q ≤ C ∧ P j q) ε := by
  classical
  induction L generalizing ε with
  | zero =>
    refine ⟨0,0,fun X _ => ?_⟩
    have h (j : ℕ) : ∃ T : Finset ℕ, T.card = 0 ∧ ∀ q ∈ T, q ≤ 0 ∧ P j q :=
      ⟨∅,by simp,by simp⟩
    simpa [countWhere,h] using (mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) X))
  | succ L ih =>
    obtain ⟨C,hC⟩ := ih (half_pos hε)
    obtain ⟨D,hD⟩ := one C (half_pos hε)
    refine ⟨max C D,?_⟩
    rw [← add_halves ε]
    apply (hC.inter hD).mono
    rintro j ⟨⟨T,ht,hT⟩,q,hqC,hqD,hq⟩
    have hqT : q ∉ T := fun h => (Nat.not_le_of_lt hqC) (hT q h).1
    refine ⟨insert q T,by simp [hqT,ht],?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hqD.trans (le_max_right ..),hq⟩
    · exact ⟨(hT p hp).1.trans (le_max_left ..),(hT p hp).2⟩

/-- A reduced class of primes with one locally sufficient index residue per
prime supplies arbitrarily many independent witnesses for almost every index. -/
theorem density_one_many_local_witnesses (P : ℕ → ℕ → Prop) (Q a B L : ℕ)
    (hQ : 0 < Q) (ha : a < Q) (hcop : a.Coprime Q)
    (hlocal : ∀ q : ℕ, q.Prime → q%Q=a → B < q →
      ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → P j q) :
    DensityOne (fun j => ∃ T : Finset ℕ, T.card = L ∧ ∀ q ∈ T, P j q) := by
  intro ε hε
  obtain ⟨C,hC⟩ := bounded_many_witnesses P (fun t =>
    bounded_local_witness P Q a B t hQ ha hcop hlocal) L hε
  apply hC.mono
  rintro j ⟨T,ht,hT⟩
  exact ⟨T,ht,fun q hq => (hT q hq).2⟩

/-- Every reduced residue class of an odd modulus contains arbitrarily many
distinct prime factors of x²+2 for almost every parameter in every progression. -/
theorem density_one_prime_factors_in_class (c u A M L : ℕ)
    (hc : Odd c) (hu : u.Coprime c) (hM : 0 < M) :
    DensityOne (fun j => ∃ T : Finset ℕ, T.card = L ∧ ∀ q ∈ T,
      q.Prime ∧ q ≡ u [MOD c] ∧ q ∣ (A+M*j)^2+2) := by
  let P (j q : ℕ) := q.Prime ∧ q ≡ u [MOD c] ∧ q ∣ (A+M*j)^2+2
  have hcp : 0 < c := by obtain ⟨t,ht⟩ := hc; omega
  have hco : Nat.Coprime 8 c := (Nat.coprime_pow_left_iff (n:=3) (by decide) 2 c).mpr
    hc.coprime_two_left
  let r := Nat.chineseRemainder hco 1 u
  have hlt : r.val < 8*c := Nat.chineseRemainder_lt_mul hco _ _ (by decide) hcp.ne'
  have hcop : r.val.Coprime (8*c) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_congr_left r.property.1 (by simp),coprime_congr_left r.property.2 hu⟩
  have localHit (q : ℕ) (hp : q.Prime) (ha : q%(8*c)=r.val) (hsize : M < q) :
      ∃ b : ℕ, ∀ j : ℕ, j%q=b%q → P j q := by
    have he : q ≡ r.val [MOD 8*c] := ha.trans (Nat.mod_eq_of_lt hlt).symm
    obtain ⟨b,hb⟩ := quadratic_witness_residue 1 1 A M q hM hsize hp
      ((he.of_mul_right c).trans r.property.1) (by simp)
    exact ⟨b,fun j hj => ⟨hp,(he.of_mul_left 8).trans r.property.2,(hb j hj).2.2⟩⟩
  exact density_one_many_local_witnesses P (8*c) r.val M L (by positivity) hlt hcop localHit

/-- On every arithmetic progression of parameters, the number of distinct
witness primes tends to infinity in density. Each gives a distinct expansion
with the same first term and a different ratio of the last two denominators. -/
theorem density_one_many_quadratic_witnesses (k d A M L : ℕ) (hk : 0 < k) (hd : 0 < d)
    (hM : 0 < M) : DensityOne (fun j => ∃ T : Finset ℕ, T.card = L ∧
      ∀ q ∈ T, QuadraticWitness k d (A+M*j) q) := by
  intro ε hε
  let c := 2*(k*d)-1
  have hkd : 0 < k*d := by positivity
  have hc : 0 < c := by dsimp [c]; omega
  have ho : Odd c := ⟨k*d-1,by dsimp [c]; omega⟩
  have hu : (c-1).Coprime c := (Nat.coprime_self_sub_left hc).mpr (by simp)
  apply (density_one_prime_factors_in_class c (c-1) A M L ho hu hM ε hε).mono
  rintro j ⟨T,ht,hT⟩
  refine ⟨T,ht,fun q hq => ?_⟩
  obtain ⟨hp,hr,hdv⟩ := hT q hq
  refine ⟨hp,Nat.modEq_zero_iff_dvd.mp ?_,hdv⟩
  simpa only [Nat.sub_add_cancel hc,Nat.ModEq,Nat.mod_self,Nat.zero_mod] using hr.add_right 1

/-- Counting the last two denominators in increasing order counts each
completion of the prescribed first term just once. -/
def HasCompletions (k n D L : ℕ) : Prop :=
  ∃ T : Finset (ℕ × ℕ), T.card = L ∧ ∀ u ∈ T,
    0 < u.1 ∧ u.1 < u.2 ∧ (k : ℚ) / n = unitSum [D,u.1,u.2]

/-- For almost every parameter there are at least L distinct unordered
completions with the specific first denominator d*(x²+2). -/
theorem density_one_many_fixed_first (k d A M L : ℕ) (hk : 0 < k) (hd : 0 < d)
    (hM : 0 < M) : DensityOne (fun j =>
      let x := A+M*j
      HasCompletions k (1+k*d*x^2) (d*(x^2+2)) L) := by
  classical
  intro ε hε
  apply (density_one_many_quadratic_witnesses k d A M L hk hd hM ε hε).mono
  rintro j ⟨T,ht,hT⟩
  choose y z hy hz hratio hs using fun q : T =>
    quadratic_witness_expansion hk hd (hT q q.property)
  let e : T ↪ (ℕ × ℕ) := ⟨fun q => (y q,z q),by
    intro a b hab
    have hey : y a = y b := congrArg Prod.fst hab
    have hez : z a = z b := congrArg Prod.snd hab
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_right (hy b)
    rw [← hey, hratio a, hez, hey, hratio b]⟩
  refine ⟨T.attach.map e,by simpa using ht,?_⟩
  intro u hu
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hu
  refine ⟨hy q,?_,hs q⟩
  change y q < z q
  rw [← hratio q]
  simpa using Nat.mul_lt_mul_of_pos_right (hT q q.property).1.one_lt (hy q)

/-- The ternary Egyptian fraction assertion for any fixed numerator holds
for a density-one set of parameters in every progression of this quadratic family. -/
theorem density_one_ternary (k d A M : ℕ) (hk : 0 < k) (hd : 0 < d) (hM : 0 < M) :
    DensityOne (fun j => Egyptian k (1+k*d*(A+M*j)^2) 3) := by
  intro ε hε
  apply (density_one_many_quadratic_witnesses k d A M 1 hk hd hM ε hε).mono
  rintro j ⟨T,ht,hT⟩
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  exact egyptian_of_quadratic_witness hk hd (hT q hq)

end QuadraticDensity
end ErdosStraus
