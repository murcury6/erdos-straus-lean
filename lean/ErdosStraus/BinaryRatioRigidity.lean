import ErdosStraus.CompositeShiftFrontier
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace ErdosStraus.BinaryRatio

/-- A binary Egyptian expansion whose larger denominator is an integer multiple of the smaller. -/
def IntegralRatio (c N : ℕ) : Prop := ∃ y d : ℕ, 0<y ∧ 0<d ∧
  (c:ℚ)/N = 1/(y:ℚ) + 1/((d*y:ℕ):ℚ)

private theorem ratio_identity {c N y d : ℕ} (hN : 0<N) (hy : 0<y) (hd : 0<d) :
    ((c:ℚ)/N = 1/(y:ℚ) + 1/((d*y:ℕ):ℚ)) ↔ c*(d*y)=N*(d+1) := by
  rw [show 1/(y:ℚ) + 1/((d*y:ℕ):ℚ) = ((d:ℚ)+1)/((d:ℚ)*y) by push_cast; field_simp]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
  rw [Nat.mul_comm (d+1) N]

/-- A chain exists exactly when the denominator itself has a divisor equal to
-1 in the residue ring of the numerator. -/
theorem integralRatio_iff_divisor {c N : ℕ} (_hc : 0<c) (hN : 0<N) (hcop : N.Coprime c) :
    IntegralRatio c N ↔ ∃ d : ℕ, d ∣ N ∧ (d:ZMod c) = -1 := by
  constructor
  · rintro ⟨y,d,hy,hd,h⟩
    have he := (ratio_identity hN hy hd).mp h
    have hc' : c∣N*(d+1) := ⟨d*y,he.symm⟩
    have hd' : d∣N*(d+1) := ⟨c*y,by rw [←he]; ring⟩
    have hcdiv : c∣d+1 := hcop.symm.dvd_mul_left.mp hc'
    have hdc : d.Coprime (d+1) := by simp
    exact ⟨d,hdc.dvd_mul_right.mp hd',eq_neg_of_add_eq_zero_left
      (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hcdiv)⟩
  · rintro ⟨d,⟨u,hu⟩,hneg⟩
    have hd : 0<d := by by_contra! h; simp [show d=0 by omega] at hu; omega
    have hupos : 0<u := by by_contra! h; simp [show u=0 by omega] at hu; omega
    have hcdiv : c∣d+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [hneg]; simp)
    obtain ⟨v,hv⟩ := hcdiv
    have hvpos : 0<v := by by_contra! h; simp [show v=0 by omega] at hv
    refine ⟨u*v,d,by positivity,hd,(ratio_identity hN (by positivity) hd).mpr ?_⟩
    rw [hu,hv]; ring

private def Involutive (c : ℕ) : Prop := ∀ u : (ZMod c)ˣ, u^2=1

private lemma involutive_descends {d c : ℕ} [NeZero c] (hd : d∣c)
    (h : Involutive c) : Involutive d := by
  intro u
  obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective hd u
  rw [← map_pow,h v,map_one]

private lemma sq_unit {c : ℕ} (h : Involutive c) {a : ZMod c} (hu : IsUnit a) : a^2=1 := by
  obtain ⟨u,rfl⟩ := hu
  exact congrArg Units.val (h u)

private theorem involutive_iff {c : ℕ} (hc : 0<c) : Involutive c ↔ c∣24 := by
  letI : NeZero c := ⟨hc.ne'⟩
  constructor
  · intro h
    have hn16 : ¬16∣c := fun hd =>
      (by decide +kernel : ¬∀ u : (ZMod 16)ˣ, u^2=1) (involutive_descends hd h)
    have hn9 : ¬9∣c := fun hd =>
      (by decide +kernel : ¬∀ u : (ZMod 9)ˣ, u^2=1) (involutive_descends hd h)
    have primes (p : ℕ) (hp : p.Prime) (hd : p∣c) : p=2 ∨ p=3 := by
      by_cases h2 : p=2
      · exact Or.inl h2
      have hco : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
      have hs := sq_unit (involutive_descends hd h) ((ZMod.isUnit_iff_coprime 2 p).mpr hco)
      have hz : ((3:ℕ):ZMod p)=0 := by push_cast at hs ⊢; linear_combination hs
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff ..).mp hz))
    apply (Nat.factorization_le_iff_dvd hc.ne' (by decide)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hd : p∣c
      · rcases primes p hp hd with rfl | rfl
        · have h4 : ¬4≤c.factorization 2 := fun he =>
            hn16 ((Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').mpr he)
          have h3 : 3 ≤ (24:ℕ).factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
          omega
        · have h2 : ¬2≤c.factorization 3 := fun he =>
            hn9 ((Nat.prime_three.pow_dvd_iff_le_factorization hc.ne').mpr he)
          have h1 : 1 ≤ (24:ℕ).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
    · rw [Nat.factorization_eq_zero_of_non_prime _ hp]; omega
  · intro hd
    exact involutive_descends hd (by decide +kernel : ∀ u : (ZMod 24)ˣ, u^2=1)

/-- For a numerator dividing 24 every solvable reduced binary equation
has a solution with integral ratio. The witnessing divisor can be taken squarefree. -/
theorem squarefree_ratio_witness {c N : ℕ} (hc : 0<c) (hN : 0<N)
    (hcop : N.Coprime c) (hd : c∣24) (he : Egyptian c N 2) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ N ∧ (d:ZMod c) = -1 := by
  obtain ⟨e,heN,hz⟩ := (CompositeShift.binary_iff_divisor hc hN hcop).mp he
  obtain ⟨d,s,hfac,hsq⟩ := Nat.sq_mul_squarefree (e*N)
  have hdvd : e*N∣N^3 := by rw [pow_succ]; exact mul_dvd_mul_right heN _
  have hD : d∣N^3 := (show d∣e*N from hfac ▸ dvd_mul_left ..).trans hdvd
  have hS : s∣N^3 := (show s∣e*N by rw [←hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _).trans hdvd
  have h := (involutive_iff hc).mpr hd
  have hsunit := sq_unit h ((ZMod.isUnit_iff_coprime ..).mpr ((hcop.pow_left 3).coprime_dvd_left hS))
  have hNunit := sq_unit h ((ZMod.isUnit_iff_coprime ..).mpr hcop)
  have heq : (s:ZMod c)^2*d=(e:ZMod c)*N := by simpa using congrArg (fun n : ℕ => (n:ZMod c)) hfac
  rw [hsunit,one_mul,hz,neg_mul,←pow_two,hNunit] at heq
  exact ⟨d,hsq,(hsq.dvd_pow_iff_dvd (by decide : 3≠0)).mp hD,heq⟩

/-- Every other numerator admits counterexamples beyond any bound even
among products of two distinct primes. Both prime factors can be chosen
arbitrarily large. -/
theorem semiprime_without_integral_ratio {c : ℕ} (hc : 0<c) (h24 : ¬c∣24) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ (p*q).Coprime c ∧
      Egyptian c (p*q) 2 ∧ ¬IntegralRatio c (p*q) := by
  letI : NeZero c := ⟨hc.ne'⟩
  obtain ⟨u,hu⟩ : ∃ u : (ZMod c)ˣ, u^2≠1 := by
    by_contra! h; exact h24 ((involutive_iff hc).mp h)
  let g := (u:ZMod c)
  have hsq : g^2≠1 := fun h => hu (Units.ext h)
  have hnot : (1:ZMod c)≠ -1 := by
    intro hh
    have hd : c∣2 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination hh)
    exact h24 (hd.trans (by decide))
  obtain ⟨p,hBp,hp,hpg⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
  obtain ⟨q,hpq,hq,hqg⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit.neg p
  change (p:ZMod c)=g at hpg
  change (q:ZMod c)= -g at hqg
  have hpc : p.Coprime c := (ZMod.isUnit_iff_coprime ..).mp (hpg.symm ▸ u.isUnit)
  have hqc : q.Coprime c := (ZMod.isUnit_iff_coprime ..).mp (hqg.symm ▸ u.isUnit.neg)
  have hco := Nat.coprime_mul_iff_left.mpr ⟨hpc,hqc⟩
  have hN := Nat.mul_pos hp.pos hq.pos
  refine ⟨p,q,hBp,hpq,hp,hq,hco,(CompositeShift.binary_iff_divisor hc hN hco).mpr ?_,?_⟩
  · refine ⟨p^2,by rw [mul_pow]; exact dvd_mul_right ..,?_⟩
    push_cast; rw [hpg,hqg]; ring
  · intro he
    obtain ⟨d,hD,hneg⟩ := (integralRatio_iff_divisor hc hN hco).mp he
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hD
    push_cast at hneg
    rcases hp.eq_one_or_self_of_dvd x hx with rfl|rfl <;> rcases hq.eq_one_or_self_of_dvd y hy with rfl|rfl
    · exact hnot (by simpa using hneg)
    · simp [hqg] at hneg; exact hsq (by rw [hneg]; simp)
    · simp [hpg] at hneg; exact hsq (by rw [hneg]; norm_num)
    · rw [hpg,hqg,mul_neg,neg_inj,←pow_two] at hneg; exact hsq hneg

/-- Exact classification of the positive numerators for which all solvable
reduced binary Egyptian equations admit an integral-ratio solution. -/
theorem universal_integral_ratio_iff_dvd_24 {c : ℕ} (hc : 0<c) :
    (∀ N : ℕ, 0<N → N.Coprime c → Egyptian c N 2 → IntegralRatio c N) ↔ c∣24 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,q,_,_,hp,hq,hco,he,hnone⟩ := semiprime_without_integral_ratio hc hn 0
    exact hnone (h _ (Nat.mul_pos hp.pos hq.pos) hco he)
  · intro hd N hN hcop he
    obtain ⟨d,_,hdN,hneg⟩ := squarefree_ratio_witness hc hN hcop hd he
    exact (integralRatio_iff_divisor hc hN hcop).mpr ⟨d,hdN,hneg⟩

#print axioms squarefree_ratio_witness
#print axioms semiprime_without_integral_ratio
#print axioms universal_integral_ratio_iff_dvd_24

end ErdosStraus.BinaryRatio
