import ErdosStraus.DivisorAverages
import ErdosStraus.CharacterContraction
import ErdosStraus.DivisorFourier
import ErdosStraus.QuadraticDensityOperations

namespace ErdosStraus.QuadraticDensity

/-- On almost every index, each prescribed unit class modulo a divisor of c
contains at least L distinct prime factors of the denominator sequence. -/
def FrequentPrimeFactors (c : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ s : ℕ, s ∣ c → ∀ u L : ℕ, u.Coprime s →
    DensityOne (fun j => ∃ T : Finset ℕ, T.card = L ∧ ∀ q ∈ T,
      q.Prime ∧ q ≡ u [MOD s] ∧ q ∣ V j)

theorem frequentPrimeFactors_of_quadratic (c A M B : ℕ) (V : ℕ → ℕ) (hc : Odd c)
    (hM : 0 < M) (hcarry : ∀ j q : ℕ, q.Prime → B < q →
      q ∣ (A+M*j)^2+2 → q ∣ V j) : FrequentPrimeFactors c V := by
  intro s hs u L hu
  apply (density_one_prime_factors_in_class_above s u A M L B (hc.of_dvd_nat hs) hu hM).mono
  rintro j ⟨T,ht,hT⟩
  refine ⟨T,ht,?_⟩
  intro q hq
  obtain ⟨hp,hr,hd,hb⟩ := hT q hq
  exact ⟨hp,hr,hcarry j q hp hb hd⟩

private theorem average_small_in_density (c m : ℕ) (V : ℕ → ℕ)
    (hm' : 0 < m) (hm : m ∣ c) (hV : ∀ j, 0 < V j) (hf : FrequentPrimeFactors c V)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    DensityOne (fun j => ‖divisorAverage χ (V j)‖ ≤ ε) := by
  classical
  letI : NeZero m := ⟨hm'.ne'⟩
  obtain ⟨u,hu⟩ : ∃ u : (ZMod m)ˣ, χ u ≠ 1 := by
    by_contra! h
    exact hχ (MulChar.ext (fun a => by simpa using h a))
  obtain ⟨θ,_,hlt,hdec⟩ := odd_geometric_average_contraction (χ.unit_norm_eq_one u) hu
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one hε hlt
  apply (hf m hm (u:ZMod m).val L (ZMod.val_coe_unit_coprime u)).mono
  rintro j ⟨T,ht,hT⟩
  have hsub : T ⊆ (V j).primeFactors := by
    intro q hq
    obtain ⟨hp,_,hd⟩ := hT q hq
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,(hV j).ne'⟩
  refine (divisor_average_bound (hV j).ne' χ T hsub θ ?_).trans (ht ▸ hL.le)
  intro q hq e he
  have hcast : (q:ZMod m) = u := ((ZMod.natCast_eq_natCast_iff ..).mpr (hT q hq).2.1).trans
    (ZMod.natCast_zmod_val _)
  rw [hcast]
  exact hdec e he

/-- Local prime-factor abundance implies ordered divisor equidistribution. -/
theorem density_one_ordered_ratio_of_prime_factors (c : ℕ) (V m : ℕ → ℕ)
    (hcpos : 0 < c) (hV : ∀ j, 0 < V j) (hm : ∀ j, m j ∣ c)
    (hcop : ∀ j, (V j).Coprime (m j)) (hf : FrequentPrimeFactors c V)
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      |(Nat.card (BinaryCompletions (m j) (V j)) : ℝ) * (m j).totient /
        (((V j)^2).divisors.card : ℝ) - 1| ≤ η) := by
  classical
  let good (s j : ℕ) := (V j).Coprime s →
    |(Nat.card (BinaryCompletions s (V j)) : ℝ) * s.totient /
      (((V j)^2).divisors.card : ℝ) - 1| ≤ η
  have one (s : ℕ) (hs : s ∈ c.divisors) : DensityOne (good s) := by
    have hspos := Nat.pos_of_mem_divisors hs
    let chars : Finset (DirichletCharacter ℂ s) := {1}ᶜ
    let δ := η / (chars.card+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hx (χ : DirichletCharacter ℂ s) (hχ : χ ∈ chars) :
        DensityOne (fun j => ‖divisorAverage χ (V j)‖ ≤ δ) := by
      have hne : χ ≠ 1 := by simpa [chars] using hχ
      exact average_small_in_density c s V hspos (Nat.dvd_of_mem_divisors hs) hV hf χ hne hδ
    apply (DensityOne.finset_forall chars hx).mono
    intro j hj hco
    rw [card_binaryCompletions hspos (hV j) hco]
    apply (binary_divisor_fourier_bound hspos (hV j) hco).trans
    change (∑ χ ∈ chars, ‖divisorAverage χ (V j)‖) ≤ η
    calc
      _ ≤ ∑ _χ ∈ chars, δ := Finset.sum_le_sum hj
      _ = (chars.card : ℝ)*δ := by simp
      _ ≤ η := by
        have hmul : δ*((chars.card:ℝ)+1)=η := by dsimp [δ]; field_simp
        linarith
  apply (DensityOne.finset_forall c.divisors one).mono
  intro j hj
  exact hj (m j) (Nat.mem_divisors.mpr ⟨hm j,hcpos.ne'⟩) (hcop j)

/-- The ordered count for sequences retaining the large prime factors of x²+2. -/
theorem density_one_ordered_ratio (c A M B : ℕ) (V m : ℕ → ℕ) (hc : Odd c)
    (hM : 0 < M) (hV : ∀ j, 0 < V j) (hm : ∀ j, m j ∣ c)
    (hcop : ∀ j, (V j).Coprime (m j))
    (hcarry : ∀ j q : ℕ, q.Prime → B < q → q ∣ (A+M*j)^2+2 → q ∣ V j)
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      |(Nat.card (BinaryCompletions (m j) (V j)) : ℝ) * (m j).totient /
        (((V j)^2).divisors.card : ℝ) - 1| ≤ η) := by
  have hcpos : 0 < c := by obtain ⟨t,ht⟩ := hc; omega
  exact density_one_ordered_ratio_of_prime_factors c V m hcpos hV hm hcop
    (frequentPrimeFactors_of_quadratic c A M B V hc hM hcarry) hη

#print axioms density_one_ordered_ratio

end ErdosStraus.QuadraticDensity
