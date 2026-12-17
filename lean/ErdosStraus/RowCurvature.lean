import ErdosStraus.PrimePositionAnyPowerCounts

namespace ErdosStraus.RowCurvature

open Finset PrimePositionAnyPowerCounts PrimePositionBiasCylinder
open PrimePositionObservedSpectrum PrimePositionRowSpectrum PrimePositionCounts

private theorem expand_product {α : Type*} (s : Finset α) (f : α → ℚ) (u : ℚ) :
    (∏ q ∈ s, (1 + f q * u)) =
      ∑ T ∈ s.powerset, u ^ T.card * ∏ q ∈ T, f q := by
  classical
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]

/-- Half the second forward difference, expressed using products of at least two slopes. -/
noncomputable def curvature {α : Type*} (s : Finset α) (f : α → ℚ) : ℚ :=
  ∑ T ∈ s.powerset with 2 ≤ T.card, ((2 : ℚ) ^ T.card - 2) / 2 * ∏ q ∈ T, f q

theorem product_curvature {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∏ q ∈ s, (1 + f q * 2)) - 2 * (∏ q ∈ s, (1 + f q * 1)) +
      (∏ q ∈ s, (1 + f q * 0)) = 2 * curvature s f := by
  classical
  rw [expand_product, expand_product, expand_product, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  unfold curvature
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  split_ifs with h
  · simp [zero_pow (by omega : T.card ≠ 0)]
    ring
  · have hh : T.card = 0 ∨ T.card = 1 := by omega
    rcases hh with hh | hh <;> simp [hh]
    all_goals ring

noncomputable def rowCurvature (r x : ℕ) : ℚ :=
  curvature (splitSupport r) (fun q => localSlope (r.factorization q) (x.factorization q))

theorem readout_curvature (r x : ℕ) :
    readout r x 2 - 2 * readout r x 1 + readout r x 0 = 2 * rowCurvature r x := by
  simpa only [readout_prod, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, rowCurvature] using
    (product_curvature (splitSupport r) (fun q => localSlope (r.factorization q) (x.factorization q)))

private theorem slope_nonneg (e v : ℕ) : 0 ≤ localSlope e v := by
  unfold localSlope
  positivity

theorem rowCurvature_nonneg (r x : ℕ) : 0 ≤ rowCurvature r x := by
  classical
  unfold rowCurvature curvature
  apply Finset.sum_nonneg
  intro T hT
  have hcard := (Finset.mem_filter.mp hT).2
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 1 ≤ T.card)
  rw [pow_one] at hpow
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpow) (by norm_num))
    (Finset.prod_nonneg fun q _ => slope_nonneg _ _)

/-- A first observation within ε of one forces the second difference below ε².
The constant is uniform in the number of primes and their valuations. -/
theorem readout_near_flat_bound {r x : ℕ} {ε : ℚ} (flat : readout r x 1 ≤ 1 + ε) :
    2 * rowCurvature r x ≤ ε ^ 2 := by
  have first : 1 ≤ readout r x 1 := by
    simp only [readout_prod, Nat.cast_one, mul_one]
    calc
      (1 : ℚ) = ∏ _q ∈ splitSupport r, (1 : ℚ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
        (fun q _ => by linarith [slope_nonneg (r.factorization q) (x.factorization q)])
  have second : readout r x 2 ≤ (readout r x 1) ^ 2 := by
    simp only [readout_prod, Nat.cast_ofNat, Nat.cast_one, mul_one, ← Finset.prod_pow]
    apply Finset.prod_le_prod
    · intro q _
      linarith [slope_nonneg (r.factorization q) (x.factorization q)]
    · intro q _
      nlinarith [sq_nonneg (localSlope (r.factorization q) (x.factorization q))]
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr first)
    (show readout r x 1 - 1 ≤ ε by linarith) 2
  have h0 : readout r x 0 = 1 := by simp [readout_prod]
  rw [← readout_curvature, h0]
  linarith only [second, hsq]

/-- For every witnessed row, the first three signed discrepancy ratios measure the curvature. -/
theorem observed_curvature {t r N p x : ℕ} (R : Row t r N p x) (hN : 2 ≤ N) :
    observed r N p x 2 - 2 * observed r N p x 1 + observed r N p x 0 =
      2 * rowCurvature r x := by
  rw [observed_eq_readout R hN, observed_eq_readout R (by omega : 1 ≤ N),
    observed_eq_readout R (Nat.zero_le N)]
  exact readout_curvature r x

theorem observed_near_flat_bound {t r N p x : ℕ} {ε : ℚ} (R : Row t r N p x)
    (hN : 2 ≤ N) (flat : observed r N p x 1 ≤ 1 + ε) :
    let d := observed r N p x 2 - 2 * observed r N p x 1 + observed r N p x 0
    0 ≤ d ∧ d ≤ ε ^ 2 := by
  dsimp only
  rw [observed_curvature R hN]
  rw [observed_eq_readout R (by omega : 1 ≤ N)] at flat
  exact ⟨mul_nonneg (by norm_num) (rowCurvature_nonneg _ _), readout_near_flat_bound flat⟩

/-- The second difference measured in each individual raw count is its endpoint
count times twice the same curvature. This formulation includes zero endpoints. -/
theorem gap_three_raw_curvature {r N p x : ℕ} (rc : r % 3 = 1)
    (split : ∀ q ∈ r.primeFactors, q % 3 = 1) (pc : p % 3 = 2) (hp : p.Prime)
    (big : 3 < p) (edge : (4 * r ^ N) * x = p + 3) (hN : 2 ≤ N) :
    let A := fun i => (typeICount (4 * r ^ (N - i)) p (r ^ i * x) : ℚ)
    let B := fun i => (typeIICount (4 * r ^ (N - i)) p (r ^ i * x) : ℚ)
    (A 2 - 2 * A 1 + A 0 = 2 * rowCurvature r x * A 0) ∧
    (B 2 - 2 * B 1 + B 0 = 2 * rowCurvature r x * B 0) := by
  let R := gap_three_row rc pc edge hp big
  have h (i : ℕ) (hi : i ≤ N) : scales r N p x i (readout r x i) :=
    (scales_iff_observed (t := 0) rc split pc hp big edge
      (fun _ hj => by omega) hi _).mpr (observed_eq_readout R hi)
  have h0 := h 0 (Nat.zero_le N)
  have h1 := h 1 (by omega)
  have h2 := h 2 hN
  dsimp only
  constructor
  · rw [h2.1, h1.1, h0.1, ← readout_curvature]
    simp [readout_prod]
    ring
  · rw [h2.2, h1.2, h0.2, ← readout_curvature]
    simp [readout_prod]
    ring

#print axioms product_curvature
#print axioms observed_curvature
#print axioms observed_near_flat_bound
#print axioms gap_three_raw_curvature

end ErdosStraus.RowCurvature
