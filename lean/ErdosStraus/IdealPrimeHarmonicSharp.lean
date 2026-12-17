import ErdosStraus.SplitPrimeHarmonic

namespace ErdosStraus.IdealPrimeHarmonic

open NumberField Ideal Finset Filter Topology SplitPrimeFibers

variable (K : Type*) [Field K] [NumberField K]

/-- Squaring the prime-ideal reciprocal makes its partial sums uniformly
bounded. Each rational prime supports at most the field degree many terms. -/
theorem prime_ideal_squared_weights_le (X : ℕ) :
    ∑ P∈primes K X, (weight K P)^2 ≤
      (Module.finrank ℚ K:ℝ)*(∑' p : ℕ, ((p:ℝ)^2)⁻¹) := by
  classical
  let S := primes K X
  let T := S.image (below K)
  have hS (P : Ideal (𝓞 K)) (hP : P∈S) : P.IsPrime ∧ P≠⊥ := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hP
    exact ⟨h2,((mem_bounded K).mp h1).2⟩
  have point (P : Ideal (𝓞 K)) (hP : P∈S) :
      (weight K P)^2 ≤ (((below K P:ℕ):ℝ)^2)⁻¹ := by
    obtain ⟨hp,hn⟩ := hS P hP
    have hpos : (0:ℝ)<(below K P:ℕ) := by exact_mod_cast (below_prime K hp hn).pos
    have hle : below K P ≤ absNorm P := by
      rcases norm_eq_or_sq_le K hp hn with he|he
      · exact he.ge
      · exact (Nat.le_self_pow (by decide : 2≠0) _).trans he
    dsimp [weight]; rw [inv_pow]
    apply inv_anti₀ (sq_pos_of_pos hpos)
    gcongr
  calc
    _ ≤ ∑ P∈S, (((below K P:ℕ):ℝ)^2)⁻¹ := sum_le_sum point
    _ = ∑ p∈T, ∑ P∈S with below K P=p, ((p:ℝ)^2)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to' (fun _ hI => mem_image_of_mem (below K) (s:=S) hI)
        (fun p : ℕ => ((p:ℝ)^2)⁻¹)).symm
    _ ≤ ∑ p∈T, (Module.finrank ℚ K:ℝ)*((p:ℝ)^2)⁻¹ := by
      apply sum_le_sum; intro p hp
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hp
      rw [sum_const,nsmul_eq_mul]
      have hf := selected_fiber_le K S hS _ (below_prime K (hS P hP).1 (hS P hP).2)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)).sum_le_tsum T (fun _ _ => by positivity)

/-- A coefficient-one lower bound for the reciprocal prime-ideal sum,
with an additive error depending only on the number field. -/
theorem eventually_prime_ideal_harmonic_lower_additive :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, Real.log (Real.log X)-C ≤ ∑ P∈primes K X, weight K P := by
  classical
  obtain ⟨a,ha,hA⟩ := eventually_ideal_harmonic_lower K
  let D : ℝ := (Module.finrank ℚ K:ℝ)*(∑' p : ℕ, ((p:ℝ)^2)⁻¹)
  refine ⟨2*D-Real.log a,?_⟩
  filter_upwards [hA,eventually_gt_atTop (1:ℕ)] with X h hX
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast hX)
  have half (P : Ideal (𝓞 K)) (hp : P∈primes K X) : weight K P ≤ 1/2 := by
    obtain ⟨hB,hp'⟩ := mem_filter.mp hp
    have h1 := ((mem_bounded K).mp hB).2
    have hz : absNorm P ≠ 0 := fun he => h1 (absNorm_eq_zero_iff.mp he)
    have hn : absNorm P ≠ 1 := fun he => hp'.ne_top (absNorm_eq_one_iff.mp he)
    dsimp [weight]; rw [←one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    exact_mod_cast (show 2≤absNorm P by omega)
  have hl := Real.log_le_log (mul_pos ha hlog) (h.trans (truncated_euler_bound K X))
  rw [Real.log_mul ha.ne' hlog.ne',Real.log_prod] at hl
  · have single (P : Ideal (𝓞 K)) (hp : P∈primes K X) :
        Real.log ((1-weight K P)⁻¹) ≤ weight K P+2*(weight K P)^2 := by
      have hhalf := half P hp
      have h0 := weight_nonneg K P
      have hpos : 0<1-weight K P := by linarith
      apply (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans
      rw [sub_le_iff_le_add,←one_div,div_le_iff₀ hpos]
      nlinarith only [mul_nonneg (sq_nonneg (weight K P)) (show 0≤1-2*weight K P by linarith)]
    have hsum := Finset.sum_le_sum single
    rw [sum_add_distrib,←mul_sum] at hsum
    have hsq : (∑ P∈primes K X,(weight K P)^2)≤D := prime_ideal_squared_weights_le K X
    linarith
  · intro P hP
    exact inv_ne_zero (by have := half P hP; linarith)

/-- Degree-one rational primes retain the reciprocal mass with the
reciprocal of the field degree as leading lower coefficient. -/
theorem eventually_degree_one_harmonic_lower_additive :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, Real.log (Real.log X)/(Module.finrank ℚ K:ℝ)-C ≤
      ∑ p∈range (X+1), SplitPrimeHarmonic.term K p := by
  obtain ⟨B,hB⟩ := eventually_prime_ideal_harmonic_lower_additive K
  let d : ℝ := Module.finrank ℚ K
  have hd : 0<d := by dsimp [d]; exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  let S : ℝ := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
  refine ⟨B/d+S,?_⟩
  filter_upwards [hB] with X hX
  have he := hX.trans (SplitPrimeHarmonic.prime_ideal_harmonic_le K X)
  change Real.log (Real.log X)-B ≤ d*((∑ p∈range (X+1), SplitPrimeHarmonic.term K p)+S) at he
  change Real.log (Real.log X)/d-(B/d+S)≤_
  have h := (div_le_iff₀ hd).mpr (he.trans_eq (mul_comm ..))
  rw [sub_div] at h
  linarith

#print axioms eventually_prime_ideal_harmonic_lower_additive
#print axioms eventually_degree_one_harmonic_lower_additive

end ErdosStraus.IdealPrimeHarmonic
