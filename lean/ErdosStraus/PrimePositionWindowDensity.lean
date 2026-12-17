import ErdosStraus.PrimePositionWindowModulus
import ErdosStraus.PrimePositionTriangleDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.PrimePositionWindowDensity

open Filter PrimePositionWindowModulus PrimePositionTriangleDensity PrimeDensityDiagonal
open scoped Topology

private theorem cost_asymptotic (M : ℕ) (hM : 0 < M) :
    Tendsto (fun N : ℕ => Real.log ((M*modulus N).totient) / N) atTop (𝓝 1) := by
  have little : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop)
  have const (a : ℝ) : Tendsto (fun N : ℕ => a / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using log_modulus_asymptotic.sub ((const (Real.log 2)).add little))
    (by simpa using (const (Real.log M)).add log_modulus_asymptotic)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hφ := Nat.totient_pos.mpr (Nat.mul_pos hM (modulus_pos N))
    have ht := Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (dvd_mul_left (modulus N) M))
    have natCost := (totient_cost N).trans (Nat.mul_le_mul
        (show N+1 ≤ 2*N by omega) ht)
    have hr : (modulus N : ℝ) ≤ (2*(N:ℝ)) * ((M*modulus N).totient:ℝ) := by
      exact_mod_cast natCost
    have pos : (0:ℝ) < modulus N := by exact_mod_cast modulus_pos N
    have posφ : (0:ℝ) < (M*modulus N).totient := by exact_mod_cast hφ
    have hx := Real.log_le_log pos hr
    rw [Real.log_mul (by positivity) posφ.ne',Real.log_mul (by norm_num) hn.ne'] at hx
    rw [← add_div,← sub_div]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith
  · filter_upwards with N
    have pos := Nat.mul_pos hM (modulus_pos N)
    have hφ := Nat.totient_pos.mpr pos
    have ht := Real.log_le_log (show (0:ℝ) < (M*modulus N).totient by exact_mod_cast hφ)
        (show ((M*modulus N).totient:ℝ) ≤ M*(modulus N:ℝ) by exact_mod_cast Nat.totient_le _)
    rw [Real.log_mul (by exact_mod_cast hM.ne') (by exact_mod_cast (modulus_pos N).ne')] at ht
    simpa [add_div] using div_le_div_of_nonneg_right ht (Nat.cast_nonneg N)

/-- The density of a specified class carrying the entire window has a sharp
first-order exponential rate as the product cutoff increases. -/
theorem identity_class_density_rate (M : ℕ) (hM : 0<M) :
    Tendsto (fun N : ℕ => Real.log (1/((M*modulus N).totient:ℝ)) / N)
      atTop (𝓝 (-1)) := by
  simpa [one_div,neg_div] using (cost_asymptotic M hM).neg

/-- For each cutoff the class density above is attained with polylogarithmically
many strict completions of both types at every eligible numerator-position pair. -/
theorem identity_class_rich_density (M H : ℕ) (hM : 0<M) :
    ∃ e : ℝ, 0<e ∧ Tendsto (primeShare (fun p =>
      p ≡ 1 [MOD M*modulus (H+2)] ∧ TriangleRich H e p)) atTop
        (𝓝 (1/((M*modulus (H+2)).totient:ℝ))) := by
  apply triangle_density (Nat.mul_pos hM (modulus_pos _))
  intro n hn hb
  exact (dvd_modulus hn (show n<H+2 by omega)).trans (dvd_mul_left _ _)

#print axioms identity_class_density_rate
#print axioms identity_class_rich_density

end ErdosStraus.PrimePositionWindowDensity
