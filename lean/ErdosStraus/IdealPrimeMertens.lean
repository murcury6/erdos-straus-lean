import ErdosStraus.IdealPrimeHarmonicUpper

namespace ErdosStraus.IdealPrimeHarmonic

open Filter Topology

variable (K : Type*) [Field K] [NumberField K]

/-- The reciprocal sum over prime ideals up to norm X is asymptotic to
log log X for every number field. -/
theorem tendsto_prime_ideal_harmonic_ratio :
    Tendsto (fun X : ℕ => (∑ P∈primes K X, weight K P) / Real.log (Real.log X))
      atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,hC⟩ := eventually_prime_ideal_harmonic_lower_additive K
  have hhalf : 0<ε/2 := half_pos hε
  have ht : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC, eventually_prime_ideal_harmonic_upper K hhalf,
    ht.eventually_gt_atTop 0,ht.eventually_gt_atTop (C/(ε/2))] with X hlo hhi hpos hlarge
  rw [Real.dist_eq,abs_lt]
  have hCsmall := (div_lt_iff₀ hhalf).mp hlarge
  have hupper := (div_le_iff₀ hpos).mpr hhi
  have hlower : 1-ε/2 < (∑ P∈primes K X, weight K P) / Real.log (Real.log X) := by
    apply (lt_div_iff₀ hpos).mpr
    nlinarith only [hCsmall,hlo]
  constructor <;> linarith

#print axioms tendsto_prime_ideal_harmonic_ratio

end ErdosStraus.IdealPrimeHarmonic
