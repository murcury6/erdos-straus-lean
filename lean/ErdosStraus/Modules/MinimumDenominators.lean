-- M09 The smallest first denominator

-- M09.1 Smallest-denominator success at prime inputs
import ErdosStraus.PrimeMinimumResults

-- M09.2 Exact counts and exceptions at gap four
import ErdosStraus.GapFourAsymptotic

-- M09.3 Transfer a quantitative lower bound with its hypothesis
import ErdosStraus.SharpGapFourTransfer

-- M09.T Check the prime progression specialization of the harmonic theorem
-- check structure/verify-minimum-count-sharp-endpoint.py
section
open Filter ErdosStraus.BinomialShift

-- The harmonic result applies inside the progression 1 modulo 840.
example : ∃ ε : ℝ, 0 < ε ∧
    Tendsto (minimalPrimeHarmonicShare 5 ε 840 1 0) atTop (nhds 1) := by
  obtain ⟨ε, pos, limit⟩ := minimum_harmonic_density_one 5
  exact ⟨ε, pos, limit 840 1 0 (by decide) (by decide) (by decide)⟩
end

#print axioms ErdosStraus.PrimeGapSieve.few_shifted_factors_for_gap
#print axioms ErdosStraus.BinomialShift.simultaneous_minimum_explicit
#print axioms ErdosStraus.BinomialShift.minimum_harmonic_density_one
#print axioms ErdosStraus.BinomialShift.five_residual_minimum_at_primes
#print axioms ErdosStraus.GapFour.strictFirstCount_eq_three_mul
#print axioms ErdosStraus.GapFour.quantitative_minimum_count
#print axioms ErdosStraus.GapFour.residual_many_clusters_without_minimum
#print axioms ErdosStraus.GapFour.twice_squarefree_ratio_count
#print axioms ErdosStraus.GapFour.gapFourFamily_residual_clusters
