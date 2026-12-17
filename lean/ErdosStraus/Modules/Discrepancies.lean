-- M15 Discrepancy transfer across numerators

-- M15.1 Opposite signs, joint valuations and weighted counts
import ErdosStraus.PrimePositionOppositeBias
import ErdosStraus.PrimePositionBiasCylinder
import ErdosStraus.PrimePositionDyadicWeight

-- M15.2 Single ratios, pairs of gaps and ordered blocks
import ErdosStraus.PrimePositionGapThreeRatio
import ErdosStraus.PrimePositionRatioPairs
import ErdosStraus.PrimePositionGapPhases

-- M15.3 Power patterns for both counts separately
import ErdosStraus.PrimePositionPerfectPowerCounts

-- M15.T Retain density 1/8 with a positive logarithmic count threshold
-- check computations/check-paired-discrepancies.py
section
open Filter ErdosStraus.PrimeDensityDiagonal ErdosStraus.PrimePositionOppositeBias

-- At gap three a positive logarithmic threshold retains density one eighth.
example : ∃ e : ℝ, 0 < e ∧ Tendsto (primeShare (paired 0 e)) atTop (nhds (1 / 8)) :=
  opposite_eighth 0
end

#print axioms ErdosStraus.PrimePositionPerfectPowerCounts.count_rows_exact_density
#print axioms ErdosStraus.PrimePositionGapPhases.phase_density
