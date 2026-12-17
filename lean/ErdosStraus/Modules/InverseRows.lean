-- M16 Inferring exponents from observed counts

-- M16.1 Reconstruct slopes and detect ambiguous labels
import ErdosStraus.PrimePositionObservedSpectrum
import ErdosStraus.PrimePositionLabelRecovery

-- M16.2 Test entire rows and detect one-ratio false positives
import ErdosStraus.PrimePositionAllRowDensity
import ErdosStraus.PrimePositionSampleSharpness
import ErdosStraus.PrimePositionAnyPowerCounts

-- M16.3 Recover a common slope and bound the nearest failure
import ErdosStraus.PrimePositionBlindSlopeTest
import ErdosStraus.PrimePositionNearestMismatch

-- M16.4 Dependence between two gaps
import ErdosStraus.PrimePositionJointPowerGaps

-- M16.5 Curvature and upper atoms of the normalized ratio
import ErdosStraus.RowCurvature
import ErdosStraus.UpperRatioAtoms

-- M16.T Separate the adjacent joint law from the independence benchmark
-- check computations/check-inverse-rows.py
-- check computations/check-joint-power-gaps.py
section
open ErdosStraus.PrimePositionJointPowerGaps

-- Consecutive rows fall strictly below the independent-pair benchmark.
example : lagMass 1 < (4 / 5 : ℝ) ^ 2 := by
  rw [coprime_lag (by decide : Nat.Coprime 1 91)]
  norm_num
end

#print axioms ErdosStraus.PrimePositionLabelRecovery.equal_samples
#print axioms ErdosStraus.PrimePositionLabelRecovery.reciprocal_spectrum
#print axioms ErdosStraus.RowCurvature.readout_curvature
#print axioms ErdosStraus.RowCurvature.rowCurvature_nonneg
#print axioms ErdosStraus.RowCurvature.readout_near_flat_bound
#print axioms ErdosStraus.UpperRatioAtoms.factor_nonneg
#print axioms ErdosStraus.UpperRatioAtoms.factor_le_one
#print axioms ErdosStraus.UpperRatioAtoms.factor_le_five_ninths
#print axioms ErdosStraus.UpperRatioAtoms.factor_comm
#print axioms ErdosStraus.UpperRatioAtoms.normalized_observed_product
#print axioms ErdosStraus.PrimePositionJointPowerGaps.no_lag_limit
