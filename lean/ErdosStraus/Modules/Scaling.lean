-- M13 Scaling and primitive solutions

-- M13.1 Recover the primitive scale and count the lifts
import ErdosStraus.PrimitiveScaleCounts
import ErdosStraus.ScaledDivisorCount

-- M13.2 Amplification on progressions and the model at thirteen
import ErdosStraus.ScaleAmplificationDensity
import ErdosStraus.ScaleThirteen
import ErdosStraus.ScaleThirteenDivisors
import ErdosStraus.GapSupportedScales

-- M13.3 Compare scaled runs with adjacent denominators
import ErdosStraus.PrimeRunScaleContrast
import ErdosStraus.ManyNearFirstDenominators

-- M13.T Check the number of completions at a prescribed scaled denominator
-- check computations/check-scaled-completions.py
section
open ErdosStraus.PrimePositionCounts

-- Even when scaling by a multiple of 13, the Type II count stays one.
example (s : ℕ) (hs : 0 < s) : typeIICount 4 (13 * (13 * s)) (4 * (13 * s)) = 1 :=
  ErdosStraus.ScaleThirteen.both_at_every_scale (by positivity)
end

#print axioms ErdosStraus.PrimePositionScaleCounts.isTypeI_scale_iff
#print axioms ErdosStraus.PrimePositionScaleCounts.typeIScaleEquiv
#print axioms ErdosStraus.PrimePositionScaleCounts.typeIIScaleEquiv
#print axioms ErdosStraus.ScaledPrimeRunWitness.ManyStrictFirst.strictFirst
#print axioms ErdosStraus.ScaledPrimeRunWitness.scaled_position_identity
