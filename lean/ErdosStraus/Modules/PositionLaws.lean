-- M11 Frequencies at the first three positions

-- M11.1 Classify gap seven and count positive solutions
import ErdosStraus.PrimePositionCubicSymmetry
import ErdosStraus.PrimePositionHalfDensity
import ErdosStraus.PrimePositionPositiveHalf
import ErdosStraus.PrimePositionSevenGCD

-- M11.2 The joint law at the first two positions
import ErdosStraus.PrimePositionThreeEighths

-- M11.3 Gaps nine and eleven and bounds for the third position
import ErdosStraus.PrimePositionQuinticSymmetry
import ErdosStraus.PrimePositionElevenLower
import ErdosStraus.PrimePositionSixteenPercent
import ErdosStraus.PrimePositionNineGCDDensity
import ErdosStraus.PrimePositionThirdBounds

-- M11.4 Stabilizers and powers of three
import ErdosStraus.PrimePositionStabilizer
import ErdosStraus.PrimePositionThreePowerLaw
import ErdosStraus.PrimePositionThreePowerErrors

-- M11.T Recover frequency 3/8 at the second position among all primes
-- check computations/check-first-two-doubling.py
-- check computations/check-third-position-laws.py
-- check computations/check-gap-eleven-density.py
-- check computations/check-seven-gcd-densities.py
section
open Filter ErdosStraus.PrimeDensityDiagonal ErdosStraus.PrimePositionCounts

-- Check the second position through the public counts themselves.
example : Tendsto (primeShare (fun p =>
    typeICount 4 p (p / 4 + 2) = 2 * typeIICount 4 p (p / 4 + 2))) atTop (nhds (3 / 8)) :=
  ErdosStraus.PrimePositionThreeEighths.second_doubles_three_eighths
end

#print axioms ErdosStraus.PrimePositionCubicClassification.classified_of_mark
