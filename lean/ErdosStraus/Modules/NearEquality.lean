-- M17 Near equality of two solution counts

-- M17.1 Convert the threshold to a finite sum
import ErdosStraus.PrimePositionFlatTail

-- M17.2 Compare the actual Type II counts at the same prime
import ErdosStraus.PrimePositionSlowCounts

-- M17.3 Conditional law of the excess exponent
import ErdosStraus.PrimePositionFlatExcess

-- M17.4 Match the square-root lower and upper estimates
import ErdosStraus.PrimePositionFlatWindow
import ErdosStraus.PrimePositionFlatUpper

-- M17.5 Bound the size of each qualifying prime
import ErdosStraus.PrimePositionFlatHeight

-- M17.T Specialize the count law to 364/p versus 4/p and audit its decay rate
-- check computations/check-flat-row-tail.py
section
open Filter ErdosStraus.PrimePositionResidueDensity ErdosStraus.PrimePositionFlatTail
open ErdosStraus.PrimePositionSlowCounts ErdosStraus.PrimePositionFlatPrimeLimit

example : Tendsto (relative (slowII 0 1 2) (eligible 0 1)) atTop (nhds (tailMass 2)) :=
  conditional_slow_count_density 0 1 2 (by decide) (by decide)
end

#print axioms ErdosStraus.PrimePositionSlowCounts.conditional_slow_count_density
#print axioms ErdosStraus.PrimePositionFlatUpper.tailMass_isTheta
#print axioms ErdosStraus.PrimePositionFlatHeight.slow_prime_height
