-- M10 Consecutive first denominators

-- M10.1 Type I and Type II witnesses
import ErdosStraus.FourPrimeShifts
import ErdosStraus.FourPrimeFourierDepth
import ErdosStraus.FourPrimeBothTypes

-- M10.2 Expanding windows and height bounds
import ErdosStraus.FourPrimeGrowingWindow
import ErdosStraus.ConsecutiveSieveHeightLaw

-- M10.3 Exact counts, divisors and character averages
import ErdosStraus.PrimePositionCounts
import ErdosStraus.ActualDivisorSpectrum
import ErdosStraus.PrimePositionPoissonKernel

-- M10.T Recover both solution types on a window of first denominators
-- check computations/check-four-prime-shifts.py
-- check computations/check-type-i-height.py
-- check computations/check-prime-position-counts.py
section
open Filter ErdosStraus.PrimeDensityDiagonal ErdosStraus.FourPrimeGrowingWindow

-- A single unbounded window controls both types with zero exceptional density.
example : ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
    Tendsto (primeShare (fun p => windowFailure (B p) p)) atTop (nhds 0) :=
  growing_window_both_types
end

#print axioms ErdosStraus.FourPrimeShifts.typeI_of_divisor
#print axioms ErdosStraus.FourPrimeShifts.typeII_of_divisor
#print axioms ErdosStraus.FourPrimeShifts.quadratic_obstruction
#print axioms ErdosStraus.FourPrimeShifts.quartic_square_target
#print axioms ErdosStraus.PrimeDensityDiagonal.increasing_windows
#print axioms ErdosStraus.FourPrimeGrowingWindow.growing_window_both_types
#print axioms ErdosStraus.ConsecutiveSieveHeight.residual_cross
#print axioms ErdosStraus.ConsecutiveSieveHeight.many_small_factors
#print axioms ErdosStraus.ConsecutiveSieveHeight.short_height_of_marks
#print axioms ErdosStraus.PrimePositionPoissonKernel.haar_word
