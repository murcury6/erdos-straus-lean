-- M08 Binary exceptions and extremal profiles

-- M08.1 Integral ratios and numerator nine
import ErdosStraus.BinaryRatioRigidity
import ErdosStraus.BinaryNineExceptions

-- M08.2 Projection and extremal signed sequences
import ErdosStraus.BinaryExceptionProjection
import ErdosStraus.BinaryExceptionExtremal

-- M08.3 The adjacent denominator at gap nine
import ErdosStraus.AdjacentGapNine

-- M08.T Detect a genuine obstruction after reducing the fraction
-- check computations/check-binary-secondary-terms.py
section
open ErdosStraus

-- Reduction to 3/7 must still detect the binary obstruction.
example : ¬ Egyptian 9 21 2 := by
  intro h
  obtain ⟨q, prime, divides, residue⟩ :=
    (BinaryNine.nine_over_three_mul_iff (m := 7) (by decide) (by decide)).mp h
  have : q = 7 := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 7)).mp divides
  omega
end

#print axioms ErdosStraus.BinaryRatio.universal_integral_ratio_iff_dvd_24
#print axioms ErdosStraus.BinaryRatio.semiprime_without_integral_ratio
#print axioms ErdosStraus.BinomialShift.exact_gap_fixed_fraction_of_seed
#print axioms ErdosStraus.BinaryNine.binary_nine_iff
#print axioms ErdosStraus.BinaryNine.reduced_exception_families
#print axioms ErdosStraus.BinaryNine.nine_over_three_mul_iff
#print axioms ErdosStraus.BinaryNine.nine_over_nine_mul
#print axioms ErdosStraus.BinaryNine.binary_nine_all
#print axioms ErdosStraus.BinaryExceptionProjection.box_expansion
#print axioms ErdosStraus.BinaryExceptionProjection.quotient_box_expansion
#print axioms ErdosStraus.BinaryExceptionProjection.zero_of_mem_free_subgroup
#print axioms ErdosStraus.BinaryExceptionProjection.exception_difference_zero
#print axioms ErdosStraus.BinaryExceptionExtremal.signed_length_bound
#print axioms ErdosStraus.BinaryExceptionExtremal.same_direction_of_nonperiodic_pair
#print axioms ErdosStraus.BinaryExceptionExtremal.all_same_direction_at_maximum
#print axioms ErdosStraus.BinaryExceptionExtremal.generates_at_maximum
#print axioms ErdosStraus.BinomialShift.squarefree_residue_divisor_lower
