-- M04 Shift and divisor tests for residual primes

-- M04.1 Ordinary and reflected shifts
import ErdosStraus.ShiftExamples
import ErdosStraus.ShiftSix
import ErdosStraus.ShiftedValuation
import ErdosStraus.ThirdShiftFamily

-- M04.2 Additional cofactor tests and their exact scope
import ErdosStraus.ThreeShiftFrontier
import ErdosStraus.PrimeFrontierExtension
import ErdosStraus.CompositeShiftExample
import ErdosStraus.PrimeParameterExtension

-- M04.3 Nested divisors and the class 13 modulo 16
import ErdosStraus.PrimeDivisorChildren
import ErdosStraus.DivisorClassTest

-- M04.4 Minimum quartets when the triple test fails
import ErdosStraus.PrimeMinimumSeparation

-- M04.T Exhibit a minimum quartet when a triple at the same denominator fails
-- check computations/check-prime-minimum-separation.py
section
open ErdosStraus ErdosStraus.PrimeMinimumQuartet

-- At the same minimum first denominator, a quartet can exist while a triple fails.
example {x : ℕ} (even : 2 ∣ x) (hp : (1 + 5*x^2).Prime)
    (large : 1009 < 1 + 5*x^2) (hd : 1009 ∣ x^2 + 1) :
    let p := 1 + 5*x^2
    MinimumQuartet p ∧ ¬ ∃ ds : List ℕ, ds.length = 2 ∧ (∀ d ∈ ds, 0 < d) ∧
      (5 : ℚ) / p = unitSum ((p / 5 + 1) :: ds) := by
  obtain ⟨quartet, _, noTriple⟩ := quadratic_prime_separation even hp large hd
  exact ⟨quartet, noTriple⟩
end

#print axioms ErdosStraus.failure_shifted_five_divisors
#print axioms ErdosStraus.ShiftExamples.first_prime
#print axioms ErdosStraus.ShiftExamples.second_prime
#print axioms ErdosStraus.ShiftExamples.cofactor_prime
#print axioms ErdosStraus.failure_shifted_six_prime_factors
#print axioms ErdosStraus.shifted_prime_power
#print axioms ErdosStraus.smooth_shift_targets
#print axioms ErdosStraus.targets_iff_two_shift_primes
#print axioms ErdosStraus.third_shift_family_in_every_progression
#print axioms ErdosStraus.quadratic_many_quartets_of_residue_divisors
#print axioms ErdosStraus.card_binaryCompletions
#print axioms ErdosStraus.targets_iff_three_shift_primes
#print axioms ErdosStraus.prime_181_fixed_first_exception
#print axioms ErdosStraus.targets_iff_four_shift_primes
#print axioms ErdosStraus.Nineteen.binary_four_iff
#print axioms ErdosStraus.nineteen_separates_20521
#print axioms ErdosStraus.PrimeQuadraticSieve.prime_value_mod_90
#print axioms ErdosStraus.PrimeQuadraticSieve.no_fixed_first_factors_of_mod_90
#print axioms ErdosStraus.PrimeQuadraticSieve.card_forbidden
#print axioms ErdosStraus.PrimeQuadraticSieve.sieve_dimension_census
#print axioms ErdosStraus.CompositeShift.fourteen_pair
#print axioms ErdosStraus.CompositeShift.twentyFour_pair
#print axioms ErdosStraus.CompositeShift.two_class_example
#print axioms ErdosStraus.targets_iff_composite_shift_primes
#print axioms ErdosStraus.PrimeDivisorChildren.targets_iff_divisor_survivors
