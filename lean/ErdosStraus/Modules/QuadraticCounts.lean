-- M05 Quadratic families and completion counts

-- M05.1 Binary completions and residue witnesses
import ErdosStraus.BinaryCompletionCount
import ErdosStraus.QuadraticFrontier

-- M05.2 Counting by characters and passing to powers
import ErdosStraus.QuadraticCompletionLaw
import ErdosStraus.PowerSubsequence

-- M05.3 Progressions producing almost-prime candidates
import ErdosStraus.QuadraticAlmostPrimes

-- M05.T Realize arbitrary multiplicity on a quadratic progression
section
open ErdosStraus ErdosStraus.QuadraticDensity

-- The chosen progression works for every index with one fixed multiplicity.
example (L : ℕ) : ∃ B R : ℕ, 0 < R ∧ ∀ j : ℕ,
    HasCompletions 5 (1 + 5*(B + R*j)^2) ((B + R*j)^2 + 2) L := by
  obtain ⟨B, R, hR, _, _, all, _⟩ := admissible_progression_many_completions 1 L (by decide)
  exact ⟨B, R, hR, fun j => (all j).2⟩
end

#print axioms ErdosStraus.not_summable_prime_reciprocals_in_class
#print axioms ErdosStraus.QuadraticDensity.density_one_prime_factors_in_class
#print axioms ErdosStraus.QuadraticDensity.density_one_many_fixed_first
#print axioms ErdosStraus.QuadraticDensity.density_one_ternary
#print axioms ErdosStraus.density_one_many_outside_rational_menu
#print axioms ErdosStraus.QuadraticDensity.density_one_ordered_ratio
#print axioms ErdosStraus.admissible_progression_many_completions
#print axioms ErdosStraus.progression_quadratic_irreducible_int
#print axioms ErdosStraus.QuadraticDensity.quadratic_completion_asymptotic
#print axioms ErdosStraus.QuadraticDensity.all_power_degrees_completion_asymptotic
#print axioms ErdosStraus.QuadraticDensity.odd_polynomial_completion_asymptotic
#print axioms ErdosStraus.QuadraticDensity.dyadic_original_shift_asymptotic
#print axioms ErdosStraus.divisor_average_factors
#print axioms ErdosStraus.norm_local_average_le_one
