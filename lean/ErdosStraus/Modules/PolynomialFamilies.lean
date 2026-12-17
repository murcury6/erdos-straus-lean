-- M07 Multiplicity and polynomial families

-- M07.1 Quadratic values, prime indices and simultaneous numerators
import ErdosStraus.QuantitativeQuadratic
import ErdosStraus.QuantitativeOddPowers
import ErdosStraus.SimultaneousNumerators
import ErdosStraus.ResidualPrimeMultiplicity
import ErdosStraus.QuadraticAlmostPrimeMultiplicity
import ErdosStraus.PrimeIndexSubfamily

-- M07.2 Cubic factors, substitutions and quartic obstructions
import ErdosStraus.CubicFactorTransfer
import ErdosStraus.CubicPermutationSubstitution
import ErdosStraus.CyclotomicRatioFamilies
import ErdosStraus.QuarticSymmetry
import ErdosStraus.QuarticShiftObstruction

-- M07.3 Denominator clusters and prime squares
import ErdosStraus.QuadraticRatioClusters
import ErdosStraus.PrimeSquareGap
import ErdosStraus.ResidualRatioClusters

-- M07.4 Split primes, prescribed denominators and amplification
import ErdosStraus.ScaledFirstDenominator
import ErdosStraus.IdealPrimeMertens
import ErdosStraus.SeededFirstDenominator

-- M07.T Show that prime squares escape any fixed first-denominator gap
section
open ErdosStraus ErdosStraus.BinomialShift

-- No fixed first-denominator gap can cover all sufficiently large prime squares.
example (B A : ℕ) : ∃ p : ℕ, p.Prime ∧ A < p ∧
    ∀ T : ℕ, 0 < T → 4*T ≤ p^2 + B → ¬ CompositeShift.WithFirst 4 (p^2) T := by
  obtain ⟨_, _, family⟩ := solvable_prime_squares_escape_every_gap
  obtain ⟨p, hp, hA, _, gap⟩ := family B A
  exact ⟨p, hp, hA, fun T hT small hit => (not_lt_of_ge small) (gap T hT hit)⟩
end

#print axioms ErdosStraus.PrimeHarmonic.eventually_reciprocal_lower
#print axioms ErdosStraus.BinomialShift.many_binomial_marks
#print axioms ErdosStraus.BinomialShift.quadratic_polynomial_logRich
#print axioms ErdosStraus.BinomialShift.all_signed_binomial_logRich
#print axioms ErdosStraus.BinomialShift.five_quadratic_logRich
#print axioms ErdosStraus.BinomialShift.reducible_degree_le_five_logRich
#print axioms ErdosStraus.BinomialShift.odd_polynomial_on_powers_density
#print axioms ErdosStraus.BinomialShift.logRich_relative_prime_indices
#print axioms ErdosStraus.BinomialShift.simultaneous_five_quadratic_logRich
#print axioms ErdosStraus.BinomialShift.logRich_good_prime_progression_mass
#print axioms ErdosStraus.BinomialShift.simultaneous_prime_denominator_mass
#print axioms ErdosStraus.BinomialShift.residual_primes_polylog_triples
#print axioms ErdosStraus.BinomialShift.odd_polynomial_on_powers_logRich
#print axioms ErdosStraus.BinomialShift.quadratic_almostPrimes_simultaneous
#print axioms ErdosStraus.BinomialShift.negative_discriminant_classes
#print axioms ErdosStraus.BinomialShift.cubic_root_of_disc_nonsquare
#print axioms ErdosStraus.BinomialShift.cubic_polynomial_logRich
#print axioms ErdosStraus.BinomialShift.reducible_degree_le_seven_logRich
#print axioms ErdosStraus.BinomialShift.rationally_reducible_degree_le_seven_logRich
#print axioms ErdosStraus.BinomialShift.cubic_substitution_logRatioRich
#print axioms ErdosStraus.BinomialShift.quadratic_polynomial_logRatioRich
#print axioms ErdosStraus.BinomialShift.quadratic_on_all_powers_logRich
#print axioms ErdosStraus.BinomialShift.cyclotomic_three_powers_logRatioRich
#print axioms ErdosStraus.BinomialShift.rational_quadratic_composition_logRich
#print axioms ErdosStraus.BinomialShift.eventually_irreducible_quartic_shifts
#print axioms ErdosStraus.BinomialShift.prime_ratio_clusters
#print axioms ErdosStraus.BinomialShift.simultaneous_prime_squares_escape_every_gap
#print axioms ErdosStraus.BinomialShift.squares_not_logRatioRich_of_pos
#print axioms ErdosStraus.SplitPrimePolynomial.polynomial_root_prime_mass
#print axioms ErdosStraus.BinomialShift.all_degrees_exact_first_denominator_of_congruence
#print axioms ErdosStraus.BinomialShift.all_degrees_first_denominator_of_dvd_twice
#print axioms ErdosStraus.BinomialShift.five_residual_ratio_cluster_exceptional
#print axioms ErdosStraus.IdealPrimeHarmonic.tendsto_prime_ideal_harmonic_ratio
#print axioms ErdosStraus.BinomialShift.polynomial_amplifies_any_seed
