-- M06 Sieve bounds for polynomial values

-- M06.1 Distinct witnesses from polynomial factors
import ErdosStraus.PolynomialShiftTransfer
import ErdosStraus.BinomialShiftSieve
import ErdosStraus.DistinctShiftWitnesses

-- M06.2 Finite intersections, moments and cutoff errors
import ErdosStraus.FiniteSieveMoment
import ErdosStraus.PolynomialShiftSieve
import ErdosStraus.LogarithmicSieve

-- M06.3 Density on powers and odd polynomials
import ErdosStraus.BinomialDensity
import ErdosStraus.OddPolynomialDensity
import ErdosStraus.ProgressionDensity

-- M06.T Pass from shift witnesses to a density conclusion
section
open ErdosStraus.QuadraticDensity ErdosStraus.BinomialShift

-- The density concerns parameter indices and counts distinct strict triples.
example (L : ℕ) : DensityOne (fun j => ∃ R : Finset (ℕ × ℕ × ℕ),
    2^L ≤ R.card ∧ ∀ z ∈ R, StrictRepresentation 4 (5*(1 + 2*j)^2 + 1) z) :=
  binomial_density_one_strict_triples 4 5 1 2 1 2 L
    (by decide) (by decide) (by decide) (by decide) (by decide)
end

#print axioms ErdosStraus.BinomialShift.complete_shift
#print axioms ErdosStraus.BinomialShift.power_root
#print axioms ErdosStraus.BinomialShift.binomial_witness
#print axioms ErdosStraus.BinomialShift.disjoint_shift_roots
#print axioms ErdosStraus.BinomialShift.prime_shift_mass
#print axioms ErdosStraus.BinomialShift.nonsquare_class_count
#print axioms ErdosStraus.BinomialShift.unbounded_totient_weight
#print axioms ErdosStraus.BinomialShift.exponential_shift_multiplicity
#print axioms ErdosStraus.polynomial_factor_distinct_expansions
#print axioms ErdosStraus.affine_polynomial_reduction
#print axioms ErdosStraus.BinomialShift.many_representations_of_shift_hits
#print axioms ErdosStraus.BinomialShift.few_representations_le_hit_moment
#print axioms ErdosStraus.SieveHitBounds.thinning_bound
#print axioms ErdosStraus.SieveHitBounds.count_few_hits
#print axioms ErdosStraus.FiniteSieve.finite_sieve_moment_bound
#print axioms ErdosStraus.PolynomialResidueCount.residue_intersection_error
#print axioms ErdosStraus.BinomialShift.finite_polynomial_sieve_certificate
#print axioms ErdosStraus.FiniteSieve.eventually_factorial_tail_le_log_rpow
#print axioms ErdosStraus.SieveCutoff.eventual_cutoffs
#print axioms ErdosStraus.BinomialShift.logarithmic_exception_of_prime_mass
#print axioms ErdosStraus.BinomialShift.binomial_density_one_strict_triples
#print axioms ErdosStraus.BinomialShift.odd_integer_polynomial_density_one_strict_triples
#print axioms ErdosStraus.QuadraticDensity.density_one_of_residue_classes
#print axioms ErdosStraus.BinomialShift.logarithmic_exception_of_lower_mass
