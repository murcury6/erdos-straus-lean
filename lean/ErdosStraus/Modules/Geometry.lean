-- M03 Denominator ratios and geometric progressions

-- M03.1 Normalize denominators and transfer marked divisors
import ErdosStraus.CommonQuartet
import ErdosStraus.MarkedTransfer
import ErdosStraus.Paths
import ErdosStraus.RatioDual

-- M03.2 Classify integral and rational bases
import ErdosStraus.PrimeSupport
import ErdosStraus.GeometricFivePointwise
import ErdosStraus.GeometricSix

-- M03.3 Separate one generator from two
import ErdosStraus.GeometricExamples

-- M03.4 Force large ratios in families of solutions
import ErdosStraus.RichProgressions

-- M03.T Check the ratio obstruction at 538561 alongside existence
-- check structure/verify-five-three-marked-normalization.py
section
open ErdosStraus ErdosStraus.Geometric

-- The four-term witness cannot come from any single positive ratio.
example {ds : List ℕ} (hlen : ds.length = 4) (hpos : ∀ d ∈ ds, 0 < d)
    (hsum : (5 : ℚ) / 538561 = unitSum ds) {q : ℚ} (hq : 0 < q) :
    ¬ RatiosAt 538561 ds q := by
  intro ratios
  apply no_cyclic_ratios_538561 (k := 5) (.inl ⟨rfl, hlen⟩) hpos
    (by simpa using hsum)
  exact ⟨q, hq, ratios⟩
end

#print axioms ErdosStraus.common_divisor_targets
#print axioms ErdosStraus.marked_divisor_transfer
#print axioms ErdosStraus.targets_of_fourEdges
#print axioms ErdosStraus.denominator_normalization
#print axioms ErdosStraus.egyptian_of_ratio_divisors
#print axioms ErdosStraus.complementary_gcd_lcm
#print axioms ErdosStraus.Geometric.integralBaseRows_iff
#print axioms ErdosStraus.Geometric.fixedPrime_quartet_iff
#print axioms ErdosStraus.Geometric.two_ratio_primes_required_688716001
#print axioms ErdosStraus.Geometric.five_cyclic_iff
#print axioms ErdosStraus.Geometric.six_cyclic_iff_cofactor
#print axioms ErdosStraus.Geometric.no_cyclic_ratios_538561
#print axioms ErdosStraus.Geometric.two_generators_attained_538561
#print axioms ErdosStraus.Geometric.independent_ratios_538561
#print axioms ErdosStraus.construction_parameters_iff_prime_factor
#print axioms ErdosStraus.progression_many_construction_divisors
#print axioms ErdosStraus.stripped_ratio_den_escapes
#print axioms ErdosStraus.stripped_ratio_den_gt
#print axioms ErdosStraus.progression_many_expansions_large_ratios
#print axioms ErdosStraus.primes_many_expansions_large_ratios
