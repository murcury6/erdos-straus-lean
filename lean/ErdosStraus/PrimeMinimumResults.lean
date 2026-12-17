import ErdosStraus.PrimeGapSieve
import ErdosStraus.MinimumPrimeHarmonic
import ErdosStraus.ResidualGapFourSimultaneous
import ErdosStraus.ResidualGapFourUniform

namespace ErdosStraus.BinomialShift

open Filter

noncomputable def minimumExceptionExponent (K : ℕ) : ℝ := 1/(64*((K:ℝ)+1))

/-- An explicit common prime-exception exponent is valid at every
numerator up to K, including the change of minimal gap with p modulo k. -/
theorem simultaneous_minimum_explicit (K : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
        ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) ≤
        C*X*(Real.log X)^(-(1+minimumExceptionExponent K)) := by
  apply simultaneous_minimal_first_at_uniform_exponent K (by dsimp [minimumExceptionExponent]; positivity)
  intro h hh hk
  apply PrimeGapSieve.few_shifted_factors_for_gap h hh _ (by dsimp [minimumExceptionExponent]; positivity)
  have hle : (h.totient:ℝ) ≤ (K:ℝ)+1 := by exact_mod_cast (Nat.totient_le h).trans hk
  have hφ : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr hh
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith only [hle,hφ]

/-- Outside a power-saving exceptional set of primes, all numerators up to
K simultaneously have many squarefree ratios at their smallest possible
first denominator. -/
theorem simultaneous_minimum_at_primes (K : ℕ) :
    ∃ ε δ C : ℝ, 0<ε ∧ 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
        ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-(1+δ)) :=
  simultaneous_minimal_first_of_prime_factor_sieve K PrimeGapSieve.all_gaps_prime_factor_bounds

theorem relative_simultaneous_minimum_at_primes (K : ℕ) :
    ∃ ε δ C : ℝ, 0<ε ∧ 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      minimalClusterPrimeExceptionFraction K ε X ≤ C*(Real.log X)^(-δ) :=
  relative_minimal_first_of_prime_factor_sieve K PrimeGapSieve.all_gaps_prime_factor_bounds

/-- The exceptional primes carry asymptotically zero relative reciprocal
weight in every fixed reduced prime progression. -/
theorem minimum_harmonic_density_one (K : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q →
      Tendsto (minimalPrimeHarmonicShare K ε Q a B) atTop (nhds 1) :=
  minimal_prime_harmonic_density_of_factor_sieve K PrimeGapSieve.all_gaps_prime_factor_bounds

/-- Specializing to the actual residual prime denominators gives an
explicit exponent and fixes the exact gap to four. -/
theorem five_residual_minimum_at_primes :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ p ≡ 1 [MOD B5] ∧
        ¬HasExactRatioCluster 5 p 4 ((Real.log X)^ε)} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ)) :=
  five_residual_exact_gap_of_few_shifted_factors PrimeGapSieve.few_shifted_factors

theorem growing_numerators_at_gap_four :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ 4<p ∧ ∃ k : ℕ, 0<k ∧ k∣p+4 ∧
        (k:ℝ)≤(Real.log X)^ε ∧ ¬HasExactRatioCluster k p 4 ((Real.log X)^ε)} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ)) :=
  growing_numerators_exact_gap_of_few_shifted_factors PrimeGapSieve.few_shifted_factors

#print axioms simultaneous_minimum_at_primes
#print axioms simultaneous_minimum_explicit
#print axioms relative_simultaneous_minimum_at_primes
#print axioms minimum_harmonic_density_one
#print axioms five_residual_minimum_at_primes
#print axioms growing_numerators_at_gap_four

end ErdosStraus.BinomialShift
