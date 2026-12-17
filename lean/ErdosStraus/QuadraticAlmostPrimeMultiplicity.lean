import ErdosStraus.QuadraticAlmostPrimes
import ErdosStraus.LogarithmicSubfamilies
import ErdosStraus.SimultaneousNumerators

namespace ErdosStraus.BinomialShift

open Filter Polynomial

/-- The sampled denominator of the progression through zero. -/
def quadraticSample (M j : ℕ) := 1 + 5*(M*j)^2

theorem quadraticSample_no_fixed_prime (M : ℕ) (p : ℕ) (hp : p.Prime) :
    ∃ j : ℕ, ¬p ∣ quadraticSample M j := ⟨0,by simp [quadraticSample,hp.ne_one]⟩

/-- The integer polynomial in the quadratic almost-prime sieve has degree
two, positive leading coefficient, and is irreducible. -/
theorem quadraticSample_polynomial (M : ℕ) (hM : 0 < M) :
    let G : Polynomial ℤ := 1+5*(C (M:ℤ)*X)^2
    G.natDegree=2 ∧ 0<G.leadingCoeff ∧ Irreducible G := by
  intro G
  have hd : G.natDegree=2 := by dsimp [G]; compute_degree!; positivity
  refine ⟨hd,?_,?_⟩
  · have hs : G = C (5*(M:ℤ)^2)*X^2 + C 0*X + C 1 := by
      simp [G]; ring
    rw [hs,leadingCoeff_quadratic (by positivity : 5*(M:ℤ)^2 ≠ 0)]
    positivity
  · simpa using progression_quadratic_irreducible_int 0 M hM (fun p hp => by
      simpa [quadraticSample] using quadraticSample_no_fixed_prime M p hp)

/-- The quantitative analytic input from Lemke Oliver, *Almost-primes
represented by quadratic polynomials*, §§2.1 and 2.3. -/
def QuadraticAlmostPrimeCount (M : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, c*X/Real.log X ≤
    (Set.ncard {j | j<X ∧ PrimeOrTwoDistinctPrimes (quadraticSample M j)} : ℝ)

/-- With the published sieve count supplied as a hypothesis, the proportion
of almost-prime values missing the target multiplicity decays with every
prescribed power of the logarithm. -/
theorem quadratic_almostPrimes_relative (k M : ℕ) (hk : 0<k) (hM : 0<M)
    {c : ℝ} (hc : 0<c) (hcount : QuadraticAlmostPrimeCount M c) (H : ℝ) (hH : 0<H) :
    ∃ ε : ℝ, 0<ε ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
      exceptionalFraction k (quadraticSample M) {j | PrimeOrTwoDistinctPrimes (quadraticSample M j)} ε X
        ≤ K*(Real.log X)^(-H) := by
  apply logRich_relative_almostPrimes hc hcount
  simpa [quadraticSample,add_comm] using signed_binomial_logRich k 5 2 0 M 1 hk
    (by decide) (by decide) hM (by decide) (H+1) (by linarith)

/-- The fraction of a sample missing at least one numerator through `T`. -/
noncomputable def simultaneousExceptionalFraction (T : ℕ) (f : ℕ → ℕ) (S : Set ℕ)
    (ε : ℝ) (X : ℕ) : ℝ :=
  (Set.ncard {j | j<X ∧ j∈S ∧ ¬∀ k : ℕ, 0<k → k≤T →
    HasStrictTriples k (f j) ((Real.log X)^ε)} : ℝ) / Set.ncard {j | j<X ∧ j∈S}

theorem simultaneousExceptionalFraction_le_factorial (T : ℕ) (f : ℕ → ℕ) (S : Set ℕ)
    (ε : ℝ) (X : ℕ) :
    simultaneousExceptionalFraction T f S ε X ≤ exceptionalFraction T.factorial f S ε X := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard
  · rintro j ⟨hj,hs,hfail⟩
    exact ⟨hj,hs,fun h => hfail (fun k hk hkT => hasStrictTriples_of_dvd_numerator
      (Nat.factorial_pos T) (Nat.dvd_factorial hk hkT) h)⟩
  · exact (Finset.range X).finite_toSet.subset fun _ hj => Finset.mem_range.mpr hj.1

/-- On a common set of almost-prime quadratic values, all positive numerators
through `T` simultaneously achieve a power of the logarithm many triples. -/
theorem quadratic_almostPrimes_simultaneous (T M : ℕ) (hM : 0<M) {c : ℝ}
    (hc : 0<c) (hcount : QuadraticAlmostPrimeCount M c) (H : ℝ) (hH : 0<H) :
    ∃ ε : ℝ, 0<ε ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
      simultaneousExceptionalFraction T (quadraticSample M)
        {j | PrimeOrTwoDistinctPrimes (quadraticSample M j)} ε X ≤ K*(Real.log X)^(-H) := by
  obtain ⟨ε,hε,K,hK,h⟩ := quadratic_almostPrimes_relative T.factorial M
    (Nat.factorial_pos T) hM hc hcount H hH
  exact ⟨ε,hε,K,hK,h.mono fun X hX => (simultaneousExceptionalFraction_le_factorial ..).trans hX⟩

#print axioms quadraticSample_polynomial
#print axioms quadratic_almostPrimes_relative
#print axioms quadratic_almostPrimes_simultaneous

end ErdosStraus.BinomialShift
