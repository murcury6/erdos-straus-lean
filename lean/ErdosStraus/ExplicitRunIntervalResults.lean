import ErdosStraus.ExplicitRunLeastPrime
import ErdosStraus.PrimePositionQuantitativeCRT
import ErdosStraus.PowerRunControl
import ErdosStraus.BalancedRunRate
import ErdosStraus.ExplicitRunWeightedIntervals

namespace ErdosStraus.ExplicitRunTransfer

open Filter Real

/-- The interval estimate supplies the auxiliary primes for the CRT construction
as well as the primes in the resulting progression. -/
theorem controlled_of_intervals (ap : UniformPrimeIntervals) : ControlledProgressions := by
  obtain ⟨A,least⟩ := least_prime_of_intervals ap
  exact controlled_of_power (PrimePositionQuantitativeCRT.quantitative_positive_runs (A:=A) least)

/-- Positive exact doubling up to c log X / log log X from a single
weighted prime-distribution estimate. -/
theorem positive_window_of_weighted (weighted : WeightedPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y
        (fun p => RunAt M p (c * log X / log (log X)) 1):ℝ) := by
  have ap := uniformPrimeIntervals_of_weighted weighted
  exact positive_window (controlled_of_intervals ap) ap hM hα hα₁ hε

/-- A full window with a prescribed logarithmic power of completions. -/
theorem rich_window_of_weighted (weighted : WeightedPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε A : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) (hA : 0<A) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p =>
        RunAt M p (c * log X / (log (log X))^2) ((log X)^A)):ℝ) := by
  have ap := uniformPrimeIntervals_of_weighted weighted
  exact rich_window (controlled_of_intervals ap) ap hM hα hα₁ hε hA

/-- A growing window with exponentially many completions in its width,
reduced to the weighted short-interval prime estimate alone. -/
theorem balanced_window_of_weighted (weighted : WeightedPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p =>
        let W := c * sqrt (log X / log (log X))
        RunAt M p W (exp (W*log 3))):ℝ) := by
  have ap := uniformPrimeIntervals_of_weighted weighted
  exact balanced_window (controlled_of_intervals ap) ap hM hα hα₁ hε

#print axioms controlled_of_intervals
#print axioms positive_window_of_weighted
#print axioms rich_window_of_weighted
#print axioms balanced_window_of_weighted

end ErdosStraus.ExplicitRunTransfer
