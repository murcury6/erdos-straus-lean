import ErdosStraus.PrimePositionAP
import ErdosStraus.PrimePositionUnweight

namespace ErdosStraus.PrimePositionAPCount

open Finset Filter
open scoped Topology

/-- The ordinary count of primes below X in a fixed reduced class is asymptotic to
X/(φ(q) log X). The scale log X / X is common to all fixed classes. -/
theorem count_in_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun X : ℕ =>
      ((((range X).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)).card : ℝ) *
        Real.log X / X)) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  exact PrimePositionUnweight.unweight_prime_sum (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
    (fun _ hn => hn.1.two_le) (PrimePositionAP.theta_in_class a ha)

#print axioms count_in_class

end ErdosStraus.PrimePositionAPCount
