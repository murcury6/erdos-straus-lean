import ErdosStraus.PrimePositionRunProgression
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.ExplicitRunTransfer

open Filter Finset PrimePositionCounts

/-- The local conclusion certified on one residue class. -/
def GoodProgression (H m M D a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≡ a [MOD D] →
    p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 2 ≤ k → 0 < j → 4 ≤ k*j → k*j ≤ H+1 →
      typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) ∧
      (3:ℤ)^m - (-1)^m ≤ 4*(typeIICount k p (p/k+j):ℤ)

/-- Elementary size estimate for the simultaneous CRT construction. -/
def PowerControlledProgressions : Prop :=
  ∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ H m : ℕ, 4 ≤ H → 0 < m →
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧ D ≤ (C*(H*m))^(C*(H*m)) ∧
      GoodProgression H m M D a

/-- The logarithmic form of the modulus estimate. -/
def ControlledProgressions : Prop :=
  ∀ M : ℕ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ H m : ℕ, 4 ≤ H → 0 < m →
    ∃ D a : ℕ, 0 < D ∧ a.Coprime D ∧
      Real.log D ≤ C*(H:ℝ)*m*Real.log (2*(H:ℝ)*m) ∧ GoodProgression H m M D a

/-- Cardinality of the primes with a prescribed property in (X-Y,X]. -/
noncomputable def primeCount (X Y : ℕ) (P : ℕ → Prop) : ℕ := by
  classical exact ((Ioc (X-Y) X).filter (fun p => p.Prime ∧ P p)).card

/-- Uniform analytic input. The power of the allowable modulus may depend
on both the interval exponent and the requested density loss. -/
def UniformPrimeIntervals : Prop :=
  ∀ α ε : ℝ, 32/37 < α → α < 1 → 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ᶠ X : ℕ in atTop, ∀ Y D a : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X → 0 < D →
      a.Coprime D → Real.log D ≤ η * Real.log X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p => p ≡ a [MOD D]) : ℝ)

end ErdosStraus.ExplicitRunTransfer
