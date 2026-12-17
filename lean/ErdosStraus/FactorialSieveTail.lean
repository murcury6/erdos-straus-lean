import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace ErdosStraus.FiniteSieve

/-- The nonnegative degree-n term in the exponential series at eμ bounds
the term at μ after division by e^n. -/
theorem factorial_tail_le_exp {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) :
    μ^n / n.factorial ≤ Real.exp (Real.exp 1 * μ - n) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  have h := Real.pow_div_factorial_le_exp (Real.exp 1 * μ) (mul_nonneg (Real.exp_pos 1).le hμ) n
  rw [mul_pow, Real.exp_one_pow] at h
  convert h using 1
  ring

/-- A cutoff of (eK + A) log log X suffices for the (log X)^(-A) tail. -/
theorem factorial_tail_le_log_rpow {A K X μ : ℝ} {m : ℕ} (hX : 1 < X)
    (hμ : 0 ≤ μ) (hmass : μ ≤ K * Real.log (Real.log X))
    (hm : (Real.exp 1 * K + A) * Real.log (Real.log X) ≤ m) :
    μ^(m+1) / (m+1).factorial ≤ Real.log X ^ (-A) := by
  apply (factorial_tail_le_exp hμ (m+1)).trans
  rw [Real.rpow_def_of_pos (Real.log_pos hX), Real.exp_le_exp]
  push_cast
  have h := mul_le_mul_of_nonneg_left hmass (Real.exp_pos 1).le
  linarith only [hm,h]

open Filter in
/-- The constant is uniform over all masses and all truncation orders. -/
theorem eventually_factorial_tail_le_log_rpow {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (μ : ℝ) (m : ℕ),
      0 ≤ μ → μ ≤ K * Real.log (Real.log X) → C * Real.log (Real.log X) ≤ m →
      μ^(m+1) / (m+1).factorial ≤ Real.log X ^ (-A) := by
  refine ⟨Real.exp 1 * K + A, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  intro μ m hμ hmass hm
  exact factorial_tail_le_log_rpow hX hμ hmass hm

#print axioms eventually_factorial_tail_le_log_rpow

end ErdosStraus.FiniteSieve
