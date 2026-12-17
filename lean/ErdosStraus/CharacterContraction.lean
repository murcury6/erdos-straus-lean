import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace ErdosStraus

/-- A nonidentity phase contracts every normalized odd-length sum of
its consecutive powers, uniformly over all lengths at least three. -/
theorem odd_geometric_average_contraction {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ e : ℕ, 0 < e →
      ‖(∑ i ∈ Finset.range (2*e+1), z^i) / ((2*e+1 : ℕ) : ℂ)‖ ≤ θ := by
  have hd : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hpar := parallelogram_law_with_norm ℝ (1 : ℂ) z
  rw [norm_one, hz] at hpar
  have hsum : ‖1+z‖ < 2 := by nlinarith [mul_self_pos.mpr hd.ne']
  have hpairs (e : ℕ) : ‖∑ i ∈ Finset.range (2*e+1), z^i‖ ≤ 1 + e*‖1+z‖ := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [show 2*(e+1)+1 = (2*e+1)+1+1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
        pow_succ z (2*e+1), ← mul_one_add]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_pow, hz, one_pow, one_mul, Nat.cast_succ]
      linarith
  refine ⟨(1+‖1+z‖)/3, by positivity, by linarith, ?_⟩
  intro e he
  rw [norm_div, Complex.norm_natCast]
  push_cast
  apply (div_le_iff₀ (by positivity)).mpr
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [hpairs e, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hsum.le)]

#print axioms odd_geometric_average_contraction

end ErdosStraus
