import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ErdosStraus.PrimePositionFlatGeometric

open Finset Real

private theorem one_side (M : ℕ) (w : ℝ) (hw : 0 < w) :
    (∑ i ∈ range M, exp (-w * (i : ℝ))) ≤ 1 + 1 / w := by
  let q := exp (-w)
  have hq : q < 1 := by simpa [q] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw)
  have hqw : q * (w+1) ≤ 1 := by
    rw [show q = (exp w)⁻¹ by exact Real.exp_neg w, inv_mul_eq_div]
    exact (div_le_one₀ (exp_pos _)).mpr (Real.add_one_le_exp w)
  have terms : ∀ i : ℕ, exp (-w * (i : ℝ)) = q^i := fun i => by
    rw [mul_comm, Real.exp_nat_mul]
  simp_rw [terms]
  calc
    _ ≤ 1/(1-q) := by
      apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
      rw [geom_sum_mul_neg]
      have hp : 0 ≤ q^M := pow_nonneg (exp_pos _).le _
      linarith
    _ ≤ (w+1)/w := (div_le_div_iff₀ (sub_pos.mpr hq) hw).mpr (by nlinarith only [hqw])
    _ = _ := by field_simp

/-- The total exponential weight of any initial segment of the nonnegative
integers is uniformly bounded, including when the centre is nonintegral. -/
theorem sum_exp_abs_le (M : ℕ) (c w : ℝ) (hc : 0 ≤ c) (hw : 0 < w) :
    (∑ i ∈ range M, exp (-w * |(i : ℝ) - c|)) ≤ 2 * (1 + 1 / w) := by
  let k := ⌊c⌋₊
  let f := fun i : ℕ => exp (-w * |(i : ℝ) - c|)
  have hkc : (k : ℝ) ≤ c := Nat.floor_le hc
  have hck : c < (k : ℝ)+1 := Nat.lt_floor_add_one c
  have left : (∑ i ∈ range (k+1), f i) ≤ 1+1/w := by
    rw [← sum_range_reflect f (k+1)]
    refine (sum_le_sum (g:=fun i : ℕ => exp (-w*(i : ℝ))) ?_).trans (one_side _ w hw)
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    simp only [f, Nat.add_sub_cancel, Nat.cast_sub hik]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hw.le)
    exact le_trans (by linarith : (i : ℝ) ≤ -((k : ℝ)-i-c)) (neg_le_abs _)
  have right : (∑ i ∈ range M, f (k+1+i)) ≤ 1+1/w := by
    refine (sum_le_sum (g:=fun i : ℕ => exp (-w*(i : ℝ))) ?_).trans (one_side _ w hw)
    intro i _
    simp only [f, Nat.cast_add, Nat.cast_one]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hw.le)
    exact le_trans (by linarith : (i : ℝ) ≤ (k : ℝ)+1+i-c) (le_abs_self _)
  calc
    (∑ i ∈ range M, f i) ≤ ∑ i ∈ range (k+1+M), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => (exp_pos _).le)
    _ = _ := sum_range_add f (k+1) M
    _ ≤ _ := by linarith only [left,right]

#print axioms sum_exp_abs_le

end ErdosStraus.PrimePositionFlatGeometric
