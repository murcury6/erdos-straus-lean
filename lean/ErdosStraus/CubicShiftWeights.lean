import Mathlib.Analysis.PSeries

namespace ErdosStraus.BinomialShift

open Filter Finset

/-- Arbitrarily large finite weight is available in the required shift
class, even if the class is non-reduced and an initial segment is removed. -/
theorem unbounded_cubic_shift_weights (k : ℕ) (z : ℤ) (B : ℕ) (W : ℝ) (hk : 0<k) :
    ∃ I : Finset ℕ, (∀ c ∈ I, B<c ∧ (k:ℤ) ∣ (c:ℤ)+z) ∧
      W < ∑ c ∈ I, (1:ℝ)/(128*(c:ℝ)) := by
  classical
  let a : ZMod k := -(z:ZMod k)
  let good (c : ℕ) := B<c ∧ (c:ZMod k)=a
  let f (c : ℕ) := if good c then (1:ℝ)/c else 0
  have hn : ¬Summable f := by
    intro h
    apply Real.not_summable_indicator_one_div_natCast hk.ne' a
    apply h.congr_atTop
    filter_upwards [eventually_gt_atTop B] with c hc
    simp [f,good,hc,Set.indicator_apply]
  obtain ⟨J,hJ⟩ : ∃ J : Finset ℕ, W*128 < ∑ c ∈ J, f c := by
    by_contra! h
    exact hn (summable_of_sum_le (fun c => by dsimp [f]; split <;> positivity) h)
  refine ⟨J.filter good,fun c hc => ?_,?_⟩
  · obtain ⟨hlt,ha⟩ := (mem_filter.mp hc).2
    refine ⟨hlt,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    exact add_eq_zero_iff_eq_neg.mpr ha
  · have hw : W*128 < ∑ c ∈ J.filter good,(1:ℝ)/c := by simpa only [sum_filter,f] using hJ
    have hw' := (lt_div_iff₀ (by norm_num : (0:ℝ)<128)).mpr hw
    apply lt_of_lt_of_eq hw'
    rw [div_eq_mul_inv,Finset.sum_mul]
    exact sum_congr rfl (fun c _ => by ring)

#print axioms unbounded_cubic_shift_weights

end ErdosStraus.BinomialShift
