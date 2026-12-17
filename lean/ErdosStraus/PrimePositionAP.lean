import PrimeNumberTheoremAnd.Wiener
import Mathlib.Analysis.Normed.Group.Tannery

namespace ErdosStraus.PrimePositionAP

open Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

/-- The prime number theorem in a fixed reduced residue class, in the von Mangoldt form. -/
theorem mangoldt_in_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun X : ℕ => (∑ n ∈ range X, residueClass a n) / X)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have conv (s : ℝ) (hs : 1 < s) :
      Summable (nterm (fun n => (residueClass a n : ℂ)) s) := by
    have hab : LSeriesSummable (fun n => (residueClass a n : ℂ)) (s : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))
    simpa only [← nterm_eq_norm_term] using hab.norm
  obtain ⟨C, hC⟩ := vonMangoldt_cheby
  have cheb : cheby (fun n => (residueClass a n : ℂ)) := by
    refine ⟨C, fun N => le_trans (b := cumsum (fun n => ‖(vonMangoldt n : ℂ)‖) N) ?_ (hC N)⟩
    apply Finset.sum_le_sum
    intro n _
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (residueClass_nonneg a n),
      abs_of_nonneg (vonMangoldt_nonneg (n := n))] using residueClass_le a n
  apply WienerIkeharaTheorem' (f := residueClass a) (fun n => residueClass_nonneg a n)
    conv cheb (continuousOn_LFunctionResidueClassAux a)
  simpa using eqOn_LFunctionResidueClassAux ha

private theorem small_prefix_mean (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hzero : f 0 = 0)
    (hs : Summable fun n : ℕ => f n / n) :
    Tendsto (fun X : ℕ => (∑ n ∈ range X, f n) / X) atTop (𝓝 0) := by
  let u (X n : ℕ) : ℝ := if n < X then f n / X else 0
  have pointwise (n : ℕ) : Tendsto (fun X => u X n) atTop (𝓝 0) := by
    have base : Tendsto (fun X : ℕ => f n / (X : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply base.congr'
    filter_upwards [eventually_gt_atTop n] with X hX
    simp [u,hX]
  have bound : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ‖u X n‖ ≤ f n / n := by
    apply Eventually.of_forall
    intro X n
    by_cases h : n < X
    · by_cases hn : n = 0
      · subst n
        simp [u,h,hzero]
      · simp only [u,h,if_true,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hf n) (Nat.cast_nonneg X))]
        exact div_le_div_of_nonneg_left (hf n) (by exact_mod_cast Nat.pos_of_ne_zero hn)
          (by exact_mod_cast h.le)
    · simp [u,h,div_nonneg (hf n) (Nat.cast_nonneg n)]
  have hlim := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
    hs pointwise bound
  simp only [tsum_zero] at hlim
  apply hlim.congr
  intro X
  rw [tsum_eq_sum (s := range X),Finset.sum_div]
  · exact sum_congr rfl fun n hn => if_pos (mem_range.mp hn)
  · intro n hn
    exact if_neg (fun h => hn (mem_range.mpr h))

/-- The logarithmic prime weights in each reduced residue class have mass X/φ(q). -/
theorem theta_in_class {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ (range X).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a), Real.log n) / X)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  classical
  let f (n : ℕ) := if n.Prime then (0 : ℝ) else residueClass a n
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> simp [residueClass_nonneg]
  have h := (mangoldt_in_class a ha).sub (small_prefix_mean f hf (by simp [f])
    (summable_residueClass_non_primes_div a))
  rw [sub_zero] at h
  apply h.congr
  intro X
  rw [← sub_div,← sum_sub_distrib, sum_filter]
  apply congrArg (fun y : ℝ => y / X)
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> by_cases hr : (n : ZMod q) = a <;>
    simp [f,residueClass,hp,hr,vonMangoldt_apply_prime]

#print axioms mangoldt_in_class
#print axioms theta_in_class

end ErdosStraus.PrimePositionAP
