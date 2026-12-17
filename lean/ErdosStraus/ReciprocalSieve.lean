import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

namespace ErdosStraus

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

/-- The pole at 1 for the von Mangoldt series implies divergence of the
unweighted prime reciprocals in every reduced residue class. -/
theorem not_summable_prime_reciprocals_in_class {Q : ℕ} [NeZero Q]
    {a : ZMod Q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ =>
      if n.Prime ∧ (n : ZMod Q) = a then (1 / (n : ℝ)) else 0) := by
  classical
  intro hs
  let R := residueClass a
  let F (h : ℝ) (n : ℕ) := h * (R n / (n : ℝ) ^ (1 + h))
  have hzero (n : ℕ) : Tendsto (fun h => F h n) (𝓝[>] 0) (𝓝 0) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, R]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hc : Continuous (fun h : ℝ => (n : ℝ) ^ (1 + h)) :=
      (Real.continuous_const_rpow hn'.ne').comp (continuous_const.add continuous_id)
    have hc' : Continuous (fun h : ℝ => F h n) :=
      continuous_id.mul (continuous_const.div hc (fun _ => (Real.rpow_pos_of_pos hn' _).ne'))
    simpa [F] using (hc'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  let B (n : ℕ) := (if n.Prime ∧ (n : ZMod Q) = a then (1 / (n : ℝ)) else 0)
      + (if n.Prime then 0 else R n) / n
  have hB : Summable B := hs.add (summable_residueClass_non_primes_div a)
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n, ‖F h n‖ ≤ B n := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))]
      with h hh hh' n
    change 0 < h at hh
    have hR : 0 ≤ R n := residueClass_nonneg a n
    have hF : 0 ≤ F h n := by dsimp [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, B, R]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow := Real.rpow_pos_of_pos hn' h
    rw [show F h n = h * R n / ((n : ℝ) * (n : ℝ) ^ h) by
      dsimp only [F]; rw [Real.rpow_add hn', Real.rpow_one, mul_div_assoc]]
    by_cases hp : n.Prime
    · by_cases hclass : (n : ZMod Q) = a
      · have hRn : R n = Real.log n := by
          simp [R, residueClass, hclass, vonMangoldt_apply_prime hp]
        simp only [B, hp, hclass, and_self, if_true, zero_div, add_zero, hRn]
        rw [div_le_div_iff₀ (mul_pos hn' hpow) hn']
        have hExp := Real.add_one_le_exp (Real.log n * h)
        rw [← Real.rpow_def_of_pos hn'] at hExp
        nlinarith [mul_nonneg hn'.le (show 0 ≤ (n : ℝ)^h - h * Real.log n by linarith)]
      · have hRn : R n = 0 := by simp [R, residueClass, hclass]
        simp [B, hp, hclass, hRn]
    · simp only [B, hp, false_and, if_false, zero_add]
      rw [div_le_div_iff₀ (mul_pos hn' hpow) hn']
      have hk : h ≤ (n : ℝ) ^ h :=
        hh'.le.trans (Real.one_le_rpow hn₁ hh.le)
      nlinarith [mul_nonneg (mul_nonneg hn'.le hR) (sub_nonneg.mpr hk)]
  have hlim : Tendsto (fun h => ∑' n, F h n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0 : ℝ))
      hB hzero hbound)
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hpole : ∀ᶠ h in 𝓝[>] (0 : ℝ), (Q.totient : ℝ)⁻¹ - h * C ≤ ∑' n, F h n := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))]
      with h hh hh'
    change 0 < h at hh
    have hb := hC (x := 1 + h) (show 1 + h ∈ Set.Ioc (1 : ℝ) 2 from ⟨by linarith, by linarith⟩)
    rw [add_sub_cancel_left] at hb
    change _ ≤ ∑' n, h * (R n / (n : ℝ) ^ (1 + h))
    rw [tsum_mul_left]
    have := mul_le_mul_of_nonneg_left hb hh.le
    rwa [mul_sub, mul_div_cancel₀ _ hh.ne'] at this
  have hl : Tendsto (fun h : ℝ => (Q.totient : ℝ)⁻¹ - h*C) (𝓝[>] 0)
      (𝓝 (Q.totient : ℝ)⁻¹) := by
    simpa using (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.tendsto
      (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds
  have hpos : 0 < (Q.totient : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Q.totient.pos_of_neZero)
  exact (not_le_of_gt hpos) (le_of_tendsto_of_tendsto hl hlim hpole)

/-- A finite set of arbitrarily large primes in a prescribed reduced class
can make the product of the one-residue avoidance proportions arbitrarily small. -/
theorem exists_small_prime_avoidance_product (Q a M : ℕ)
    (hQ : 0 < Q) (ha : a < Q) (hcop : a.Coprime Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q % Q = a ∧ M < q) ∧
      ∏ q ∈ S, (1 - 1 / (q : ℝ)) < ε := by
  classical
  letI : NeZero Q := ⟨hQ.ne'⟩
  let good (q : ℕ) := q.Prime ∧ q % Q = a ∧ M < q
  let f (q : ℕ) := if good q then (1 / (q : ℝ)) else 0
  have hdiv : ¬ Summable f := by
    intro hf
    apply not_summable_prime_reciprocals_in_class ((ZMod.isUnit_iff_coprime a Q).mpr hcop)
    apply hf.congr_atTop
    filter_upwards [eventually_gt_atTop M] with n hn
    simp [f, good, hn, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, -Real.log ε < ∑ q ∈ T, f q := by
    by_contra! hall
    exact hdiv (summable_of_sum_le (fun q => by dsimp [f]; split <;> positivity) hall)
  let S := T.filter good
  refine ⟨S, fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  have hsum : -Real.log ε < ∑ q ∈ S, 1 / (q : ℝ) := by
    simpa only [S, Finset.sum_filter, f] using hT
  calc
    ∏ q ∈ S, (1 - 1 / (q : ℝ)) ≤ ∏ q ∈ S, Real.exp (-(1 / (q : ℝ))) := by
      apply Finset.prod_le_prod
      · intro q hq
        have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le
        have hpos : 0 < (q : ℝ) := by linarith
        exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa using hq'))
      · intro q _
        linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
    _ = Real.exp (-(∑ q ∈ S, 1 / (q : ℝ))) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ < ε := by rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr (by linarith)

end ErdosStraus
