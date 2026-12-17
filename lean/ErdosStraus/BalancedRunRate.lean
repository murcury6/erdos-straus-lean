import ErdosStraus.ExplicitRunRates

namespace ErdosStraus.ExplicitRunTransfer

open Filter Real

/-- Taking the width and the number of markers of the same order gives
exponentially many completions across a growing window on the same primes. -/
theorem balanced_window (crt : ControlledProgressions) (ap : UniformPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p =>
        let W := c * sqrt (log X / log (log X))
        RunAt M p W (exp (W*log 3))):ℝ) := by
  obtain ⟨b,hb,transfer⟩ := interval_product_budget crt ap hM hα hα₁ hε
  let c := sqrt (b/2)
  have hc : 0<c := Real.sqrt_pos.mpr (by positivity)
  have hcsq : c^2 = b/2 := Real.sq_sqrt (by positivity)
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [transfer,window_ge_four 1 (show 0 < b/8 by positivity),
    hlog.eventually_ge_atTop 1,(tendsto_log_atTop.comp hlog).eventually_ge_atTop 1]
    with X count hsize hL hl
  change 1 ≤ log (log X) at hl
  let s := log X/log (log X)
  let W := c*sqrt s
  have hs : 0≤s := div_nonneg (by linarith) (by linarith)
  have hw : 0≤W := mul_nonneg hc.le (sqrt_nonneg _)
  have hsq : W^2 = b/2*s := by rw [show W^2 = c^2 * (sqrt s)^2 by dsimp [W]; ring,hcsq,sq_sqrt hs]
  have hlarge : 4 ≤ b/8*s := by simpa only [s,pow_one,mul_div_assoc] using hsize
  have hw4 : (4:ℝ) ≤ W := by nlinarith only [hsq,hlarge,hw]
  obtain ⟨m,hm,hmW,lower⟩ := markers_for_exponent hw
  have budget : (⌊W⌋₊:ℝ)*m ≤ b*log X / log (log X) := calc
    _ ≤ W*(2*W) := mul_le_mul (Nat.floor_le hw) (by linarith) (by positivity) hw
    _ = b*s := by nlinarith only [hsq]
    _ = _ := by simp only [s,mul_div_assoc]
  intro Y hY hYX
  exact count Y ⌊W⌋₊ m hY hYX (Nat.le_floor (by exact_mod_cast hw4)) hm budget W (exp (W*log 3))
    (Nat.lt_floor_add_one W).le lower

#print axioms balanced_window

end ErdosStraus.ExplicitRunTransfer
