import ErdosStraus.QuantitativeRunTransfer

namespace ErdosStraus.ExplicitRunTransfer

open Filter

private theorem log_grows : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem window_ge_four (d : ℕ) {c : ℝ} (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, 4 ≤ c * Real.log X / (Real.log (Real.log X))^d := by
  have small := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < c/4)
  filter_upwards [log_grows.eventually small, log_grows.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp log_grows).eventually_ge_atTop 1] with X h hL hl
  change 1 ≤ Real.log (Real.log X) at hl
  have h' : (Real.log (Real.log X))^d ≤ c/4*Real.log X := by
    simpa only [Real.norm_eq_abs,Real.rpow_natCast,Real.rpow_one,
      abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log (Real.log X)) d),
      abs_of_nonneg (by linarith : 0 ≤ Real.log X)] using h
  apply (le_div_iff₀ (pow_pos (by linarith) d)).mpr
  linarith

/-- Many primes in every sufficiently long interval have a positive exact
doubling throughout a window of order log X / log log X. -/
theorem positive_window (crt : ControlledProgressions) (ap : UniformPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y
        (fun p => RunAt M p (c * Real.log X / Real.log (Real.log X)) 1):ℝ) := by
  obtain ⟨b,hb,transfer⟩ := interval_product_budget crt ap hM hα hα₁ hε
  refine ⟨b,hb,?_⟩
  filter_upwards [transfer,window_ge_four 1 hb] with X count hW
  simp only [pow_one] at hW
  let W := b * Real.log X / Real.log (Real.log X)
  have hw : (4:ℝ) ≤ W := hW
  intro Y hY hYX
  refine count Y ⌊W⌋₊ 1 hY hYX (Nat.le_floor (by exact_mod_cast hw)) (by decide)
    (by simpa [W] using Nat.floor_le (by linarith : 0≤W)) W 1 (Nat.lt_floor_add_one W).le ?_
  intro n hn
  norm_num at hn
  exact_mod_cast (show 1 ≤ n by omega)

/-- At most t+3 markers suffice to certify a multiplicity of 3^t. -/
theorem markers_for_exponent {t : ℝ} (ht : 0 ≤ t) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ t+3 ∧
      ∀ n : ℕ, (3:ℤ)^m - (-1)^m ≤ 4*(n:ℤ) → Real.exp (t*Real.log 3) ≤ (n:ℝ) := by
  let u := ⌈t⌉₊
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hu : (u:ℝ) < t+1 := Nat.ceil_lt_add_one ht
  refine ⟨u+2,by omega,?_,?_⟩
  · push_cast
    linarith
  intro n hn
  have upper : (-1:ℤ)^(u+2) ≤ 1 := by rcases neg_one_pow_eq_or ℤ (u+2) with h|h <;> omega
  have hn' : (3:ℤ)^(u+2)-1 ≤ 4*(n:ℤ) := by omega
  have hreal : (3:ℝ)^(u+2)-1 ≤ 4*(n:ℝ) := by exact_mod_cast hn'
  have hg : Real.exp (t*Real.log 3) ≤ (3:ℝ)^u := calc
    _ ≤ Real.exp ((u:ℝ)*Real.log 3) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.le_ceil _) h3.le)
    _ = _ := by rw [← Real.log_pow,Real.exp_log (by positivity)]
  rw [pow_add] at hreal
  have hone := Real.one_le_exp (mul_nonneg ht h3.le)
  linarith only [hg,hone,hreal]

private theorem marker_count {A L : ℝ} (hA : 0<A) (hL : 1≤L) (hl : 1 ≤ Real.log L) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ (A / Real.log 3 + 3)*Real.log L ∧
      ∀ n : ℕ, (3:ℤ)^m - (-1)^m ≤ 4*(n:ℤ) → L^A ≤ (n:ℝ) := by
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hl' : 0≤Real.log L := by linarith
  obtain ⟨m,hm,hu,lower⟩ := markers_for_exponent (show 0≤(A/Real.log 3)*Real.log L by positivity)
  refine ⟨m,hm,by linarith,?_⟩
  intro n hn
  rw [Real.rpow_def_of_pos (by linarith) _, show Real.log L*A = (A/Real.log 3*Real.log L)*Real.log 3 by field_simp]
  exact lower n hn

/-- For any fixed positive exponent A the entire window of order
log X / (log log X)^2 has at least (log X)^A completions of type II
at each position, and exactly twice as many of type I. -/
theorem rich_window (crt : ControlledProgressions) (ap : UniformPrimeIntervals)
    {M : ℕ} (hM : 0<M) {α ε A : ℝ} (hα : 32/37<α) (hα₁ : α<1) (hε : 0<ε) (hA : 0<A) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, (X:ℝ)^α ≤ Y → Y ≤ X →
      (Y:ℝ)*(X:ℝ)^(-ε) ≤ (primeCount X Y (fun p =>
        RunAt M p (c * Real.log X / (Real.log (Real.log X))^2) ((Real.log X)^A)):ℝ) := by
  obtain ⟨b,hb,transfer⟩ := interval_product_budget crt ap hM hα hα₁ hε
  let K := A/Real.log 3 + 3
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hK : 0 < K := by dsimp [K]; positivity
  let c := b/K
  have hc := div_pos hb hK
  refine ⟨c,hc,?_⟩
  filter_upwards [transfer,window_ge_four 2 hc,log_grows.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp log_grows).eventually_ge_atTop 1] with X count hW hL hl
  change 1 ≤ Real.log (Real.log X) at hl
  let L := Real.log X
  let l := Real.log L
  let W := c*L/l^2
  have hw : (4:ℝ) ≤ W := hW
  have hl' : 0 < l := by change 0 < Real.log (Real.log X); linarith
  obtain ⟨m,hm,hmK,multiplicity⟩ := marker_count hA hL hl
  have cost : (⌊W⌋₊:ℝ)*m ≤ b*L/l := calc
    _ ≤ W*(K*l) := mul_le_mul (Nat.floor_le (by linarith : 0≤W)) hmK (by positivity) (by linarith)
    _ = _ := by dsimp only [W,c]; field_simp
  intro Y hY hYX
  exact count Y ⌊W⌋₊ m hY hYX (Nat.le_floor (by exact_mod_cast hw)) hm cost W (L^A)
    (Nat.lt_floor_add_one W).le multiplicity

#print axioms positive_window
#print axioms rich_window

end ErdosStraus.ExplicitRunTransfer
