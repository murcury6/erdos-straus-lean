import ErdosStraus.SieveCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.SieveCutoff

open Filter Real

/-- The logarithm of this cutoff grows like the b-th power of log X. -/
noncomputable def powerPrimeCutoff (b : ℝ) (X : ℕ) : ℕ :=
  ⌊exp (exp (b*logLog X))⌋₊

theorem powerPrimeCutoff_tendsto {b : ℝ} (hb : 0<b) :
    Tendsto (powerPrimeCutoff b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    (logLog_tendsto.const_mul_atTop hb)))

/-- Any prescribed log-log fraction strictly below b survives rounding,
and every b below one still leaves sufficient room for the CRT error. -/
theorem eventual_power_cutoffs (b a β C : ℝ) (ha : 0<a) (hab : a<b) (hb : b<1)
    (hβ : 0≤β) (hC : 0≤C) :
    ∀ᶠ X : ℕ in atTop,
      C*logLog X ≤ depth C X ∧ (depth C X : ℝ) ≤ C*logLog X+1 ∧
      powerPrimeCutoff b X ≤ X ∧ a*logLog X ≤ logLog (powerPrimeCutoff b X) ∧
      (1+β*powerPrimeCutoff b X)^(2*depth C X) ≤ sqrt X := by
  have hbu := tendsto_exp_atTop.comp (logLog_tendsto.const_mul_atTop (ha.trans hab))
  have hsep := logLog_tendsto.const_mul_atTop (sub_pos.mpr hab)
  have hbudget := (tendsto_exp_mul_div_rpow_atTop 1 (1-b) (sub_pos.mpr hb)).comp logLog_tendsto
  filter_upwards [logLog_tendsto.eventually_ge_atTop 1,hsep.eventually_ge_atTop 1,
    hbu.eventually_ge_atTop β,hbudget.eventually_ge_atTop (8*(C+1)),eventually_ge_atTop (2:ℕ)] with
    X hbig hgap hβu hratio hX
  let y := logLog X
  let u := exp (b*y)
  let v := exp (a*y)
  let z := powerPrimeCutoff b X
  change 1≤y at hbig
  change 1≤(b-a)*y at hgap
  change β≤u at hβu
  change 8*(C+1)≤exp ((1-b)*y)/y^(1:ℝ) at hratio
  rw [Real.rpow_one] at hratio
  have hy : 0<y := by linarith
  have hx : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have hyexp : exp y=log X := exp_log (log_pos hx)
  have hround := Nat.ceil_lt_add_one (mul_nonneg hC hy.le)
  change (depth C X:ℝ)<C*y+1 at hround
  have hu : 0<u := exp_pos _
  have hv : 1≤v := one_le_exp (mul_nonneg ha.le hy.le)
  have hfactor : v*exp ((b-a)*y)=u := by dsimp [u,v]; rw [←exp_add]; congr 1; ring
  have hvu : 2*v≤u := by
    rw [←hfactor,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith [add_one_le_exp ((b-a)*y)]
  have heone : 2≤exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hsp : exp v+1≤exp u := calc
    _ ≤ 2*exp v := by linarith [one_le_exp (show 0≤v by linarith)]
    _ ≤ exp v*exp 1 := by rw [mul_comm]; gcongr
    _ = exp (v+1) := (exp_add ..).symm
    _ ≤ exp u := exp_le_exp.mpr (by linarith)
  have hzu : (z:ℝ)≤exp u := Nat.floor_le (exp_pos _).le
  have hzv : exp v≤z := by
    have hf := Nat.lt_floor_add_one (exp u)
    change exp u<(z:ℝ)+1 at hf
    linarith
  have hzX : (z:ℝ)≤X := calc
    _ ≤ exp u := hzu
    _ ≤ exp (log X) := exp_le_exp.mpr (by
      rw [←hyexp]
      exact exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right hb.le hy.le))
    _ = X := exp_log (by linarith)
  have hlogz : v≤log z := by simpa using log_le_log (exp_pos _) hzv
  have hab : a*y≤log (log z) := by simpa [v] using log_le_log (exp_pos _) hlogz
  refine ⟨Nat.le_ceil _,hround.le,by exact_mod_cast hzX,hab,?_⟩
  have hd : (depth C X:ℝ)≤exp ((1-b)*y)/8 := by
    have hr := (le_div_iff₀ hy).mp hratio
    linarith
  have hbase : 0 < 1+β*(z:ℝ) := by positivity
  have hlog0 : 0≤log (1+β*(z:ℝ)) := log_nonneg (by linarith [mul_nonneg hβ (Nat.cast_nonneg (α:=ℝ) z)])
  have hlog : log (1+β*(z:ℝ)) ≤ 2*u := calc
    _ ≤ log ((1+β)*exp u) := by
      apply log_le_log hbase
      nlinarith only [mul_nonneg hβ (sub_nonneg.mpr hzu),one_le_exp hu.le]
    _ = log (1+β)+u := by rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
    _ ≤ 2*u := by linarith [log_le_sub_one_of_pos (show 0<1+β by linarith)]
  apply (log_le_log_iff (pow_pos hbase _) (sqrt_pos.mpr (by linarith))).mp
  rw [log_pow,log_sqrt (by positivity)]
  push_cast
  calc
    _ ≤ 2*(exp ((1-b)*y)/8)*(2*u) := by gcongr
    _ = exp y/2 := by
      rw [show 2*(exp ((1-b)*y)/8)*(2*u)=exp ((1-b)*y)*exp (b*y)/2 by dsimp [u]; ring,
        ←exp_add,show (1-b)*y+b*y=y by ring]
    _ = log X/2 := by rw [hyexp]

#print axioms eventual_power_cutoffs

end ErdosStraus.SieveCutoff
