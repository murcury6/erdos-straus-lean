import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace ErdosStraus.SieveCutoff

open Filter Real

noncomputable def logLog (X : ℕ) : ℝ := log (log X)

noncomputable def depth (C : ℝ) (X : ℕ) : ℕ := ⌈C * logLog X⌉₊

/-- For X > 1 this is the floor of exp((log X)^(2/3)). -/
noncomputable def primeCutoff (X : ℕ) : ℕ := ⌊exp (exp ((2/3) * logLog X))⌋₊

theorem logLog_tendsto : Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem primeCutoff_tendsto : Tendsto primeCutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (tendsto_exp_atTop.comp
    (logLog_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2/3))))

/-- The same integer cutoffs provide the required depth, local prime mass
and a square-root bound on the accumulated CRT remainders. -/
theorem eventual_cutoffs (b C : ℝ) (hb : 0 ≤ b) (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop,
      C*logLog X ≤ depth C X ∧ (depth C X : ℝ) ≤ C*logLog X+1 ∧
      primeCutoff X ≤ X ∧ logLog X/2 ≤ logLog (primeCutoff X) ∧
      (1+b*primeCutoff X)^(2*depth C X) ≤ sqrt X := by
  filter_upwards [logLog_tendsto.eventually_ge_atTop (max 6 (max (144*(C+1)) (2*b))),
    eventually_ge_atTop (2:ℕ)] with X hbig hX
  let y := logLog X
  let u := exp ((2/3)*y)
  let v := exp (y/2)
  let z := primeCutoff X
  have hy6 : 6 ≤ y := (le_max_left ..).trans hbig
  have hyc : 144*(C+1) ≤ y := (le_max_left ..).trans ((le_max_right ..).trans hbig)
  have hyb : 2*b ≤ y := (le_max_right ..).trans ((le_max_right ..).trans hbig)
  have hy0 : 0 ≤ y := by linarith
  have hx : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hyexp : exp y = log X := exp_log (log_pos hx)
  have hround := Nat.ceil_lt_add_one (mul_nonneg hC hy0)
  change (depth C X : ℝ) < C*y+1 at hround
  have hu0 : 0 < u := exp_pos _
  have hv : 1 ≤ v := one_le_exp (by positivity)
  have hfactor : v * exp (y/6) = u := by dsimp [u,v]; rw [← exp_add]; congr 1; ring
  have hgap : 2*v ≤ u := by
    rw [← hfactor]
    nlinarith only [mul_nonneg (show 0 ≤ v by linarith)
      (show 0 ≤ exp (y/6)-2 by linarith [add_one_le_exp (y/6)])]
  have hexpv : 1 ≤ exp v := one_le_exp (by linarith)
  have heone : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hsep : exp v+1 ≤ exp u := calc
    _ ≤ 2*exp v := by linarith
    _ ≤ exp v*exp 1 := by rw [mul_comm]; gcongr
    _ = exp (v+1) := (exp_add ..).symm
    _ ≤ exp u := exp_le_exp.mpr (by linarith)
  have hzUpper : (z : ℝ) ≤ exp u := Nat.floor_le (exp_pos _).le
  have hzLower : exp v ≤ z := by
    have := Nat.lt_floor_add_one (exp u)
    change exp u < (z : ℝ)+1 at this
    linarith
  have hzX : (z : ℝ) ≤ X := calc
    _ ≤ exp u := hzUpper
    _ ≤ exp (log X) := exp_le_exp.mpr (by rw [← hyexp]; exact exp_le_exp.mpr (by linarith))
    _ = X := exp_log (by linarith)
  have hlogz : v ≤ log z := by simpa using log_le_log (exp_pos _) hzLower
  have hloglogz : y/2 ≤ log (log z) := by simpa [v] using log_le_log (exp_pos _) hlogz
  refine ⟨Nat.le_ceil _, hround.le, by exact_mod_cast hzX, hloglogz, ?_⟩
  have hbudget : (depth C X : ℝ) ≤ exp (y/3)/8 := by
    have hquad := pow_div_factorial_le_exp (y/3) (by positivity) 2
    norm_num at hquad
    nlinarith only [hround,hquad,mul_nonneg (sub_nonneg.mpr hyc) hy0,hy6]
  have hbase : 0 < 1+b*(z : ℝ) := by positivity
  have hlog0 : 0 ≤ log (1+b*(z : ℝ)) := log_nonneg (by linarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) z)])
  have hlog : log (1+b*(z : ℝ)) ≤ 2*u := calc
    _ ≤ log ((1+b)*exp u) := by
      apply log_le_log hbase
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hzUpper),one_le_exp hu0.le]
    _ = log (1+b)+u := by rw [log_mul (by positivity) (exp_pos _).ne',log_exp]
    _ ≤ 2*u := by
      have hbu : b ≤ u := by dsimp [u]; linarith [add_one_le_exp ((2/3)*y)]
      linarith [log_le_sub_one_of_pos (show 0 < 1+b by linarith)]
  apply (log_le_log_iff (pow_pos hbase _) (sqrt_pos.mpr (by linarith))).mp
  rw [log_pow,log_sqrt (by positivity)]
  push_cast
  calc
    _ ≤ 2*(exp (y/3)/8)*(2*u) := by gcongr
    _ = exp y/2 := by
      rw [show 2*(exp (y/3)/8)*(2*u) = exp (y/3)*exp ((2/3)*y)/2 by dsimp [u]; ring,
        ← exp_add,show y/3+(2/3)*y=y by ring]
    _ = log X/2 := by rw [hyexp]

#print axioms eventual_cutoffs

end ErdosStraus.SieveCutoff
