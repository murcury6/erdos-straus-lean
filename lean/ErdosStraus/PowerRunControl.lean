import ErdosStraus.ExplicitRunInputs

namespace ErdosStraus.ExplicitRunTransfer

/-- Taking logarithms converts the constructive CRT bound to its analytic form. -/
theorem controlled_of_power (h : PowerControlledProgressions) : ControlledProgressions := by
  intro M hM
  obtain ⟨C,hC,classes⟩ := h M hM
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hc0 : (0:ℝ) < C := by positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let t := Real.log C / Real.log 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hc) hl.le
  refine ⟨(C:ℝ)*(t+1), by positivity, ?_⟩
  intro H m hH hm
  obtain ⟨D,a,hD,ha,hsize,hgood⟩ := classes H m hH hm
  refine ⟨D,a,hD,ha,?_,hgood⟩
  have hh : (4:ℝ) ≤ H := by exact_mod_cast hH
  have hmm : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 1 ≤ (H:ℝ)*m := one_le_mul_of_one_le_of_one_le (by linarith) hmm
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show 2≤2*(H:ℝ)*m by nlinarith only [hn])
  have hlog' := Real.log_le_log (by linarith : 0<(H:ℝ)*m)
    (show (H:ℝ)*m≤2*(H:ℝ)*m by nlinarith only [hn])
  have hct : t * Real.log 2 = Real.log C := div_mul_cancel₀ _ hl.ne'
  have hsum : Real.log ((C:ℝ)*(H*m)) ≤ (t+1)*Real.log (2*(H:ℝ)*m) := by
    rw [Real.log_mul hc0.ne' (by positivity)]
    nlinarith only [hct,mul_le_mul_of_nonneg_left hlog ht,hlog']
  have hb : (D:ℝ) ≤ ((C:ℝ)*(H*m))^(C*(H*m)) := by exact_mod_cast hsize
  have hlogD := Real.log_le_log (show (0:ℝ)<D by exact_mod_cast hD) hb
  rw [Real.log_pow] at hlogD
  push_cast at hlogD
  calc
    _ ≤ _ := hlogD
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

#print axioms controlled_of_power

end ErdosStraus.ExplicitRunTransfer
