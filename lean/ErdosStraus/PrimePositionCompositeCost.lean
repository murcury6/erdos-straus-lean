import ErdosStraus.PrimePositionCompositeRun

namespace ErdosStraus.PrimePositionCompositeCost

open Finset Filter PrimePositionRuns PrimePositionCompositeRun
open scoped Topology

private theorem shift_ratio (a : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+a)/n) atTop (𝓝 1) := by
  simpa only [inv_div,inv_one] using (tendsto_natCast_div_add_atTop (a:ℝ)).inv₀ one_ne_zero

private theorem shifted {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun n => f n/(n:ℝ)) atTop (𝓝 c)) (a : ℕ) :
    Tendsto (fun n : ℕ => f (n+a)/(n:ℝ)) atTop (𝓝 c) := by
  apply (show Tendsto _ _ (𝓝 c) by
    simpa only [mul_one] using (hf.comp (tendsto_add_atTop_nat a)).mul (shift_ratio a)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change f (n+a)/(n+a:ℕ)*(((n:ℝ)+a)/n)=_
  push_cast
  field_simp

/-- Squeezing the lcm between the squarefree prime product and the prime-power
product gives its first-order logarithmic cost. -/
theorem log_common_asymptotic :
    Tendsto (fun n : ℕ => Real.log (commonModulus (n+2))/(n:ℝ)) atTop (𝓝 1) := by
  classical
  have lower := PrimePositionAP.theta_in_class (1:ZMod 1) isUnit_one
  simp only [Subsingleton.elim (_ : ZMod 1) 1,and_true,Nat.totient_one,Nat.cast_one,inv_one] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower
    (shifted PrimePositionWindowModulus.log_modulus_asymptotic 3)
  · filter_upwards with n
    let S := (range n).filter Nat.Prime
    let L := commonModulus (n+2)
    have lpos : 0<L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
    have ps (p : ℕ) (hp : p∈S) := (mem_filter.mp hp).2
    have dv : (∏ p∈S,p)∣L := Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (ps p hp))
      (fun p hp => by
        have hlt := mem_range.mp (mem_filter.mp hp).1
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ps p hp).ne_zero
        exact Finset.dvd_lcm (f:=fun i : ℕ => i+1) (mem_range.mpr (by omega)))
    have ppos : 0<∏ p∈S,p := prod_pos fun p hp => (ps p hp).pos
    have lg := Real.log_le_log (by exact_mod_cast ppos : (0:ℝ)<(∏ p∈S,p:ℕ))
      (by exact_mod_cast Nat.le_of_dvd lpos dv : ((∏ p∈S,p:ℕ):ℝ)≤(L:ℝ))
    rw [Nat.cast_prod,Real.log_prod S (fun p => (p:ℝ))
      (fun p hp => by change (p:ℝ)≠0; exact_mod_cast (ps p hp).ne_zero)] at lg
    exact div_le_div_of_nonneg_right lg (Nat.cast_nonneg _)
  · filter_upwards with n
    have lp : 0<commonModulus (n+2) :=
      Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
    have dv : commonModulus (n+2)∣PrimePositionWindowModulus.modulus (n+3) := by
      exact Finset.lcm_dvd fun i hi => PrimePositionWindowModulus.dvd_modulus
        (Nat.succ_pos _) (by have := mem_range.mp hi; omega)
    have le := Nat.le_of_dvd (PrimePositionWindowModulus.modulus_pos _) dv
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast lp)
      (by exact_mod_cast le)) (Nat.cast_nonneg _)

private def raw (n M : ℕ) :=
  let F := 2*M*commonModulus (n+2)
  F*∏ i∈range n, tag F i

set_option maxHeartbeats 800000 in
private theorem raw_asymptotic (M : ℕ) (hM : 0<M) :
    Tendsto (fun n : ℕ => Real.log (raw n M)/(n:ℝ)^2) atTop (𝓝 1) := by
  let L := fun n => commonModulus (n+2)
  have lp (n : ℕ) : 0<L n :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
  have small : Tendsto (fun n : ℕ => Real.log (n+1:ℕ)/(n:ℝ)) atTop (𝓝 0) :=
    shifted (f:=fun n : ℕ => Real.log (n:ℝ)) (by simpa using ((isLittleO_log_rpow_atTop (r:=1) zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop)) 1
  have const : Tendsto (fun n : ℕ => Real.log ((2*M:ℕ):ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [mul_one] using (shift_ratio 1).mul log_common_asymptotic)
    (by simpa only [zero_add,add_zero,mul_one] using (shift_ratio 1).mul ((const.add log_common_asymptotic).add small))
  · filter_upwards with n
    let F := 2*M*L n
    have two : 2*L n ≤ F := by
      dsimp [F]
      exact Nat.mul_le_mul_right _ (by omega : 2≤2*M)
    have base : L n ≤ F := by omega
    have low : L n^(n+1) ≤ raw n M := by
      change _ ≤ F*∏ i∈range n, tag F i
      rw [pow_succ']
      apply Nat.mul_le_mul base
      calc
        _ = ∏ _i∈range n, L n := by simp
        _ ≤ _ := prod_le_prod' fun i _ => by
          have le : F≤F*(i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have := lp n
          dsimp [tag]
          omega
    have lg := Real.log_le_log (by exact_mod_cast pow_pos (lp n) (n+1) : (0:ℝ)<(L n^(n+1):ℕ))
      (by exact_mod_cast low : ((L n^(n+1):ℕ):ℝ)≤(raw n M:ℝ))
    simp only [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at lg
    calc
      _ = ((n:ℝ)+1)*Real.log (L n)/(n:ℝ)^2 := by dsimp [L]; push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right lg (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    let F := 2*M*L n
    have high := modulus_le_power (n-1) 0 M
    simp only [zero_add,mul_one,Nat.sub_add_cancel (show 1≤n from hn)] at high
    have eqn : modulus (n-1) 0 M=raw n M := by simp [modulus,raw,Nat.sub_add_cancel (show 1≤n from hn)]
    rw [eqn] at high
    have dp : 0<raw n M := eqn ▸ (explicit_modulus_run (n-1) 0 M hM).1
    have lg := Real.log_le_log (by exact_mod_cast dp : (0:ℝ)<(raw n M:ℝ))
      (by exact_mod_cast high : (raw n M:ℝ)≤((F*(n+1))^(n+1):ℕ))
    have fp : 0<F := by dsimp [F]; exact Nat.mul_pos (by omega) (lp n)
    simp only [Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Real.log_mul (by exact_mod_cast fp.ne' : (F:ℝ)≠0) (by positivity : (n:ℝ)+1≠0)] at lg
    have lf : Real.log (F:ℝ)=Real.log ((2*M:ℕ):ℝ)+Real.log (L n) := by
      change Real.log (((2*M:ℕ)*L n:ℕ):ℝ)=_
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by exact_mod_cast (lp n).ne')]
    rw [lf] at lg
    apply (div_le_div_of_nonneg_right lg (sq_nonneg (n:ℝ))).trans_eq
    dsimp [L]
    push_cast
    ring

/-- Along every choice of window and multiplicity parameters with unbounded
product N=(H+1)(m+1), the constructed modulus has logarithm asymptotic to N². -/
theorem log_modulus_asymptotic {ι : Type*} {l : Filter ι} (H m : ι→ℕ) (M : ℕ) (hM : 0<M)
    (grow : Tendsto (fun i => (H i+1)*(m i+1)) l atTop) :
    Tendsto (fun i => Real.log (modulus (H i) (m i) M) /
      (((H i+1)*(m i+1):ℕ):ℝ)^2) l (𝓝 1) :=
  (raw_asymptotic M hM).comp grow

#print axioms log_common_asymptotic
#print axioms log_modulus_asymptotic

end ErdosStraus.PrimePositionCompositeCost
