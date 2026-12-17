import ErdosStraus.PrimePositionFlatTail

namespace ErdosStraus.PrimePositionFlatRate

open Filter Finset Real PrimePositionFlatTail
open scoped Topology

noncomputable def u : ℝ := log 7
noncomputable def v : ℝ := log 13
noncomputable def s : ℝ := sqrt (u*v)
noncomputable def rate : ℝ := u+v+2*s

private theorem up : 0<u := log_pos (by norm_num)
private theorem vp : 0<v := log_pos (by norm_num)
private theorem sp : 0<s := Real.sqrt_pos.mpr (mul_pos up vp)
private theorem ss : s^2=u*v := Real.sq_sqrt (mul_pos up vp).le

private theorem atom (n i j : ℕ) :
    1/((7:ℝ)^(n+i)*13^(n+j))=exp (-((n+i:ℕ):ℝ)*u-((n+j:ℕ):ℝ)*v) := by
  rw [show -((n+i:ℕ):ℝ)*u-((n+j:ℕ):ℝ)*v =
    -(((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v) by ring,exp_neg,exp_add,exp_nat_mul,exp_nat_mul]
  simp [u,v,one_div,Real.exp_log (by norm_num : (0:ℝ)<7),Real.exp_log (by norm_num : (0:ℝ)<13)]

private theorem weight_upper (n i j : ℕ) (h : cutoff n i≤j) :
    1/((7:ℝ)^(n+i)*13^(n+j)) ≤ exp (-(n:ℝ)*rate+(u+v)/2) := by
  have prod : 4*(n:ℝ)*(n+1)≤(2*(i:ℝ)+1)*(2*(j:ℝ)+1) := by exact_mod_cast (cutoff_le n i j).mp h
  let A := u*((i:ℝ)+1/2)
  let B := v*((j:ℝ)+1/2)
  have apos : 0≤A := mul_nonneg up.le (by positivity)
  have bpos : 0≤B := mul_nonneg vp.le (by positivity)
  have lower : ((n:ℝ)*s)^2≤A*B := by
    rw [mul_pow,ss]
    dsimp [A,B]
    have P : (n:ℝ)^2≤((i:ℝ)+1/2)*((j:ℝ)+1/2) := by nlinarith only [prod,Nat.cast_nonneg n (α:=ℝ)]
    nlinarith only [mul_le_mul_of_nonneg_right P (mul_pos up vp).le]
  have mg : 2*(n:ℝ)*s≤A+B := by
    have hs := sp
    apply (sq_le_sq₀ (by positivity) (add_nonneg apos bpos)).mp
    nlinarith only [lower,sq_nonneg (A-B)]
  rw [atom,exp_le_exp]
  dsimp [A,B] at mg
  push_cast
  unfold rate
  linarith only [mg]

private theorem strip_nonneg (n i : ℕ) : 0≤stripMass n i := by
  unfold stripMass
  positivity

private theorem atom_lower (n i j : ℕ) (hj : cutoff n i≤j) :
    (1-1/7:ℝ)/((7:ℝ)^(n+i)*13^(n+j))≤tailMass n := by
  have norm : (0:ℝ)≤1-1/7 := by norm_num
  by_cases hi : i<stop n
  · have one : (1-1/7:ℝ)/((7:ℝ)^(n+i)*13^(n+j))≤stripMass n i := by
      unfold stripMass
      gcongr <;> norm_num
    apply one.trans
    unfold tailMass
    exact le_add_of_le_of_nonneg (single_le_sum (fun k _ => strip_nonneg n k) (mem_range.mpr hi))
      (by positivity)
  · have cmp : 1/((7:ℝ)^(n+i)*13^(n+j))≤1/((7:ℝ)^(n+stop n)*13^n) := by
      gcongr <;> norm_num <;> omega
    have small : (1-1/7:ℝ)/((7:ℝ)^(n+i)*13^(n+j))≤1/((7:ℝ)^(n+i)*13^(n+j)) := by
      gcongr
      norm_num
    exact (small.trans cmp).trans <| le_add_of_nonneg_left (sum_nonneg (fun k _ => strip_nonneg n k))

/-- Bounds with the same sharp exponential rate, valid at every integer threshold. -/
theorem finite_rate_bounds (n : ℕ) :
    (1-1/7:ℝ)*exp (-(n:ℝ)*rate-rate)≤tailMass n ∧
    tailMass n≤((stop n:ℝ)+1)*exp (-(n:ℝ)*rate+(u+v)/2) := by
  constructor
  · let A := ((n:ℝ)+1)*s/u
    let B := ((n:ℝ)+1)*s/v
    let i := ⌈A⌉₊
    let j := ⌈B⌉₊
    have a : 0≤A := div_nonneg (mul_nonneg (by positivity) sp.le) up.le
    have b : 0≤B := div_nonneg (mul_nonneg (by positivity) sp.le) vp.le
    have eqp : A*B=((n:ℝ)+1)^2 := by
      calc A*B = ((n:ℝ)+1)^2*(s^2/(u*v)) := by dsimp [A,B]; ring
           _ = _ := by rw [ss,div_self (mul_ne_zero up.ne' vp.ne'),mul_one]
    have ok : cutoff n i≤j := by
      apply (cutoff_le n i j).mpr
      have p := mul_le_mul (Nat.le_ceil A) (Nat.le_ceil B) b (Nat.cast_nonneg i (α:=ℝ))
      rw [eqp] at p
      exact_mod_cast (show 4*(n:ℝ)*(n+1)≤(2*(i:ℝ)+1)*(2*(j:ℝ)+1) by
        dsimp only [i,j] at *; nlinarith only [p,Nat.cast_nonneg n (α:=ℝ),
          Nat.cast_nonneg ⌈A⌉₊ (α:=ℝ),Nat.cast_nonneg ⌈B⌉₊ (α:=ℝ)])
    have boundi : (i:ℝ)*u≤((n:ℝ)+1)*s+u := by
      have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one a).le up.le
      simpa [i,A,add_mul,div_mul_cancel₀ _ up.ne'] using hh
    have boundj : (j:ℝ)*v≤((n:ℝ)+1)*s+v := by
      have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one b).le vp.le
      simpa [j,B,add_mul,div_mul_cancel₀ _ vp.ne'] using hh
    apply le_trans _ (atom_lower n i j ok)
    rw [div_eq_mul_one_div (1-1/7:ℝ) ((7:ℝ)^(n+i)*13^(n+j)),atom]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [exp_le_exp]
    push_cast
    unfold rate
    linarith only [boundi,boundj]
  · let E := exp (-(n:ℝ)*rate+(u+v)/2)
    have pt (i : ℕ) : stripMass n i≤E := by
      apply le_trans _ (weight_upper n i _ (le_refl _))
      unfold stripMass
      gcongr
      norm_num
    have last : cutoff n (stop n)≤0 := by rw [cutoff_le]; unfold stop; nlinarith
    have endpt : 1/((7:ℝ)^(n+stop n)*13^n)≤E := by simpa [E] using weight_upper n _ 0 last
    have sum := add_le_add (Finset.sum_le_sum (s:=range (stop n)) (fun i _ => pt i)) endpt
    simpa [tailMass,E,add_mul] using sum

theorem logarithmic_rate :
    Tendsto (fun n : ℕ => log (tailMass n)/(n:ℝ)) atTop (𝓝 (-rate)) := by
  have small : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have van (c : ℝ) : Tendsto (fun n : ℕ => c/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  let lo := fun n : ℕ => -rate + (log (1-1/7:ℝ)-rate)/(n:ℝ)
  let hi := fun n : ℕ => -rate + (log 5+(u+v)/2)/(n:ℝ)+2*(log (n:ℝ)/(n:ℝ))
  have llo : Tendsto lo atTop (𝓝 (-rate)) := by simpa [lo] using (van (log (1-1/7:ℝ)-rate)).const_add (-rate)
  have lhi : Tendsto hi atTop (𝓝 (-rate)) := by
    simpa [hi] using ((van (log 5+(u+v)/2)).const_add (-rate)).add (small.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' llo lhi
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have lp : (0:ℝ)<(1-1/7:ℝ)*exp (-(n:ℝ)*rate-rate) := by positivity
    have le := Real.log_le_log lp (finite_rate_bounds n).1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at le
    dsimp [lo]
    apply (le_div_iff₀ np).mpr
    field_simp
    linarith only [le]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have non : 0<tailMass n := lt_of_lt_of_le (by positivity) (finite_rate_bounds n).1
    have K : (stop n:ℝ)+1≤5*(n:ℝ)^2 := by
      unfold stop; push_cast
      have h : (1:ℝ)≤n := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr h) np.le]
    have le := Real.log_le_log non ((finite_rate_bounds n).2.trans
      (mul_le_mul_of_nonneg_right K (Real.exp_pos _).le))
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_exp] at le
    dsimp [hi]
    apply (div_le_iff₀ np).mpr
    field_simp
    norm_num at le ⊢
    linarith only [le]

#print axioms finite_rate_bounds
#print axioms logarithmic_rate
end ErdosStraus.PrimePositionFlatRate
