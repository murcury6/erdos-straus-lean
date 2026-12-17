import ErdosStraus.PrimePositionFlatRate

namespace ErdosStraus.PrimePositionFlatWindow

open Real Finset PrimePositionFlatTail PrimePositionFlatRate

private theorem pos_u : 0 < u := log_pos (by norm_num)
private theorem pos_v : 0 < v := log_pos (by norm_num)
private theorem sq_s : s ^ 2 = u * v := sq_sqrt (mul_pos pos_u pos_v).le

private theorem slope_bounds : u ≤ s ∧ s ≤ 2*u := by
  have uv : u ≤ v := log_le_log (by norm_num) (by norm_num)
  have vu : v ≤ 2*u := by
    calc v ≤ log ((7:ℝ)^2) := log_le_log (by norm_num) (by norm_num)
         _ = _ := by rw [Real.log_pow]; rfl
  have sp : 0 ≤ s := sqrt_nonneg _
  have p := pos_u
  constructor
  · apply (sq_le_sq₀ p.le sp).mp
    nlinarith only [sq_s,mul_le_mul_of_nonneg_left uv p.le]
  · apply (sq_le_sq₀ sp (by positivity)).mp
    nlinarith only [sq_s,mul_le_mul_of_nonneg_left vu p.le,sq_nonneg u]

private noncomputable def start (n : ℕ) : ℕ := ⌈((n:ℝ)+1)*s/u⌉₊

private theorem index_lt {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ n.sqrt) :
    start n+d < stop n := by
  have two : ((n:ℝ)+1)*s/u ≤ 2*((n:ℝ)+1) := by
    apply (div_le_iff₀ pos_u).mpr
    nlinarith only [mul_le_mul_of_nonneg_left slope_bounds.2 (show 0≤(n:ℝ)+1 by positivity)]
  have ceil : start n ≤ 2*(n+1) := by
    apply Nat.ceil_le.mpr
    push_cast
    exact two
  have dn := hd.trans (Nat.sqrt_le_self n)
  unfold stop
  nlinarith only [ceil,dn,hn,Nat.zero_le ((n-2)*(n-2)),Nat.mul_le_mul_right (n+1) hn]

/-- The integer points obtained by rounding a tangent segment all have the
same lower mass bound. The quadratic slack absorbs the horizontal displacement. -/
private theorem strip_lower (n d : ℕ) (hd : d ≤ n.sqrt) :
    (1-1/7:ℝ)*exp (-(n:ℝ)*rate-rate) ≤ stripMass n (start n+d) := by
  let A := ((n:ℝ)+1)*s/u
  let B := ((n:ℝ)+1)*s/v
  let m := u/v
  let J := B-m*d
  let j := ⌈J⌉₊
  let i := start n+d
  have un := pos_u.ne'
  have vn := pos_v.ne'
  have sn : 0≤s := sqrt_nonneg _
  have An : 0≤A := div_nonneg (mul_nonneg (by positivity) sn) pos_u.le
  have mn : 0≤m := div_nonneg pos_u.le pos_v.le
  have m1 : m≤1 := (div_le_one pos_v).mpr (log_le_log (by norm_num) (by norm_num))
  have mu : m*v=u := div_mul_cancel₀ _ vn
  have aeq : A*u=((n:ℝ)+1)*s := div_mul_cancel₀ _ un
  have beq : B*v=((n:ℝ)+1)*s := div_mul_cancel₀ _ vn
  have bm : B=A*m := by
    dsimp [A,B,m]
    field_simp
  have ab : A*B=((n:ℝ)+1)^2 := by
    calc A*B = ((n:ℝ)+1)^2*(s^2/(u*v)) := by dsimp [A,B]; ring
         _ = _ := by rw [sq_s,div_self (mul_ne_zero un vn),mul_one]
  have an : (n:ℝ)+1≤A := by
    apply (le_div_iff₀ pos_u).mpr
    exact mul_le_mul_of_nonneg_left slope_bounds.1 (by positivity)
  have dne : (d:ℝ) ≤ n := by exact_mod_cast hd.trans (Nat.sqrt_le_self n)
  have dsq : (d:ℝ)^2 ≤ n := by exact_mod_cast Nat.le_sqrt'.mp hd
  have jp : 0≤J := by
    dsimp [J]
    rw [bm]
    nlinarith only [mul_le_mul_of_nonneg_right (show (d:ℝ)≤A by linarith) mn]
  have ia : A+d≤(i:ℝ) := by
    dsimp [i,start]; push_cast
    exact add_le_add_right (Nat.le_ceil _) _
  have ja : J≤(j:ℝ) := Nat.le_ceil _
  have prod : (n:ℝ)*(n+1)≤(A+d)*J := by
    have h : (A+d)*J=A*B-m*(d:ℝ)^2 := by dsimp [J]; rw [bm]; ring
    rw [h,ab]
    nlinarith only [mul_le_mul_of_nonneg_right m1 (sq_nonneg (d:ℝ)),dsq]
  have ok : cutoff n i≤j := by
    apply (cutoff_le n i j).mpr
    have P := prod.trans (mul_le_mul ia ja jp (Nat.cast_nonneg i))
    exact_mod_cast (show 4*(n:ℝ)*(n+1)≤(2*(i:ℝ)+1)*(2*(j:ℝ)+1) by
      nlinarith only [P,Nat.cast_nonneg i (α:=ℝ),Nat.cast_nonneg j (α:=ℝ)])
  have ic : (i:ℝ)≤A+d+1 := by
    dsimp [i,start]; push_cast
    linarith only [(Nat.ceil_lt_add_one An).le]
  have jc : (j:ℝ)≤J+1 := (Nat.ceil_lt_add_one jp).le
  have weight : (i:ℝ)*u+(j:ℝ)*v≤2*((n:ℝ)+1)*s+u+v := by
    have it := mul_le_mul_of_nonneg_right ic pos_u.le
    have jt := mul_le_mul_of_nonneg_right jc pos_v.le
    have e : J*v=B*v-(d:ℝ)*u := by dsimp [J]; rw [←mu]; ring
    linarith only [it,jt,e,aeq,beq]
  have atom : 1/((7:ℝ)^(n+i)*13^(n+j)) =
      exp (-(((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v)) := by
    rw [exp_neg,exp_add,exp_nat_mul,exp_nat_mul]
    simp [u,v,one_div,Real.exp_log (by norm_num : (0:ℝ)<7),
      Real.exp_log (by norm_num : (0:ℝ)<13)]
  change _ ≤ stripMass n i
  calc
    _ ≤ (1-1/7:ℝ)*exp (-(((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [exp_le_exp]; push_cast; unfold rate
      linarith only [weight]
    _ = (1-1/7:ℝ)/((7:ℝ)^(n+i)*13^(n+j)) := by rw [←atom]; ring
    _ ≤ stripMass n i := by unfold stripMass; gcongr; norm_num

/-- At least floor(sqrt(n))+1 disjoint strips contribute within a constant
factor of the saddle. This yields the sharp square-root order from below. -/
theorem sqrt_window_lower (n : ℕ) (hn : 2≤n) :
    sqrt (n:ℝ) * ((1-1/7:ℝ)*exp (-(n:ℝ)*rate-rate)) ≤ tailMass n := by
  let S := Ico (start n) (start n + (n.sqrt+1))
  let W := (1-1/7:ℝ)*exp (-(n:ℝ)*rate-rate)
  have card : S.card=n.sqrt+1 := by simp [S,Nat.card_Ico]
  have mem {i : ℕ} (h : i ∈ S) : ∃ d≤n.sqrt, i=start n+d := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    exact ⟨i-start n,by omega,by omega⟩
  have sub : S⊆range (stop n) := fun i hi => by
    obtain ⟨d,hd,rfl⟩ := mem hi
    exact mem_range.mpr (index_lt hn hd)
  have sq : sqrt (n:ℝ) ≤ ((n.sqrt+1:ℕ):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' n).le⟩
  calc
    _ ≤ ((n.sqrt+1:ℕ):ℝ)*W := mul_le_mul_of_nonneg_right sq (by dsimp [W]; positivity)
    _ = ∑ _i∈S,W := by simp [card]
    _ ≤ ∑ i∈S,stripMass n i := Finset.sum_le_sum fun i hi => by
      obtain ⟨d,hd,rfl⟩ := mem hi
      exact strip_lower n d hd
    _ ≤ ∑ i∈range (stop n),stripMass n i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by unfold stripMass; positivity)
    _ ≤ tailMass n := by unfold tailMass; exact le_add_of_nonneg_right (by positivity)

#print axioms sqrt_window_lower
end ErdosStraus.PrimePositionFlatWindow
