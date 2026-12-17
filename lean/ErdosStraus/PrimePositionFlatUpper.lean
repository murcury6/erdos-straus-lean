import ErdosStraus.PrimePositionFlatWindow
import ErdosStraus.PrimePositionFlatGeometric
import Mathlib.Analysis.Asymptotics.Theta

namespace ErdosStraus.PrimePositionFlatUpper

open Finset Real PrimePositionFlatTail PrimePositionFlatRate
open scoped Classical

private theorem up : 0<u := log_pos (by norm_num)
private theorem vp : 0<v := log_pos (by norm_num)

private theorem su : s≤2*u := by
  have le : v≤2*u := by
    calc v ≤ log ((7:ℝ)^2) := log_le_log (by norm_num) (by norm_num)
         _ = _ := by rw [Real.log_pow]; rfl
  have hs : s^2=u*v := Real.sq_sqrt (mul_pos up vp).le
  have pu := up
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  change s^2 ≤ (2*u)^2
  nlinarith only [hs,mul_le_mul_of_nonneg_left le pu.le,sq_nonneg u]

/-- The quadratic loss at the minimizing real coordinate dominates a
two-sided linear loss on the square-root scale, up to an additive constant. -/
private theorem minorant {X c m : ℝ} (xp : 0<X) (mp : 1≤m) (cc : c≤2*m^2) :
    |X-c|/(3*m)-1 ≤ (X-c)^2/X := by
  have pos : 0<m := by linarith
  let d := |X-c|
  have dn : 0≤d := abs_nonneg _
  have ds : d^2=(X-c)^2 := sq_abs _
  change d/(3*m)-1≤_
  by_cases small : d≤m
  · have h : d/(3*m)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    exact le_trans (by linarith : d/(3*m)-1≤0) (div_nonneg (sq_nonneg _) xp.le)
  · have md : m≤d := by linarith
    have Xd : X≤2*m^2+d := by
      have le : X-c≤d := le_abs_self _
      linarith
    have mx : X≤3*m*d := by nlinarith only [Xd,mul_le_mul_of_nonneg_left md pos.le,
      mul_le_mul_of_nonneg_right mp dn]
    have bd : d/(3*m)≤(X-c)^2/X := by
      apply (div_le_div_iff₀ (by positivity) xp).mpr
      rw [←ds]
      nlinarith only [mul_le_mul_of_nonneg_left mx dn]
    linarith

private noncomputable def center (n : ℕ) : ℝ := (n:ℝ)*s/u
private noncomputable def width (n : ℕ) : ℝ := sqrt (n:ℝ)
private noncomputable def b (n : ℕ) : ℝ := u/(3*width n)
private noncomputable def J (n : ℕ) : ℕ := ⌊center n⌋₊
private noncomputable def const : ℝ := exp ((u+v)/2+2*u)

private theorem weight_bound {n i j : ℕ} (np : 1≤n) (ok : cutoff n i≤j) :
    1/((7:ℝ)^(n+i)*13^(n+j)) ≤
      (const*exp (-(n:ℝ)*rate))*exp (-b n*|(i:ℝ)-J n|) := by
  let X := (i:ℝ)+1/2
  let Y := (j:ℝ)+1/2
  let c := center n
  let m := width n
  have xp : 0<X := by dsimp [X]; positivity
  have mp : 1≤m := Real.one_le_sqrt.mpr (by exact_mod_cast np)
  have mp' : 0<m := by linarith
  have sq : m^2=n := sq_sqrt (Nat.cast_nonneg n)
  have cu : c*u=(n:ℝ)*s := div_mul_cancel₀ _ up.ne'
  have ss : s^2=u*v := Real.sq_sqrt (mul_pos up vp).le
  have cs : u*c^2=(n:ℝ)^2*v := by
    apply mul_right_cancel₀ up.ne'
    calc (u*c^2)*u=(c*u)^2 := by ring
         _ = _ := by rw [cu,mul_pow,ss]; ring
  have cc : c≤2*m^2 := by
    rw [sq]
    apply (div_le_iff₀ up).mpr
    nlinarith only [mul_le_mul_of_nonneg_left su (Nat.cast_nonneg n (α:=ℝ))]
  have prod : (n:ℝ)^2≤X*Y := by
    have pr : 4*(n:ℝ)*(n+1)≤(2*(i:ℝ)+1)*(2*(j:ℝ)+1) := by exact_mod_cast (cutoff_le n i j).mp ok
    dsimp [X,Y]
    nlinarith only [pr,Nat.cast_nonneg n (α:=ℝ)]
  have quad : u*((X-c)^2/X)≤X*u+Y*v-2*n*s := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ xp).mpr
    have id : (X*u+Y*v-2*n*s)*X-u*(X-c)^2=v*(X*Y-(n:ℝ)^2) := by
      linear_combination 2*X*cu-cs
    nlinarith only [id,mul_nonneg vp.le (sub_nonneg.mpr prod)]
  have pu := up
  have lin := mul_le_mul_of_nonneg_left (minorant xp mp cc) pu.le
  have bp : 0<b n := by change 0<u/(3*m); positivity
  have bu : b n≤u := by
    change u/(3*m)≤u
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left mp pu.le,pu]
  have ca : 0≤c := by
    change 0≤(n:ℝ)*s/u
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)) pu.le
  have f1 : (J n:ℝ)≤c := Nat.floor_le ca
  have f2 : c<(J n:ℝ)+1 := Nat.lt_floor_add_one _
  have ab : |(i:ℝ)-J n|≤|X-c|+1 := by
    rw [show (i:ℝ)-J n=(X-c)+(c-J n-1/2) by dsimp [X]; ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_le.mpr ⟨by linarith,by linarith⟩) _)
  have tilt := mul_le_mul_of_nonneg_left ab bp.le
  have cost : b n*|X-c|-u ≤ X*u+Y*v-2*n*s := by
    apply le_trans _ quad
    convert lin using 1
    dsimp only [b,m,width]
    ring
  have wt : -(((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v) ≤
      (u+v)/2+2*u+(-(n:ℝ)*rate)+(-b n*|(i:ℝ)-J n|) := by
    dsimp only [X,Y] at cost
    unfold rate
    push_cast
    linarith only [cost,tilt,bu]
  have atom : 1/((7:ℝ)^(n+i)*13^(n+j))=exp (-(((n+i:ℕ):ℝ)*u+((n+j:ℕ):ℝ)*v)) := by
    rw [exp_neg,exp_add,exp_nat_mul,exp_nat_mul]
    simp [u,v,one_div,Real.exp_log (by norm_num : (0:ℝ)<7),Real.exp_log (by norm_num : (0:ℝ)<13)]
  rw [atom,const,←exp_add,←exp_add,exp_le_exp]
  exact wt

/-- An explicit upper bound of square-root order for the staircase mass. -/
theorem sqrt_window_upper (n : ℕ) (hn : 1≤n) :
    tailMass n ≤ (2*exp ((u+v)/2+2*u)*(1+3/u))*sqrt (n:ℝ)*exp (-(n:ℝ)*rate) := by
  let W := const*exp (-(n:ℝ)*rate)
  let ker := fun i : ℕ => exp (-b n*|(i:ℝ)-J n|)
  have Wp : 0<W := by dsimp [W,const]; positivity
  have one (i : ℕ) : stripMass n i≤W*ker i := by
    apply le_trans _ (weight_bound hn (le_refl (cutoff n i)))
    unfold stripMass
    gcongr
    norm_num
  have last : cutoff n (stop n)≤0 := by rw [cutoff_le]; unfold stop; nlinarith
  have endpt : 1/((7:ℝ)^(n+stop n)*13^n)≤W*ker (stop n) := by simpa [W,ker] using weight_bound hn last
  have mp : 1≤width n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have ms : 0<width n := by linarith
  have bp : 0<b n := div_pos up (by positivity)
  have sum := PrimePositionFlatGeometric.sum_exp_abs_le (stop n+1) (J n) (b n) (Nat.cast_nonneg _) bp
  have mult : 1/(b n)=3*width n/u := by dsimp [b]; field_simp
  rw [mult] at sum
  calc
    tailMass n ≤ W*(∑ i∈range (stop n+1),ker i) := by
      rw [tailMass,Finset.sum_range_succ ker (stop n),mul_add,Finset.mul_sum]
      exact add_le_add (sum_le_sum fun i _ => one i) endpt
    _ ≤ W*(2*(1+3*width n/u)) := mul_le_mul_of_nonneg_left sum Wp.le
    _ ≤ (2*W*(1+3/u))*width n := by
      have cmp := mul_le_mul_of_nonneg_left mp Wp.le
      linear_combination (norm := ring_nf) 2*cmp
      exact le_rfl
    _ = _ := by dsimp [W,const,width]; ring

open Filter Asymptotics

/-- The flat-tail density has a square-root prefactor at its exponential rate. -/
theorem tailMass_isTheta :
    tailMass =Θ[atTop] (fun n : ℕ => sqrt (n:ℝ)*exp (-(n:ℝ)*rate)) := by
  let g := fun n : ℕ => sqrt (n:ℝ)*exp (-(n:ℝ)*rate)
  let c := (1-1/7:ℝ)*exp (-rate)
  have cp : 0<c := by dsimp [c]; positivity
  have gn (n : ℕ) : 0≤g n := by dsimp [g]; positivity
  have tn (n : ℕ) : 0≤tailMass n := le_trans (by positivity) (finite_rate_bounds n).1
  change tailMass =Θ[atTop] g
  constructor
  · refine isBigO_iff.mpr ⟨2*exp ((u+v)/2+2*u)*(1+3/u), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (tn n),Real.norm_eq_abs,abs_of_nonneg (gn n)]
    simpa only [g,mul_assoc] using sqrt_window_upper n hn
  · refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (gn n),Real.norm_eq_abs,abs_of_nonneg (tn n)]
    have lo : c*g n ≤ tailMass n := by
      refine le_trans (le_of_eq ?_) (PrimePositionFlatWindow.sqrt_window_lower n hn)
      dsimp [c,g]
      rw [sub_eq_add_neg (-(n:ℝ)*rate) rate,exp_add]
      ring
    calc g n = c⁻¹*(c*g n) := by rw [←mul_assoc,inv_mul_cancel₀ cp.ne',one_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_left lo (inv_nonneg.mpr cp.le)

#print axioms sqrt_window_upper
#print axioms tailMass_isTheta

end ErdosStraus.PrimePositionFlatUpper
