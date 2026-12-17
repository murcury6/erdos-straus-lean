import ErdosStraus.PrimePositionCubicSymmetry
import ErdosStraus.PrimePositionThreeExact

namespace ErdosStraus.PrimePositionThreePowerTower

open Finset PrimePositionCubicSymmetry PrimePositionCounts PrimePositionThreeExact

/-- Number of square divisors in the residue class of the negative target. -/
def fiber (m x n : ℕ) : ℕ := ((x^2).divisors.filter fun d => m ∣ d+n).card

/-- An exponent t records the gap 3^(t+1), starting with gap three. -/
def gap (t : ℕ) : ℕ := 3^(t+1)

/-- The residue 1+m generates the three lifts from m to 3m. -/
def Marks (t x : ℕ) : Prop := ∀ i<t, ∃ q∈x.primeFactors,
  x.factorization q=1 ∧ q ≡ 1+gap i [MOD 3*gap i]

private theorem partition (m x n : ℕ) (hm : 0<m) :
    fiber m x n = fiber (3*m) x n + fiber (3*m) x (n+m) +
      fiber (3*m) x (n+2*m) := by
  simp only [fiber,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [←Nat.add_assoc d n m,←Nat.add_assoc d n (2*m)]
  by_cases hd : m∣d+n
  · rw [if_pos hd]
    obtain ⟨l,hl⟩ := hd
    rw [hl,mul_comm 3 m,show m*l+m=m*(l+1) by ring,
      show m*l+2*m=m*(l+2) by ring]
    simp only [Nat.mul_dvd_mul_iff_left hm]
    split_ifs <;> omega
  · have bad : ¬ 3*m ∣ d+n := fun e => hd ((dvd_mul_left m 3).trans e)
    have bad' (j : ℕ) : ¬ 3*m ∣ (d+n)+j*m := by
      intro e
      exact hd ((Nat.dvd_add_left (dvd_mul_left m j)).mp ((dvd_mul_left m 3).trans e))
    simp [hd,bad,show ¬ 3*m ∣ d+n+m by simpa using bad' 1,bad' 2]

private theorem as_unit {m x n : ℕ} [NeZero m] (a : (ZMod m)ˣ)
    (ha : (a:ZMod m) = -(n:ZMod m)) : fiber m x n = countAt x a := by
  unfold fiber countAt
  congr 1
  ext d
  simp only [mem_filter,←ZMod.natCast_eq_zero_iff, Nat.cast_add,ha,eq_neg_iff_add_eq_zero]

private theorem rotate {m x n q : ℕ} (hm : 0<m) (h3 : 3∣m) (hc : n.Coprime (3*m))
    (hq : q∈x.primeFactors) (hv : x.factorization q=1) (hr : q ≡ 1+m [MOD 3*m]) :
    fiber (3*m) x n = fiber (3*m) x (n+m) := by
  let R := ZMod (3*m)
  letI : NeZero (3*m) := ⟨by positivity⟩
  have zero : (3:R)*m=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (3*m)
  obtain ⟨l,hl⟩ := h3
  have sq : (m:R)^2=0 := by
    have eq : (m:R)=3*(l:R) := by simpa using congrArg (fun b : ℕ => (b:R)) hl
    calc
      (m:R)^2 = (3*m)*l := by linear_combination (m:R)*eq
      _ = 0 := by rw [zero,zero_mul]
  let u : Rˣ := ⟨1+(m:R),1-(m:R),by linear_combination -sq,by linear_combination -sq⟩
  have hqR : (q:R)=u := by
    simpa [R,u] using (ZMod.natCast_eq_natCast_iff q (1+m) (3*m)).mpr hr
  have order : u^3=1 := by
    apply Units.ext
    change (1+(m:R))^3=1
    linear_combination ((m:R)+3)*sq+zero
  let a := -(ZMod.unitOfCoprime n hc)
  have ha : (a:R) = -(n:R) := by simp [a,R]
  have nm : (n:R)*m = ((n%3:ℕ):R)*m := by
    have eq : ((n%3:ℕ):R)+3*((n/3:ℕ):R)=(n:R) := by
      simpa using congrArg (fun b : ℕ => (b:R)) (Nat.mod_add_div n 3)
    linear_combination ((n/3:ℕ):R)*zero - (m:R)*eq
  have n3 : n%3 ≠ 0 := by
    intro e
    have c := hc.coprime_dvd_right (dvd_mul_right 3 m)
    have d := c.gcd_eq_one
    rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero e)] at d
    omega
  have step (v : Rˣ) := cubic_rotation hq hv u hqR order v
  rw [as_unit a ha]
  by_cases hn : n%3=1
  · have av : ((a*u:Rˣ):R) = -((n+m:ℕ):R) := by
      rw [Units.val_mul,ha]
      change -(n:R)*(1+m) = -((n+m:ℕ):R)
      rw [hn] at nm
      push_cast at *
      linear_combination -nm
    exact (step a).trans (as_unit (a*u) av).symm
  · have hn' : n%3=2 := by omega
    have av : ((a*u*u:Rˣ):R) = -((n+m:ℕ):R) := by
      simp only [Units.val_mul,ha]
      change -(n:R)*(1+m)*(1+m) = -((n+m:ℕ):R)
      rw [hn'] at nm
      push_cast at *
      linear_combination -2*nm - (n:R)*sq - zero
    exact (step a).trans ((step (a*u)).trans (as_unit (a*u*u) av).symm)

private theorem cop_gap {t n : ℕ} (h : n%3≠0) : n.Coprime (3*gap t) := by
  have c : n.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => h (Nat.mod_eq_zero_of_dvd hd))).symm
  exact c.mul_right (c.pow_right _)

private theorem lift_one {t x n q : ℕ} (hn : n%3≠0) (hq : q∈x.primeFactors)
    (hv : x.factorization q=1) (hr : q ≡ 1+gap t [MOD 3*gap t]) :
    3*fiber (3*gap t) x n = fiber (gap t) x n := by
  let m := gap t
  have hm : 0<m := by dsimp [m,gap]; positivity
  have h3 : 3∣m := by dsimp [m,gap]; rw [pow_succ]; exact dvd_mul_left .. 
  have keep : (n+m)%3≠0 := by have := Nat.mod_eq_zero_of_dvd h3; omega
  have e := rotate hm h3 (cop_gap hn) hq hv hr
  have f := rotate hm h3 (cop_gap keep) hq hv hr
  have s := partition m x n hm
  change fiber (3*m) x n = _ at e
  change fiber (3*m) x (n+m) = _ at f
  rw [show n+m+m=n+2*m by omega] at f
  change 3*fiber (3*m) x n = fiber m x n
  omega

/-- Each unit fiber in every marked three-power tower is an equal share
of the corresponding divisor fiber modulo three. -/
theorem exact_fiber {t x n : ℕ} (H : Marks t x) (hn : n%3≠0) :
    3^t * fiber (gap t) x n = fiber 3 x n := by
  induction t with
  | zero => simp [gap]
  | succ t ih =>
    obtain ⟨q,hq,hv,hr⟩ := H t (by omega)
    have lo := ih (fun i hi => H i (by omega))
    have step := lift_one hn hq hv hr
    rw [show gap (t+1)=3*gap t by simp [gap,pow_succ,mul_comm],pow_succ,mul_assoc,step,lo]

#print axioms exact_fiber

private theorem gap_properties (t : ℕ) : 3∣gap t ∧ 3≤gap t := by
  have eq : gap t = 3^t*3 := by simp [gap,pow_succ]
  have hp : 0<3^t := by positivity
  exact ⟨eq ▸ dvd_mul_left ..,by omega⟩

private theorem bottom_fiber {x n : ℕ} (h : n%3≠0) :
    fiber 3 x n = ((x^2).divisors.filter (fun d => d%3=3-n%3)).card := by
  unfold fiber
  congr 1
  ext d
  simp only [mem_filter,Nat.dvd_iff_mod_eq_zero]
  apply and_congr_right
  intro _
  rw [Nat.add_mod]
  omega

/-- Exact signed discrepancy at every power of three, for arbitrary
numerator. The factor product on the right is always positive. -/
theorem gap_discrepancy {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hl : gap t<p) (he : k*x=p+gap t) (H : Marks t x) :
    (3:ℤ)^t*(2*(typeIICount k p x:ℤ)-(typeICount k p x:ℤ)) =
      if p%3=1 then 0 else if k%3=1 then (threeBias x:ℤ) else -(threeBias x:ℤ) := by
  obtain ⟨div,lo⟩ := gap_properties t
  have pn : p%3≠0 := by
    intro e
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have hprod : k%3*(x%3)%3=p%3 := by
    rw [←Nat.mul_mod,he,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
    simp
  have xn : x%3≠0 := by intro e; simp [e] at hprod; omega
  have kn : k%3≠0 := by intro e; simp [e] at hprod; omega
  have both : 2*typeIICount k p x = fiber (gap t) x x := by
    have h := typeII_exact hp hk (by omega) hl he
    simpa [show ¬ gap t∣2 by intro d; have := Nat.le_of_dvd (by decide : 0<2) d; omega] using h
  have one : typeICount k p x = fiber (gap t) x (p*x) :=
    typeI_exact hp hk (by omega) hl he
  have pxn : (p*x)%3≠0 := by
    rw [Nat.mul_mod]
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;>
      rcases (show x%3=1 ∨ x%3=2 by omega) with e|e <;> rw [h,e] <;> decide
  have ci := exact_fiber H pxn
  have cii := exact_fiber H xn
  rw [←one,bottom_fiber pxn,Nat.mul_mod] at ci
  rw [←both,bottom_fiber xn] at cii
  have di := (square_residue_counts (show x≠0 by intro h; simp [h] at xn)
    (fun d => xn (Nat.mod_eq_zero_of_dvd d))).1
  have ci' := congrArg (fun d : ℕ => (d:ℤ)) ci
  have cii' := congrArg (fun d : ℕ => (d:ℤ)) cii
  push_cast at ci' cii'
  rw [mul_sub]
  rcases (show k%3=1 ∨ k%3=2 by omega) with k1|k1 <;>
    rcases (show x%3=1 ∨ x%3=2 by omega) with x1|x1 <;>
    norm_num [k1,x1] at hprod <;>
    norm_num [k1,x1,←hprod] at ci' cii' ⊢ <;> linarith only [ci',cii',di]

theorem equality_iff {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hl : gap t<p) (he : k*x=p+gap t) (H : Marks t x) :
    typeICount k p x = 2*typeIICount k p x ↔ p%3=1 := by
  have formula := gap_discrepancy hp hk hl he H
  have b : 0<threeBias x := by apply prod_pos; intro _ _; split <;> omega
  have pos : 0<(3:ℤ)^t := by positivity
  by_cases pr : p%3=1
  · simp [pr] at formula ⊢
    omega
  · refine ⟨fun eq => False.elim ?_,fun h => (pr h).elim⟩
    rw [eq,Nat.cast_mul,Nat.cast_ofNat,sub_self,mul_zero,if_neg pr] at formula
    split at formula <;> omega

#print axioms gap_discrepancy
#print axioms equality_iff

end ErdosStraus.PrimePositionThreePowerTower
