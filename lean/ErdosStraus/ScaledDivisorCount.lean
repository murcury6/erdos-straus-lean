import ErdosStraus.PrimePositionScaleCounts

namespace ErdosStraus.ScaledDivisorCount

open Finset PrimePositionScaleCounts PrimePositionCounts FourPrimeTypeIDensity

/-- Admissible divisors at the scaled denominator N and the unscaled gap h. -/
def divisors (N h x : ℕ) : Finset ℕ :=
  (N*x^2).divisors.filter (fun e => x<e ∧ h∣e+x ∧ ¬e∣x^2)

private theorem cross {s p x k h y t : ℕ} (hs : 0<s) (hp : 0<p) (hx : 0<x)
    (hy : 0<y) (ht : 0<t) (shift : k*x=p+h) :
    ((k:ℚ)/(s*p:ℕ)=1/(s*x:ℕ)+1/y+1/(s*p*t:ℕ)) ↔
      h*t*y=x*y+(s*p)*x*t := by
  have sq : (s:ℚ)≠0 := by exact_mod_cast hs.ne'
  have pq : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have xq : (x:ℚ)≠0 := by exact_mod_cast hx.ne'
  have yq : (y:ℚ)≠0 := by exact_mod_cast hy.ne'
  have tq : (t:ℚ)≠0 := by exact_mod_cast ht.ne'
  have split : (k:ℚ)/(s*p) = 1/(s*x)+(h:ℚ)/(s*p*x) := by
    field_simp
    have sh : (k:ℚ)*x=p+h := by exact_mod_cast shift
    linear_combination sh
  push_cast
  rw [split,add_assoc,add_right_inj]
  constructor
  · intro e
    field_simp at e
    exact_mod_cast (show (h:ℚ)*t*y=x*y+(s*p)*x*t by linarith only [e])
  · intro e
    have er : (h:ℚ)*t*y=x*y+(s*p)*x*t := by exact_mod_cast e
    field_simp
    linarith only [er]

private theorem divisor_transfer {h x t e : ℕ} (hc : x.Coprime h) (he : e+x=h*t) (A : ℕ) :
    e∣A*x*t ↔ e∣A*x^2 := by
  have cop : e.Coprime h := by
    apply Nat.coprime_of_dvd
    intro q pr qe qh
    have qex : q∣e+x := he ▸ (qh.trans (dvd_mul_right h t))
    exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt ((Nat.dvd_add_iff_right qe).mpr qex) qh) hc
  have prod : h*(A*x*t) = (A*x)*e + A*x^2 := by
    calc
      _ = (A*x)*(h*t) := by ring
      _ = _ := by rw [←he]; ring
  have cancel : e∣h*(A*x*t) ↔ e∣A*x*t := ⟨cop.dvd_of_dvd_mul_left,
    fun d => d.trans (dvd_mul_left ..)⟩
  rw [←cancel,prod]
  exact (Nat.dvd_add_iff_right (dvd_mul_left ..)).symm

private theorem multiple_iff {N x y t e : ℕ} (hn : 0<N) (ep : 0<e) (bal : e*y=N*x*t) :
    N∣y ↔ e∣x*t := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left hn ?_⟩
    calc
      _ = N*x*t := by ring
      _ = _ := by rw [←bal]; ring
  · rintro ⟨u,hu⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left ep ?_⟩
    calc
      _ = N*(x*t) := by rw [bal]; ring
      _ = _ := by rw [hu]; ring

private theorem order_iff {N x y t e : ℕ} (hx : 0<x) (hy : 0<y) (bal : e*y=N*x*t) :
    y<N*t ↔ x<e := by
  have same : e*y=x*(N*t) := by rw [bal]; ring
  constructor
  · intro lt
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left lt hx).trans_eq same.symm)
  · intro lt
    exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right lt hy).trans_eq same)

private theorem recover {s p x k h : ℕ} (hs : 0<s) (hp : 0<p) (hx : 0<x)
    (hc : x.Coprime h) (shift : k*x=p+h) (r : OneDivisible k (s*p) (s*x)) :
    let N := s*p
    let t := r.val.2/N
    let e := h*t-x
    e ∈ divisors N h x ∧ e+x=h*t ∧ e*r.val.1=N*x*t ∧ r.val.2=N*t := by
  obtain ⟨⟨y,z⟩,xy,yz,free,⟨t,zt⟩,eqn⟩ := r
  change z=s*p*t at zt
  subst z
  dsimp only
  have hn := Nat.mul_pos hs hp
  rw [Nat.mul_div_cancel_left t hn]
  have yp : 0<y := by omega
  have tp : 0<t := by by_contra! bad; simp [show t=0 by omega] at yz
  have cr := (cross hs hp hx yp tp shift).mp eqn
  have lt : x<h*t := by
    by_contra! bad
    have := Nat.mul_le_mul_right y bad
    have := Nat.mul_pos (Nat.mul_pos hn hx) tp
    omega
  let e := h*t-x
  have ex : e+x=h*t := Nat.sub_add_cancel lt.le
  have ep : 0<e := Nat.sub_pos_of_lt lt
  have bal : e*y=s*p*x*t := by
    rw [←ex,Nat.add_mul] at cr
    omega
  have et : e∣s*p*x*t := ⟨y,bal.symm⟩
  have dd := (divisor_transfer hc ex (s*p)).mp et
  have tr : e∣x*t ↔ e∣x^2 := by simpa using divisor_transfer hc ex 1
  have no : ¬e∣x^2 := fun d => free ((multiple_iff hn ep bal).mpr (tr.mpr d))
  have hr : h∣e+x := by rw [ex]; exact dvd_mul_right h t
  exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dd,(Nat.mul_pos hn (pow_pos hx 2)).ne'⟩,
    (order_iff hx yp bal).mp yz,hr,no⟩,ex,bal,rfl⟩

/-- At every positive scale the strict one-divisible count is a finite divisor
count. The denominator p is allowed to be composite. -/
theorem exact_scaled_typeI {s p x k h : ℕ} (hs : 0<s) (hp : 0<p) (hx : 0<x)
    (hh : 0<h) (hsmall : h≤p) (hc : x.Coprime h) (shift : k*x=p+h) :
    typeICount k (s*p) (s*x) = (divisors (s*p) h x).card := by
  let N := s*p
  have hn : 0<N := Nat.mul_pos hs hp
  let A := OneDivisible k (s*p) (s*x)
  let B := divisors N h x
  let f (r : A) : B := ⟨h*(r.val.2/N)-x,(recover hs hp hx hc shift r).1⟩
  have inj : Function.Injective f := by
    intro r v same
    have e : h*(r.val.2/N)-x=h*(v.val.2/N)-x := congrArg Subtype.val same
    obtain ⟨mem,er,br,zr⟩ := recover hs hp hx hc shift r
    obtain ⟨_,ev,bv,zv⟩ := recover hs hp hx hc shift v
    have ts : r.val.2/N=v.val.2/N := Nat.eq_of_mul_eq_mul_left hh
      (er.symm.trans ((congrArg (·+x) e).trans ev))
    have ep : 0<h*(r.val.2/N)-x := hx.trans (mem_filter.mp mem).2.1
    apply Subtype.ext
    apply Prod.ext
    · apply Nat.eq_of_mul_eq_mul_left ep
      change (h*(r.val.2/N)-x)*r.val.1=(h*(r.val.2/N)-x)*v.val.1
      calc
        _ = N*x*(r.val.2/N) := br
        _ = _ := by rw [ts]; exact bv.symm
    · exact zr.trans ((congrArg (N*·) ts).trans zv.symm)
  have onto : Function.Surjective f := by
    intro e
    obtain ⟨ed,xe,⟨t,et⟩,free⟩ := mem_filter.mp e.property
    have ep := hx.trans xe
    have tp : 0<t := by by_contra! bad; simp [show t=0 by omega] at et; omega
    obtain ⟨y,ey⟩ := (divisor_transfer hc et N).mpr (Nat.dvd_of_mem_divisors ed)
    have bal := ey.symm
    have yp : 0<y := by
      by_contra! bad
      have pos := Nat.mul_pos (Nat.mul_pos hn hx) tp
      rw [show y=0 by omega,Nat.mul_zero] at ey
      omega
    have xp : s*x<y := by
      have lt : e.val<p*t := (show e.val<h*t by omega).trans_le (Nat.mul_le_mul_right t hsmall)
      apply Nat.lt_of_mul_lt_mul_right (show (s*x)*e.val < y*e.val from ?_)
      calc
        _ < (s*x)*(p*t) := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hs hx)
        _ = N*x*t := by dsimp [N]; ring
        _ = y*e.val := by rw [ey,Nat.mul_comm]
    have tr : e.val∣x*t ↔ e.val∣x^2 := by simpa using divisor_transfer hc et 1
    have fr : ¬N∣y := fun d => free (tr.mp ((multiple_iff hn ep bal).mp d))
    have cr : h*t*y=x*y+N*x*t := by rw [←et,Nat.add_mul,bal,Nat.add_comm]
    let r : A := ⟨(y,N*t),xp,(order_iff hx yp bal).mpr xe,fr,dvd_mul_right ..,
      (cross hs hp hx yp tp shift).mpr cr⟩
    refine ⟨r,Subtype.ext ?_⟩
    change h*(N*t/N)-x=e.val
    rw [Nat.mul_div_cancel_left t hn,←et]
    omega
  simpa [typeICount,A,B,N] using Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)

#print axioms exact_scaled_typeI

end ErdosStraus.ScaledDivisorCount
