import ErdosStraus.PrimeSquareGap
import ErdosStraus.BinaryExceptionExtremal

namespace ErdosStraus.FourPrimeShifts

private theorem shift_split {k p c x : ℕ} (hp : 0 < p) (hx : 0 < x) (he : k*x=p+c) :
    (k : ℚ)/p = 1/x + (c:ℚ)/(p*x) := by
  have e : (k:ℚ)*x=p+c := by exact_mod_cast he
  have hp' : (p:ℚ) ≠ 0 := by positivity
  have hx' : (x:ℚ) ≠ 0 := by positivity
  field_simp
  linarith only [e]

private theorem coprime_shift {k p c x : ℕ} (hp : p.Prime) (hc : 0 < c)
    (hsmall : c < p) (he : k*x=p+c) : p.Coprime c ∧ x.Coprime c := by
  have hpc := hp.coprime_iff_not_dvd.mpr (fun h => hsmall.not_ge (Nat.le_of_dvd hc h))
  exact ⟨hpc,(Nat.coprime_add_self_left.mpr hpc).coprime_dvd_left
    (show x ∣ p+c by rw [←he]; exact dvd_mul_left ..)⟩

/-- If the prime factors of the proposed first denominator all have Jacobi
symbol +1 at an odd discriminant divisor of the shift, neither type works. -/
theorem quadratic_obstruction {p c x d : ℕ} (hp : p.Prime) (hc : 0<c)
    (hsmall : c<p) (he : 4*x=p+c) (hdc : d∣c) (hd : d%4=3)
    (split : ∀ q, q.Prime → q∣x → jacobiSym (q:ℤ) d=1) :
    ¬ CompositeShift.WithFirst 4 p x := by
  have hx : 0 < x := by omega
  obtain ⟨hpc,hxc⟩ := coprime_shift hp hc hsmall he
  have oddD : Odd d := Nat.odd_iff.mpr (by omega)
  have hxJ := BinomialShift.jacobi_one_of_prime_support d x hx split
  have hfour : jacobiSym 4 d=1 := by
    have hh := jacobiSym.sq_one' (a:=2) (b:=d)
      (show (2:ℤ).gcd d=1 by change Nat.gcd 2 d=1; exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    norm_num at hh ⊢
    exact hh
  have hpmod : (p:ℤ) ≡ 4*x [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have ed : (4:ℤ)*x-p=c := by omega
    rw [ed]
    exact_mod_cast hdc
  have hpJ : jacobiSym (p:ℤ) d = 1 := by
    rw [jacobiSym.mod_left' hpmod,jacobiSym.mul_left,hfour,hxJ,one_mul]
  have hN : 0 < p*x := Nat.mul_pos hp.pos hx
  have hNc := Nat.coprime_mul_iff_left.mpr ⟨hpc,hxc⟩
  have allN (q : ℕ) (hq : q.Prime) (hqN : q ∣ p*x) : jacobiSym (q:ℤ) d=1 := by
    rcases hq.dvd_mul.mp hqN with hqp | hqx
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]
    · exact split q hq hqx
  intro completion
  have binary := (CompositeShift.withFirst_iff_binary (m:=p*x)
    (by simpa using shift_split hp.pos hx he)).mp completion
  obtain ⟨D,hD,hm⟩ := (CompositeShift.binary_iff_divisor hc hN hNc).mp binary
  have hJ := BinomialShift.jacobi_one_of_prime_support d D
    (Nat.pos_of_dvd_of_pos hD (pow_pos hN 2))
    (fun q hq h => allN q hq (hq.dvd_of_dvd_pow (h.trans hD)))
  have hmod : (D:ℤ) ≡ -((p*x:ℕ):ℤ) [ZMOD (c:ℤ)] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using hm)
  have hmod' := hmod.of_dvd (show (d:ℤ) ∣ c by exact_mod_cast hdc)
  rw [jacobiSym.mod_left' hmod',jacobiSym.neg _ oddD,ZMod.χ₄_nat_three_mod_four hd,
    BinomialShift.jacobi_one_of_prime_support d (p*x) hN allN] at hJ
  norm_num at hJ

/-- A divisor in the twisted class gives a strict Type I triple. The
equation c*y=p*x+D recovers the divisor from the ordered triple. -/
theorem typeI_of_divisor {k p c x D : ℕ} (hp : p.Prime) (hk : 2≤k) (hc : 0<c) (hsmall : c<p)
    (he : k*x=p+c) (hD : D∣x^2) (hres : (D:ZMod c) = -(p*x:ℕ)) :
    ∃ y z : ℕ, x<y ∧ y<z ∧ ¬p∣y ∧ p∣z ∧ c*y=p*x+D ∧
      (k:ℚ)/p = 1/x + 1/y + 1/z := by
  have hx : 0<x := by by_contra! h; simp [show x=0 by omega] at he; omega
  have hxp : x<p := by have := Nat.mul_le_mul_right x hk; omega
  have hN := Nat.mul_pos hp.pos hx
  obtain ⟨hpc,hxc⟩ := coprime_shift hp hc hsmall he
  have hD' : D∣(p*x)^2 := by rw [mul_pow]; exact dvd_mul_of_dvd_right hD _
  obtain ⟨y,z,hy,hy0,hz0,eqn⟩ := binary_from_square_divisor hc hN
    (Nat.coprime_mul_iff_left.mpr ⟨hpc,hxc⟩) hD' hres
  have cross : c*y*z=(p*x)*(y+z) := by
    have yn : (y:ℚ)≠0 := by positivity
    have zn : (z:ℚ)≠0 := by positivity
    have nn : ((p*x:ℕ):ℚ)≠0 := by positivity
    field_simp at eqn
    exact_mod_cast (show (c:ℚ)*y*z=(p*x)*(y+z) by push_cast at eqn; linarith only [eqn])
  have xy : x<y := by
    by_contra! bad
    have hh := Nat.mul_le_mul_left c bad
    have hh' := Nat.mul_lt_mul_of_pos_right hsmall hx
    omega
  have yz : y<z := by
    have hDN : D<p*x := lt_of_le_of_lt (Nat.le_of_dvd (pow_pos hx 2) hD)
      (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right hxp hx)
    have hless : c*y<2*(p*x) := by omega
    have hz := Nat.mul_lt_mul_of_pos_right hless hz0
    by_contra! bad
    have hmul := Nat.mul_le_mul_left (p*x) bad
    nlinarith only [cross,hz,hmul]
  have py : ¬p∣y := by
    intro bad
    have hh : p∣p*x+D := hy ▸ dvd_mul_of_dvd_right bad c
    have hpd := (Nat.dvd_add_right (dvd_mul_right p x)).mp hh
    exact hxp.not_ge (Nat.le_of_dvd hx (hp.dvd_of_dvd_pow (hpd.trans hD)))
  have pz : p∣z := by
    have hh : p∣c*y*z := cross ▸ dvd_mul_of_dvd_left (dvd_mul_right p x) _
    rcases hp.dvd_mul.mp hh with hcy | h
    · exact False.elim ((hp.dvd_mul.mp hcy).elim (hp.coprime_iff_not_dvd.mp hpc) py)
    · exact h
  refine ⟨y,z,xy,yz,py,pz,hy,?_⟩
  rw [shift_split hp.pos hx he,add_assoc]
  exact congrArg (fun a : ℚ => 1/(x:ℚ)+a) (by simpa using eqn)

/-- The untwisted class gives Type II triples. Each marked divisor is
recovered from the oriented y; sorting a pair has at most two preimages. -/
theorem typeII_of_divisor {k p c x D : ℕ} (hp : p.Prime) (hk : 2≤k) (hc : 0<c) (hsmall : c<p)
    (he : k*x=p+c) (hD : D∣x^2) (hres : (D:ZMod c) = -(x:ZMod c)) (hne : D≠x) :
    ∃ y z : ℕ, x<y ∧ x<z ∧ y≠z ∧ p∣y ∧ p∣z ∧ c*y=p*x+p*D ∧
      (k:ℚ)/p = 1/x + 1/y + 1/z := by
  have hx : 0<x := by by_contra! h; simp [show x=0 by omega] at he; omega
  have hxp : x<p := by have := Nat.mul_le_mul_right x hk; omega
  obtain ⟨_,hxc⟩ := coprime_shift hp (by omega) hsmall he
  obtain ⟨u,v,hu,hu0,hv0,eqn⟩ := binary_from_square_divisor (by omega) hx hxc hD hres
  have ne : u≠v := by
    rintro rfl
    have nn : (x:ℚ)≠0 := by positivity
    have un : (u:ℚ)≠0 := by positivity
    field_simp at eqn
    have hh : c*u=2*x := by exact_mod_cast (show (c:ℚ)*u=2*x by linarith only [eqn])
    exact hne (by omega)
  have scaled : (c:ℚ)/(p*x) = 1/(p*u:ℕ)+1/(p*v:ℕ) := by
    have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    push_cast
    calc (c:ℚ)/(p*x) = (c/x)/p := by ring
         _ = (1/u+1/v)/p := by rw [eqn]
         _ = _ := by ring
  refine ⟨p*u,p*v,lt_of_lt_of_le hxp (Nat.le_mul_of_pos_right p hu0),
    lt_of_lt_of_le hxp (Nat.le_mul_of_pos_right p hv0),?_,dvd_mul_right ..,dvd_mul_right ..,?_,?_⟩
  · exact fun h => ne (Nat.eq_of_mul_eq_mul_left hp.pos h)
  · nlinarith only [congrArg (p * ·) hu]
  · rw [shift_split hp.pos hx he,scaled,add_assoc]

section Quartic
open scoped Pointwise
open BinaryExceptionExtremal

private def quarticState (s : Finset (ZMod 4)) (a : ZMod 4) (nonzero : Bool) : Prop :=
  if nonzero then 2 ∈ s ∨ ((a=1 ∨ a=3) ∧ s={0,1,3}) else a=0 ∧ s={0}

private instance (s : Finset (ZMod 4)) (a : ZMod 4) (b : Bool) :
    Decidable (quarticState s a b) := by unfold quarticState; infer_instance

/-- A square total product in a cyclic quotient of order four removes the
possibility of a single outside factor in the obstruction bound. -/
theorem quartic_square_target {l : List (ZMod 4)} (hsq : ∃ w, l.sum=w+w) :
    2 ∉ (l.map signedTriple).sum ↔ ∀ a ∈ l, a=0 := by
  have step : ∀ (r a : ZMod 4) (s : Finset (ZMod 4)) (b : Bool),
      quarticState s a b →
        quarticState (signedTriple r+s) (r+a) ((r != 0) || b) := by decide +kernel
  have states (w : List (ZMod 4)) :
      quarticState (w.map signedTriple).sum w.sum (w.any (· != 0)) := by
    induction w with
    | nil => decide +kernel
    | cons r w ih => exact step r _ _ _ ih
  have finish : ∀ (a : ZMod 4) (s : Finset (ZMod 4)) (b : Bool),
      quarticState s a b → (∃ w, a=w+w) → (2∉s ↔ b=false) := by decide +kernel
  simpa using (finish _ _ _ (states l) hsq)
end Quartic

end ErdosStraus.FourPrimeShifts
