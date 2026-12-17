import ErdosStraus.ConsecutiveSieveHeight

namespace ErdosStraus.ConsecutiveSieveHeight

private theorem gaps {k p h x y z : ℕ} {t : Bool} (hp : p.Prime) (hx : 0<x)
    (he : k*x=p+h) (hc : Completion t k p x y z) :
    p*x<h*y ∧ p*x<h*z ∧ (h*y-p*x)*(h*z-p*x)=(p*x)^2 := by
  obtain ⟨xy,yz,_,_,eqn⟩ := hc
  have hy := hx.trans xy
  have hz := hy.trans yz
  have cross := residual_cross hp.pos hx hy hz he eqn
  have hpx := Nat.mul_pos hp.pos hx
  have hY : p*x<h*y := by
    by_contra! hb
    nlinarith only [Nat.mul_le_mul_right z hb,cross,Nat.mul_pos hpx hy]
  have hZ : p*x<h*z := by
    by_contra! hb
    nlinarith only [Nat.mul_le_mul_right y hb,cross,Nat.mul_pos hpx hz]
  refine ⟨hY,hZ,?_⟩
  zify [hY.le,hZ.le] at cross ⊢
  nlinarith only [congrArg (fun b : ℤ => h*b) cross]

private theorem p_coprime_gap {p h x y : ℕ} (hp : p.Prime) (hh : 0<h) (hs : h<p)
    (hY : p*x≤h*y) (hpy : ¬p∣y) : p.Coprime (h*y-p*x) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p∣h*y := by
    simpa [Nat.sub_add_cancel hY] using dvd_add hd (dvd_mul_right p x)
  exact (hp.dvd_mul.mp he).elim (fun e => hs.not_ge (Nat.le_of_dvd hh e)) hpy

/-- In a strict triple having exactly one prime multiple, that multiple
must be the largest denominator. -/
theorem typeI_orientation {k p h x y z : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hs : h<p) (he : k*x=p+h) (xy : x<y) (yz : y<z)
    (one : (p∣y ∧ ¬p∣z) ∨ (¬p∣y ∧ p∣z)) (eqn : (k:ℚ)/p=1/x+1/y+1/z) :
    Completion true k p x y z := by
  rcases one with ⟨py,pz⟩|⟨py,pz⟩
  · exfalso
    have hx : 0<x := by by_contra! hb; simp [show x=0 by omega] at he; omega
    have xp : x<p := by have := Nat.mul_le_mul_right x hk; omega
    have hy := hx.trans xy
    have cross := residual_cross hp.pos hx hy (hy.trans yz) he eqn
    have hpx := Nat.mul_pos hp.pos hx
    have hY : p*x<h*y := by
      by_contra! hb
      nlinarith only [Nat.mul_le_mul_right z hb,cross,Nat.mul_pos hpx hy]
    have hZ : p*x<h*z := hY.trans (Nat.mul_lt_mul_of_pos_left yz hh)
    have prod : (h*y-p*x)*(h*z-p*x)=(p*x)^2 := by
      zify [hY.le,hZ.le] at cross ⊢
      nlinarith only [congrArg (fun b : ℤ => h*b) cross]
    have cop := (p_coprime_gap hp hh hs hZ.le pz).pow_left 2
    have dvd : p^2∣h*y-p*x := cop.dvd_of_dvd_mul_right (by rw [prod,mul_pow]; exact dvd_mul_right ..)
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hY) dvd
    have h2 : p*x<p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left xp hp.pos
    have lt1 := h2.trans_le h1
    have lt2 : p*x<h*z-p*x := lt1.trans_le (Nat.sub_le_sub_right (Nat.mul_le_mul_left h yz.le) _)
    have strict := (Nat.mul_lt_mul_of_pos_right lt1 hpx).trans_le (Nat.mul_le_mul_left _ lt2.le)
    exact strict.ne (by simpa [pow_two] using prod.symm)
  · exact ⟨xy,yz,pz,py,eqn⟩

/-- Every strict Type I height has one and only one positive integer index
with h*z=p*x+p²*a. -/
theorem height_index_exists {k p h x y z : ℕ} (hp : p.Prime) (_hk : 2≤k)
    (hh : 0<h) (hs : h<p) (he : k*x=p+h) (hc : Completion true k p x y z) :
    ∃! a : ℕ, h*z=p*x+p^2*a := by
  have hx : 0<x := by by_contra! hb; simp [show x=0 by omega] at he; omega
  obtain ⟨hY,hZ,prod⟩ := gaps hp hx he hc
  have hd := (p_coprime_gap hp hh hs hY.le hc.2.2.2.1).pow_left 2
  have hp2 : p^2∣(h*z-p*x) := hd.dvd_of_dvd_mul_left (by rw [prod,mul_pow]; exact dvd_mul_right ..)
  obtain ⟨a,ha⟩ := hp2
  refine ⟨a,by omega,fun b hb => ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by omega)

/-- The exact spectrum of Type I heights, including every non-squarefree
index. A bounded height event is thus determined by finitely many divisibility
tests on x². -/
theorem height_index_iff {k p h x a : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hs : h<p) (he : k*x=p+h) :
    (∃ y z : ℕ, Completion true k p x y z ∧ h*z=p*x+p^2*a) ↔
      a∣x^2 ∧ (k:ZMod h)*a=(-1:ZMod h) := by
  have hx : 0<x := by by_contra! hb; simp [show x=0 by omega] at he; omega
  have shift : (k:ZMod h)*x=p := by simpa using congrArg (fun n : ℕ => (n:ZMod h)) he
  constructor
  · rintro ⟨y,z,rep,hz⟩
    obtain ⟨hY,hZ,prod⟩ := gaps hp hx he rep
    have sub : h*z-p*x=p^2*a := by omega
    rw [sub,mul_pow] at prod
    have factor_eq : a*(h*y-p*x)=x^2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      simpa only [mul_assoc,mul_comm,mul_left_comm] using prod
    refine ⟨⟨_,factor_eq.symm⟩,?_⟩
    have hpc := hp.coprime_iff_not_dvd.mpr (fun d => hs.not_ge (Nat.le_of_dvd hh d))
    have hxc := (Nat.coprime_add_self_left.mpr hpc).coprime_dvd_left (show x∣p+h by rw [←he]; exact dvd_mul_left ..)
    have hpU := (ZMod.isUnit_iff_coprime p h).mpr hpc
    have hxU := (ZMod.isUnit_iff_coprime x h).mpr hxc
    have eqn : (0:ZMod h)=p*x+(p:ZMod h)^2*a := by
      simpa using congrArg (fun n : ℕ => (n:ZMod h)) hz
    apply (hpU.mul hxU).mul_left_cancel
    linear_combination -eqn + (p:ZMod h)*a*shift
  · rintro ⟨ha,htwist⟩
    let D := x^2/a
    have hD : D∣x^2 := Nat.div_dvd_of_dvd ha
    have hDpos := Nat.pos_of_dvd_of_pos hD (pow_pos hx 2)
    have Da : D*a=x^2 := Nat.div_mul_cancel ha
    have Dcast : (D:ZMod h)*a=(x:ZMod h)^2 := by
      simpa using congrArg (fun n : ℕ => (n:ZMod h)) Da
    have hres : (D:ZMod h) = -(p*x:ℕ) := by
      push_cast
      linear_combination (D:ZMod h)*htwist - (k:ZMod h)*Dcast - (x:ZMod h)*shift
    obtain ⟨y,z,xy,yz,py,pz,hy,eqn⟩ := FourPrimeShifts.typeI_of_divisor hp hk hh hs he hD hres
    have rep : Completion true k p x y z := ⟨xy,yz,pz,py,eqn⟩
    obtain ⟨hY,hZ,prod⟩ := gaps hp hx he rep
    rw [hy,Nat.add_sub_cancel_left,mul_pow] at prod
    have eqz : h*z-p*x=p^2*a := by
      apply Nat.eq_of_mul_eq_mul_left hDpos
      nlinarith only [prod,congrArg (p^2*·) Da]
    exact ⟨y,z,rep,by omega⟩

#print axioms height_index_exists
#print axioms height_index_iff
#print axioms typeI_orientation

private theorem prime_two_mod_three {n : ℕ} (hn : n%3=2) :
    ∃ q : ℕ, q.Prime ∧ q∣n ∧ q%3=2 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => contradiction
  | prime_mul p m hp ih =>
    have split : ∀ a b : Fin 3, (a.val*b.val)%3=2 → a.val=2 ∨ b.val=2 := by decide
    rw [Nat.mul_mod] at hn
    rcases split ⟨p%3,Nat.mod_lt _ (by decide)⟩ ⟨m%3,Nat.mod_lt _ (by decide)⟩ hn with h|h
    · exact ⟨p,hp,dvd_mul_right ..,h⟩
    · obtain ⟨q,hq,hd,he⟩ := ih h
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,he⟩

/-- At the first possible denominator for p=1 mod 4, a Type I completion
below the specified height exists exactly when x has a prime divisor in
class 2 mod 3 at most A. This determines the least possible height. -/
theorem first_height_threshold_iff {p x A : ℕ} (hp : p.Prime) (hs : 3<p)
    (he : 4*x=p+3) :
    (∃ y z : ℕ, Completion true 4 p x y z ∧ 3*z≤p*x+p^2*A) ↔
      ∃ q : ℕ, q.Prime ∧ q∣x ∧ q%3=2 ∧ q≤A := by
  have equiv (a : ℕ) : (4:ZMod 3)*(a:ZMod 3)=-1 ↔ a%3=2 := by
    have h4 : (4:ZMod 3)=1 := by decide
    have h2 : (-1:ZMod 3)=(2:ℕ) := by decide
    rw [h4,one_mul,h2,ZMod.natCast_eq_natCast_iff']
  constructor
  · rintro ⟨y,z,rep,hz⟩
    obtain ⟨a,ha,_⟩ := height_index_exists hp (by decide) (by decide) hs he rep
    obtain ⟨hd,ht⟩ := (height_index_iff hp (by decide) (by decide) hs he).mp ⟨y,z,rep,ha⟩
    have haA : a≤A := Nat.le_of_mul_le_mul_left (by omega : p^2*a≤p^2*A) (pow_pos hp.pos 2)
    obtain ⟨q,hq,had,hr⟩ := prime_two_mod_three ((equiv _).mp ht)
    exact ⟨q,hq,hq.dvd_of_dvd_pow (had.trans hd),hr,(Nat.le_of_dvd
      (by have := (equiv _).mp ht; omega) had).trans haA⟩
  · rintro ⟨q,hq,hd,hmod,hA⟩
    obtain ⟨y,z,rep,hz⟩ := (height_index_iff hp (by decide) (by decide) hs he).mpr
      ⟨hd.trans (by simp [pow_two]),(equiv _).mpr hmod⟩
    exact ⟨y,z,rep,hz ▸ Nat.add_le_add_left (Nat.mul_le_mul_left _ hA) _⟩

#print axioms first_height_threshold_iff

end ErdosStraus.ConsecutiveSieveHeight
