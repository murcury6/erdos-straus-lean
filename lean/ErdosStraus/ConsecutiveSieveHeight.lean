import ErdosStraus.FourPrimeBothTypes

namespace ErdosStraus.ConsecutiveSieveHeight

open Finset Filter FourPrimeTypeIDensity SieveCutoff
open scoped Classical

/-- A sorted completion with the indicated prime divisibility pattern. -/
def Completion (typeI : Bool) (k p x y z : ℕ) : Prop :=
  x<y ∧ y<z ∧ p∣z ∧ (if typeI then ¬p∣y else p∣y) ∧
    (k:ℚ)/p=1/x+1/y+1/z

theorem residual_cross {k p h x y z : ℕ} (hp : 0<p) (hx : 0<x) (hy : 0<y)
    (hz : 0<z) (he : k*x=p+h) (eqn : (k:ℚ)/p=1/x+1/y+1/z) :
    h*y*z=p*x*(y+z) := by
  have nz (n : ℕ) (hn : 0<n) : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  field_simp [nz _ hp,nz _ hx,nz _ hy,nz _ hz] at eqn
  have he' : (k:ℚ)*x=p+h := by exact_mod_cast he
  exact_mod_cast (show (h:ℚ)*y*z=p*x*(y+z) by nlinarith only [eqn,congrArg (·*((y:ℚ)*z)) he'])

private def coeff (typeI : Bool) (p x : ℕ) : ℕ := if typeI then p^2 else p*x

/-- The largest denominator has an affine formula in the marked divisor q,
so different marks give different sorted triples of the same type. -/
theorem completion_with_height {k p h x q : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hs : h<p) (he : k*x=p+h) (hq : 1<q) (hd : q∣x)
    (t : Bool) (hc : (if t then (k:ZMod h) else 1)*(q:ZMod h) = -1) :
    ∃ y z : ℕ, Completion t k p x y z ∧ h*z=p*x+coeff t p x*q := by
  have hx : 0<x := by by_contra! hb; simp [show x=0 by omega] at he; omega
  cases t with
  | true =>
    obtain ⟨y,z,⟨xy,yz,py,pz,eqn⟩,hy⟩ :=
      typeI_of_complement hp hk hh hs he hd (by simpa using hc)
    refine ⟨y,z,⟨xy,yz,pz,py,eqn⟩,?_⟩
    let u := x/q
    have hu : 0<u := Nat.div_pos (Nat.le_of_dvd hx hd) (by omega)
    have ux : u*q=x := Nat.div_mul_cancel hd
    change h*y=p*x+x*u at hy
    have cross := residual_cross hp.pos hx (hx.trans xy) ((hx.trans xy).trans yz) he eqn
    have rat : u*z=p*y := by
      apply Nat.eq_of_mul_eq_mul_left hx
      nlinarith only [cross,congrArg (·*z) hy]
    change h*z=p*x+p^2*q
    apply Nat.eq_of_mul_eq_mul_left hu
    nlinarith only [congrArg (h*·) rat,congrArg (p*·) hy,congrArg (p^2*·) ux]
  | false =>
    have hqres : (q:ZMod h) = -1 := by simpa using hc
    have hdiv : x*q∣x^2 := by simpa [pow_two] using Nat.mul_dvd_mul_left x hd
    have hres : ((x*q:ℕ):ZMod h) = -(x:ZMod h) := by simp [hqres]
    have hne : x*q≠x := (by simpa using Nat.mul_lt_mul_of_pos_left hq hx : x<x*q).ne'
    obtain ⟨z,y,xz,xy,_,pz,py,hz,eqn⟩ := FourPrimeShifts.typeII_of_divisor hp hk hh hs he hdiv hres hne
    have eqn' : (k:ℚ)/p=1/x+1/y+1/z := by rw [eqn]; ring
    have cross := residual_cross hp.pos hx (hx.trans xy) (hx.trans xz) he eqn'
    have rat : q*y=z := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hx)
      nlinarith only [cross,congrArg (·*y) hz]
    have yz : y<z := rat ▸ (by simpa using Nat.mul_lt_mul_of_pos_right hq (hx.trans xy))
    exact ⟨y,z,⟨xy,yz,pz,py,eqn'⟩,by simpa [coeff,Nat.mul_assoc] using hz⟩

/-- If an integer has at least 2L distinct marked prime divisors, at least L
of them are at most its L-th root. -/
theorem many_small_factors {x L : ℕ} (hx : 0<x) (hL : 0<L) (S : Finset ℕ)
    (hS : S⊆x.primeFactors) (hsize : 2*L≤S.card) :
    L≤(S.filter fun q => q^L≤x).card := by
  classical
  let B := S.filter fun q => ¬q^L≤x
  have hbig : B.card<L := by
    by_contra! hb
    have hn : B.Nonempty := card_pos.mp (hL.trans_le hb)
    have hprod : x^B.card < (∏ q∈B,q)^L := by
      rw [←prod_pow]
      simpa using (prod_lt_prod_of_nonempty (s:=B) (f:=fun _ => x) (g:=fun q => q^L)
        (fun _ _ => hx) (fun _ hq => lt_of_not_ge (mem_filter.mp hq).2) hn)
    have hd := (prod_dvd_prod_of_subset B x.primeFactors id ((filter_subset ..).trans hS)).trans
      (Nat.prod_primeFactors_dvd x)
    have hle : (∏ q∈B,q)^L ≤ x^L := Nat.pow_le_pow_left (Nat.le_of_dvd hx hd) L
    exact (not_lt_of_ge (Nat.pow_le_pow_right hx hb)) (hprod.trans_le hle)
  have sum := S.filter_card_add_filter_neg_card_eq_card (fun q => q^L≤x)
  change _+B.card=S.card at sum
  omega

/-- Count distinct largest denominators and keep the quantitative height
bound in integer arithmetic. For L>0 the displayed power inequality implies
h*z ≤ 2*p²*p^(1/L). -/
def ShortHeight (t : Bool) (k p h x L : ℕ) : Prop :=
  ∃ W : Finset ℕ, L≤W.card ∧ ∀ z∈W, ∃ y, Completion t k p x y z ∧
    (h*z)^L ≤ (2*p^2)^L*p

theorem short_height_of_marks {k p h x L : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hs : h<p) (he : k*x=p+h) (hL : 0<L) (t : Bool) (S : Finset ℕ)
    (hS : S⊆x.primeFactors) (hsize : 2*L≤S.card)
    (hclass : ∀ q∈S, (if t then (k:ZMod h) else 1)*(q:ZMod h) = -1) :
    ShortHeight t k p h x L := by
  classical
  have hx : 0<x := by by_contra! hb; simp [show x=0 by omega] at he; omega
  have hxp : x<p := by have := Nat.mul_le_mul_right x hk; omega
  let A := S.filter fun q => q^L≤x
  have Aprop (q : A) := Nat.mem_primeFactors.mp (hS (mem_filter.mp q.property).1)
  have pick (q : A) := completion_with_height hp hk hh hs he (Aprop q).1.one_lt
    (Aprop q).2.1 t (hclass q (mem_filter.mp q.property).1)
  choose y z hc hz using pick
  have cpos : 0<coeff t p x := by cases t <;> simp [coeff,hp.pos,hx]
  have cinj : Function.Injective z := by
    intro a b hab
    have e := (hz a).symm.trans ((congrArg (h*·) hab).trans (hz b))
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left cpos (Nat.add_left_cancel e))
  refine ⟨univ.image z,?_,?_⟩
  · rw [card_image_of_injective _ cinj,card_univ,Fintype.card_coe]
    exact many_small_factors hx hL S hS hsize
  · intro v hv
    obtain ⟨q,_,rfl⟩ := mem_image.mp hv
    refine ⟨y q,hc q,?_⟩
    have px : p*x≤p^2 := by simpa [pow_two] using Nat.mul_le_mul_left p hxp.le
    have hcoef : coeff t p x ≤ p^2 := by cases t <;> simp [coeff,px]
    have hq := (Aprop q).1.one_le
    have hbound : h*z q≤(2*p^2)*q.val := by
      rw [hz q]
      have e := Nat.mul_le_mul_right q.val hcoef
      have f := Nat.mul_le_mul_left (p^2) hq
      nlinarith only [px,e,f]
    calc
      _ ≤ ((2*p^2)*q.val)^L := Nat.pow_le_pow_left hbound L
      _ = (2*p^2)^L*q.val^L := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ ((mem_filter.mp q.property).2.trans hxp.le)

private noncomputable def target (t : Bool) (k h : ℕ) (hu : k.Coprime h) : (ZMod h)ˣ :=
  if t then twist k h hu else -1

private theorem target_eqn (t : Bool) (k h : ℕ) (hu : k.Coprime h) :
    (if t then (k:ZMod h) else 1)*(target t k h hu : ZMod h) = -1 := by
  cases t
  · simp [target]
  · let u := ZMod.unitOfCoprime k hu
    change (u : ZMod h)*(↑(-u⁻¹) : ZMod h) = -1
    simp

/-- For each fixed admissible shift and either type, only a power-saving
exceptional set of primes fails to give order log log X distinct completions
with largest denominator ≤ 2 p² p^(1/L)/h, L=floor(c log log X). -/
theorem near_quadratic_prime_bound (k h : ℕ) (hk : 2≤k) (hh : 0<h) (hu : k.Coprime h)
    (δ : ℝ) (hδ : 0<δ) (hdim : δ<1/(32*(h.totient:ℝ))) :
    ∃ c : ℝ, 0<c ∧ ∀ t : Bool, ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ h<p ∧ k∣p+h ∧
        ¬ShortHeight t k p h ((p+h)/k) ⌊c*logLog X⌋₊} : ℝ) ≤
        3*X*(Real.log X)^(-(1+δ)) := by
  classical
  letI : NeZero h := ⟨hh.ne'⟩
  let a (t : Bool) := (target t k h hu : ZMod h).val
  have hres (t : Bool) : ((a t : ℕ):ZMod h)=(target t k h hu : ZMod h) := ZMod.natCast_zmod_val _
  have param (t : Bool) := few_shifted_factors_in_class h h (a t) (max h k) hh (le_max_left ..)
    hh (ZMod.val_lt _) ((ZMod.isUnit_iff_coprime (a t) h).mp ((hres t) ▸ (target t k h hu).isUnit))
    δ hδ hdim
  choose w hw hbound using param
  let c := min (w false) (w true)/2
  have hc : 0<c := div_pos (lt_min (hw _) (hw _)) (by norm_num)
  have cmin (t : Bool) : 2*c≤w t := by
    dsimp [c]
    cases t
    · linarith only [min_le_left (w false) (w true)]
    · linarith only [min_le_right (w false) (w true)]
  refine ⟨c,hc,fun t => ?_⟩
  filter_upwards [hbound t,(logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop (1:ℝ)] with X hb hlarge
  apply le_trans _ hb
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hph,hkd,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! hmany
  let S := marked p h h (a t) (max h k)
  let L := ⌊c*logLog X⌋₊
  have hL : 0<L := Nat.floor_pos.mpr hlarge
  have he : k*((p+h)/k)=p+h := Nat.mul_div_cancel' hkd
  have logpos : 0≤logLog X := by
    change 1≤c*logLog X at hlarge
    by_contra! E
    linarith only [mul_neg_of_pos_of_neg hc E,hlarge]
  have size : 2*L ≤ S.card := by
    have floorle : (L:ℝ)≤c*logLog X := Nat.floor_le (mul_nonneg hc.le logpos)
    have cap := mul_le_mul_of_nonneg_right (cmin t) logpos
    change w t * logLog X < (S.card:ℝ) at hmany
    exact_mod_cast (show (2:ℝ)*L≤S.card by linarith only [floorle,cap,hmany])
  have hx : 0<(p+h)/k := Nat.div_pos (Nat.le_of_dvd (by omega) hkd) (by omega)
  apply hbad (short_height_of_marks hp hk hh hph he hL t S ?_ size ?_)
  · intro q hq
    obtain ⟨hf,hl,_⟩ := mem_filter.mp hq
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hf
    have hqk : k<q := (le_max_right h k).trans_lt hl
    rw [←he] at hd
    exact Nat.mem_primeFactors.mpr ⟨hprime,(hprime.dvd_mul.mp hd).resolve_left
      (fun h => hqk.not_ge (Nat.le_of_dvd (by omega) h)),hx.ne'⟩
  · intro q hq
    have hqZ : (q:ZMod h) = (target t k h hu : ZMod h) := ZMod.val_injective h
      (by simpa [a,ZMod.val_natCast] using (mem_filter.mp hq).2.2)
    rw [hqZ,target_eqn]

#print axioms completion_with_height
#print axioms near_quadratic_prime_bound

end ErdosStraus.ConsecutiveSieveHeight
