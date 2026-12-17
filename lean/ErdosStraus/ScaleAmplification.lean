import ErdosStraus.PrimePositionScaleCounts
import Mathlib.Data.Nat.Prime.Factorial

namespace ErdosStraus.ScaleAmplification

open PrimePositionCounts FourPrimeTypeIDensity PrimePositionScaleCounts

/-- A common scale forcing L Type I completions at all admissible gaps at most H+1. -/
def amplifier (H L p : ℕ) : ℕ := ((H+1)*(p+L+2)).factorial

private theorem split_identity {k p x h t r u : ℕ} (hp : 0<p) (hx : 0<x)
    (ht : 0<t) (hr : 0<r) (hu : 0<u) (edge : k*x=p+h) (gap : r+1=h*u) :
    (k:ℚ)/(t*r*p:ℕ) = 1/(t*r*x:ℕ)+1/(t*p*x*u:ℕ)+1/(t*r*p*x*u:ℕ) := by
  have ed : (k:ℚ)*x=p+h := by exact_mod_cast edge
  have ga : (r:ℚ)+1=h*u := by exact_mod_cast gap
  push_cast
  field_simp
  linear_combination (u:ℚ)*ed - ga

/-- The largest denominator records the label u. If p divides the label the
middle denominator also fails divisibility by the scale s. -/
theorem labelled_completion {k p x h s u : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (edge : k*x=p+h) (hs : 0<s) (hu : p+2≤u)
    (divides : h*u-1∣s) :
    ∃ y : ℕ, IsTypeI k (s*p) (s*x) y (s*p*x*u) ∧ (p∣u → ¬s∣y) := by
  let r := h*u-1
  have huge : u≤h*u := by simpa using Nat.mul_le_mul_right u hh
  have gap : r+1=h*u := by dsimp [r]; omega
  have hrx : x<r := by omega
  have hr : 0<r := by omega
  have hu0 : 0<u := by omega
  have hpbound := Nat.mul_le_mul_right u hhp
  have cop : r.Coprime u := by
    have d := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right r u) h) (Nat.gcd_dvd_left r u)
    rw [←gap] at d
    exact Nat.dvd_one.mp (by simpa using d)
  let t := s/r
  have recS : t*r=s := Nat.div_mul_cancel divides
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd hs divides) hr
  let y := t*p*x*u
  have hy : 0<y := by dsimp [y]; positivity
  have hyz : s*p*x*u = y*r := by rw [←recS]; dsimp only [y]; ring
  have hy₁ : s*x<y := calc
    _ = (t*x)*r := by rw [←recS]; ring
    _ < (t*x)*(p*u) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := by dsimp only [y]; ring
  have tooBig : ¬r∣x := fun d => hrx.not_ge (Nat.le_of_dvd hx d)
  refine ⟨y,⟨hy₁,?_,?_,?_,?_⟩,?_⟩
  · rw [hyz]
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<r by omega) hy
  · intro d
    have dr : (t*p)*r ∣ (t*p)*(x*u) := by
      rw [show (t*p)*r = s*p by rw [←recS]; ring,show (t*p)*(x*u)=y by dsimp [y]; ring]
      exact d
    exact tooBig (cop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by positivity)).mp dr))
  · exact (dvd_mul_right (s*p) x).trans (dvd_mul_right _ u)
  · simpa only [recS,y] using split_identity hp hx ht hr hu0 edge gap
  · intro hpu d
    have dr : t*r ∣ t*((p*x)*u) := by simpa only [recS,y,mul_assoc] using d
    have dx : r∣p*x := cop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left ht).mp dr)
    exact tooBig ((cop.coprime_dvd_right hpu).dvd_of_dvd_mul_left dx)

private theorem labelled_family {k p x h s L : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (edge : k*x=p+h) (hs : 0<s) (u : Fin L → ℕ)
    (inj : Function.Injective u) (big : ∀ i, p+2≤u i) (divs : ∀ i, h*u i-1∣s) :
    ∃ f : Fin L → OneDivisible k (s*p) (s*x), Function.Injective f ∧
      ∀ i, p∣u i → ¬ s∣(f i).val.1 := by
  choose y runs fresh using fun i => labelled_completion hp hx hxp hh hhp edge hs (big i) (divs i)
  let f (i : Fin L) : OneDivisible k (s*p) (s*x) := ⟨(y i,s*p*x*u i),runs i⟩
  refine ⟨f,?_,fresh⟩
  intro i j e
  apply inj
  exact Nat.eq_of_mul_eq_mul_left (show 0<s*p*x by positivity) (congrArg (fun a => a.val.2) e)

private theorem factorial_supplies {h H u B s : ℕ} (hh : 0<h) (hH : h≤H+1) (hu : 2≤u)
    (hB : u≤B) (hd : ((H+1)*B).factorial ∣ s) : h*u-1 ∣ s := by
  have hlo : u≤h*u := by simpa using Nat.mul_le_mul_right u hh
  have hup := Nat.mul_le_mul hH hB
  exact (Nat.dvd_factorial (by omega : 0<h*u-1) (by omega : h*u-1≤(H+1)*B)).trans hd

/-- Every positive multiple of the same factorial produces at least L
one-divisible completions at each admissible position. -/
theorem typeI_amplifies {k p h x H L s : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (hhH : h≤H+1) (edge : k*x=p+h) (hs : 0<s)
    (hscale : amplifier H L p ∣ s) : L ≤ typeICount k (s*p) (s*x) := by
  let u (i : Fin L) := p+2+i.val
  have inj : Function.Injective u := by intro i j e; apply Fin.ext; dsimp [u] at e; omega
  obtain ⟨f,hf,_⟩ := labelled_family hp hx hxp hh hhp edge hs u inj
    (fun i => by dsimp [u]; omega) (fun i => factorial_supplies hh hhH (by dsimp [u]; omega)
      (by dsimp [u]; have := i.isLt; omega) hscale)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

private theorem typeI_add_of_labels {k p x h s L : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (edge : k*x=p+h) (hs : 0<s) (u : Fin L → ℕ)
    (inj : Function.Injective u) (big : ∀ i, p+2≤u i) (divs : ∀ i, h*u i-1∣s)
    (by_p : ∀ i, p∣u i) : typeICount k p x + L ≤ typeICount k (s*p) (s*x) := by
  obtain ⟨f,hf,fresh⟩ := labelled_family hp hx hxp hh hhp edge hs u inj big divs
  let g (i : Fin L) : {r : OneDivisible k (s*p) (s*x) // ¬s∣r.val.1} :=
    ⟨f i,fresh i (by_p i)⟩
  have injective : Function.Injective g := fun i j e => hf (congrArg Subtype.val e)
  rw [typeI_scale_add hs]
  exact Nat.add_le_add_left (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective g injective) _

/-- Each sufficiently large divisor r of the scale congruent to -1 modulo hp
gives its own additional completion. The divisors may be composite. -/
theorem typeI_add_of_divisors {k p x h s : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (edge : k*x=p+h) (hs : 0<s) (S : Finset ℕ)
    (marks : ∀ r∈S, r∣s ∧ h*p∣r+1 ∧ h*(p+2)≤r+1) :
    typeICount k p x + S.card ≤ typeICount k (s*p) (s*x) := by
  classical
  let e := S.equivFin
  let r (i : Fin S.card) := (e.symm i).val
  have mark (i : Fin S.card) := marks (r i) (e.symm i).property
  choose v hv using fun i => (mark i).2.1
  let u (i : Fin S.card) := p*v i
  have gap (i : Fin S.card) : h*u i=r i+1 := by dsimp only [u]; rw [hv i]; ring
  have inj : Function.Injective u := by
    intro i j hu
    apply e.symm.injective
    apply Subtype.ext
    change r i = r j
    have eq := (gap i).symm.trans ((congrArg (h*·) hu).trans (gap j))
    omega
  refine typeI_add_of_labels hp hx hxp hh hhp edge hs u inj
    (fun i => Nat.le_of_mul_le_mul_left ((mark i).2.2.trans_eq (gap i).symm) hh) ?_
    (fun i => dvd_mul_right ..)
  intro i
  simpa only [gap,Nat.add_sub_cancel] using (mark i).1

/-- A scale that places every new completion outside the image of ordinary
denominator scaling. The label p(3+i) is automatically divisible by p. -/
def additiveAmplifier (H L p : ℕ) : ℕ := ((H+1)*(p*(L+2))).factorial

/-- At least L additional one-divisible solutions appear beyond all those
inherited from the original fraction. The scale is uniform over the window. -/
theorem typeI_amplifies_add {k p h x H L s : ℕ} (hp : 0<p) (hx : 0<x) (hxp : x≤p)
    (hh : 0<h) (hhp : h≤p) (hhH : h≤H+1) (edge : k*x=p+h) (hs : 0<s)
    (hscale : additiveAmplifier H L p ∣ s) :
    typeICount k p x + L ≤ typeICount k (s*p) (s*x) := by
  let u (i : Fin L) := p*(3+i.val)
  have inj : Function.Injective u := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp e))
  have big (i : Fin L) : p+2≤u i := by
    have ht := Nat.mul_le_mul_left p (show 3≤3+i.val by omega)
    dsimp [u]
    omega
  exact typeI_add_of_labels hp hx hxp hh hhp edge hs u inj big (fun i =>
    factorial_supplies hh hhH (by have := big i; omega)
      (Nat.mul_le_mul_left p (show 3+i.val≤L+2 by have := i.isLt; omega)) hscale) (fun i => dvd_mul_right ..)

#print axioms labelled_completion
#print axioms typeI_amplifies
#print axioms typeI_amplifies_add
#print axioms typeI_add_of_divisors

end ErdosStraus.ScaleAmplification
