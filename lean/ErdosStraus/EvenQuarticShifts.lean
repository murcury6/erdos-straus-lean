import ErdosStraus.CubicShiftWeights
import ErdosStraus.CubicDiscriminantClasses
import Mathlib.NumberTheory.PrimesCongruentOne

namespace ErdosStraus.BinomialShift

open Finset

/-- Two primes occurring exactly once in the respective character
numerators and absent from the other numerator and the shift modulus. -/
structure QuarticShiftConditions (D T : ℤ) (s p r : ℕ) : Prop where
  disc : (p:ℤ)∣D
  disc_once : ¬(p:ℤ)^2∣D
  product : (r:ℤ)∣T
  product_once : ¬(r:ℤ)^2∣T
  first_modulus : ¬p∣s
  second_modulus : ¬r∣s
  first_other : ¬(p:ℤ)∣T
  second_other : ¬(r:ℤ)∣D

private theorem not_dvd_int_of_large {v : ℤ} {p : ℕ} (hv : v≠0) (h : v.natAbs<p) :
    ¬ (p:ℤ)∣v := fun hd => h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hv)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)))

private theorem exists_linear_residue (m a : ℕ) (z : ℤ) (hm : 0<m) (h : a.Coprime m) :
    ∃ u : ℕ, (a:ZMod m)*u=(z:ZMod m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime a m).mpr h
  refine ⟨(((↑(v⁻¹):ZMod m)*(z:ZMod m))).val,?_⟩
  rw [ZMod.natCast_zmod_val,←hv,←mul_assoc]
  simp

private theorem exactly_once_of_cast {p : ℕ} (hp : p.Prime) {v : ℤ}
    (h : (v:ZMod (p^2))=(p:ZMod (p^2))) : (p:ℤ)∣v ∧ ¬(p:ℤ)^2∣v := by
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub v (p:ℤ) (p^2)).mp (by simpa using h)
  push_cast at he
  have hd : (p:ℤ)∣(p:ℤ)^2 := dvd_pow_self _ (by decide)
  constructor
  · have hx := hd.trans he
    convert dvd_sub (dvd_refl (p:ℤ)) hx using 1
    ring
  · intro h2
    have hbad : (p:ℤ)^2 ∣ (p:ℤ) := by convert dvd_add he h2 using 1; ring
    have hnat : p^2∣p := by exact_mod_cast hbad
    have hle := Nat.le_of_dvd hp.pos hnat
    have := hp.two_le; nlinarith

/-- A fixed progression of shifts forces the independent prime valuations
needed for a biquadratic while meeting any prescribed class modulo k. -/
theorem unbounded_even_quartic_shifts (a k d : ℕ) (b e z : ℤ)
    (ha : 0<a) (hk : 0<k) (hd : 0<d) (hb : b≠0) (he : e≠0)
    (hdisc : b^2-4*(a:ℤ)*e≠0) (W : ℝ) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p%4=1 ∧ r%4=1 ∧ p≠r ∧
      ∃ I : Finset ℕ, (∀ s∈I, 0<s ∧ (k:ℤ) ∣ (s:ℤ)+z ∧
        QuarticShiftConditions (b^2-4*(a:ℤ)*(e+s)) ((a:ℤ)*(e+s)) (d*s) p r) ∧
        W < ∑ s∈I, 1/(128*(s:ℝ)) := by
  classical
  let δ := b^2-4*(a:ℤ)*e
  let B := k+d+4*a+(b^2).natAbs+δ.natAbs+((a:ℤ)*e).natAbs+1
  obtain ⟨p,hp,hBp,hp4⟩ := Nat.exists_prime_gt_modEq_one B (by decide : 4≠0)
  obtain ⟨r,hr,hpr,hr4⟩ := Nat.exists_prime_gt_modEq_one p (by decide : 4≠0)
  have hpp := hp.pos
  have hrp := hr.pos
  have hbk : k<p := by dsimp [B] at *; omega
  have hbd : d<p := by dsimp [B] at *; omega
  have hba : 4*a<p := by dsimp [B] at *; omega
  have hbb : (b^2).natAbs<p := by dsimp [B] at *; omega
  have hbδ : δ.natAbs<p := by dsimp [B] at *; omega
  have hbe : ((a:ℤ)*e).natAbs<r := by dsimp [B] at *; omega
  have co {l n : ℕ} (hl : l.Prime) (hn : 0<n) (hnl : n<l) : n.Coprime (l^2) :=
    ((hl.coprime_iff_not_dvd.mpr (fun hh => hnl.not_ge (Nat.le_of_dvd hn hh))).symm).pow_right 2
  obtain ⟨v,hv⟩ := exists_linear_residue (p^2) (4*a) (δ-p) (by positivity)
    (co hp (by positivity) hba)
  obtain ⟨w,hw⟩ := exists_linear_residue (r^2) a ((r:ℤ)-a*e) (by positivity)
    (co hr ha (by omega))
  letI : NeZero k := ⟨hk.ne'⟩
  let a₀ := (-(z:ZMod k)).val
  let u := Nat.chineseRemainder (co hp hk hbk) a₀ v
  let hcop : (k*p^2).Coprime (r^2) := (co hr hk (hbk.trans hpr)).mul_left
    ((co hr hp.pos hpr).pow_left 2)
  let t := Nat.chineseRemainder hcop u.val w
  let K := (k*p^2)*r^2
  have hK : 0<K := by dsimp [K]; have := hp.pos; have := hr.pos; positivity
  obtain ⟨I,hI,hmass⟩ := unbounded_cubic_shift_weights K (-(t.val:ℤ)) 0 W hK
  refine ⟨p,r,hp,hr,hp4,hr4,hpr.ne,I,?_,hmass⟩
  intro s hs
  have hcon : s ≡ t.val [MOD K] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd).mpr
    simpa only [sub_eq_add_neg] using (hI s hs).2
  have h12 := (hcon.of_mul_right (r^2)).trans t.property.1
  have hsk : s ≡ a₀ [MOD k] := (h12.of_mul_right (p^2)).trans u.property.1
  have hsp : s ≡ v [MOD p^2] := (h12.of_mul_left k).trans u.property.2
  have hsr : s ≡ w [MOD r^2] := (hcon.of_mul_left (k*p^2)).trans t.property.2
  have hcast : (s:ZMod k)= -(z:ZMod k) :=
    ((ZMod.natCast_eq_natCast_iff ..).mpr hsk).trans (ZMod.natCast_zmod_val _)
  refine ⟨(hI s hs).1,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; rw [hcast]; ring),?_⟩
  let D := b^2-4*(a:ℤ)*(e+s)
  let T := (a:ℤ)*(e+s)
  have hD : (D:ZMod (p^2))=(p:ZMod (p^2)) := by
    dsimp [D]; push_cast
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr hsp]
    dsimp [δ] at hv; push_cast at hv
    linear_combination -hv
  have hT : (T:ZMod (r^2))=(r:ZMod (r^2)) := by
    dsimp [T]; push_cast
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr hsr]
    push_cast at hw
    linear_combination hw
  obtain ⟨hpD,hpDe⟩ := exactly_once_of_cast hp hD
  obtain ⟨hrT,hrTe⟩ := exactly_once_of_cast hr hT
  have hps : ¬p∣s := by
    intro h
    have hx : (p:ℤ)∣(s:ℤ) := by exact_mod_cast h
    apply not_dvd_int_of_large hdisc hbδ
    convert dvd_add hpD (dvd_mul_of_dvd_right hx (4*(a:ℤ))) using 1
    dsimp [D,δ]
    ring
  have hrs : ¬r∣s := by
    intro h
    have hx : (r:ℤ)∣(s:ℤ) := by exact_mod_cast h
    apply not_dvd_int_of_large (mul_ne_zero (by exact_mod_cast ha.ne') he) hbe
    convert dvd_sub hrT (dvd_mul_of_dvd_right hx (a:ℤ)) using 1
    dsimp [T]
    ring
  have other {l : ℕ} (hbnd : (b^2).natAbs<l) (h1 : (l:ℤ)∣D) (h2 : (l:ℤ)∣T) : False := by
    apply not_dvd_int_of_large (pow_ne_zero 2 hb) hbnd
    convert dvd_add h1 (dvd_mul_of_dvd_right h2 4) using 1
    dsimp [D,T]
    ring
  exact ⟨hpD,hpDe,hrT,hrTe,fun h => (hp.dvd_mul.mp h).elim
    (fun hh => hbd.not_ge (Nat.le_of_dvd hd hh)) hps,
    fun h => (hr.dvd_mul.mp h).elim (fun hh => (hbd.trans hpr).not_ge (Nat.le_of_dvd hd hh)) hrs,
    other hbb hpD,fun h => other (hbb.trans hpr) h hrT⟩

#print axioms unbounded_even_quartic_shifts

end ErdosStraus.BinomialShift
