import ErdosStraus.QuarticCharacters
import Mathlib.Data.Nat.ChineseRemainder

namespace ErdosStraus.BinomialShift

open Finset

private theorem sign_representative {p : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    {z : ℤ} (hz : z=1 ∨ z= -1) :
    ∃ v : ℕ, v.Coprime p ∧ jacobiSym (v:ℤ) p=z := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  rcases hz with rfl | rfl
  · exact ⟨1,Nat.coprime_one_left p,by simp [jacobiSym.one_left]⟩
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one' (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  refine ⟨(x:ZMod p).val,ZMod.val_coe_unit_coprime _,?_⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  change quadraticChar (ZMod p) _= -1
  simpa using hx

private theorem coprime_of_int_nondvd {p : ℕ} {x : ℤ} (hp : p.Prime) (h : ¬(p:ℤ)∣x) :
    p.Coprime x.natAbs := hp.coprime_iff_not_dvd.mpr fun hd => h
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))

private theorem jacobi_congr_numerators {a b p : ℕ} (h : a ≡ b [MOD p]) :
    jacobiSym (a:ℤ) p = jacobiSym (b:ℤ) p := jacobiSym.mod_left' (by
      exact_mod_cast (show a%p=b%p from h))

/-- Distinct simple prime factors in the two character numerators allow
their signs to be chosen independently while keeping the desired shift
class. The coefficient bound uses the totient of the actual modulus. -/
theorem quartic_prime_classes (D T : ℤ) (s p r : ℕ) (hs : 0<s)
    (hp : p.Prime) (hr : r.Prime) (hp4 : p%4=1) (hr4 : r%4=1) (hpr : p≠r)
    (hD : D≠0) (hT : T≠0) (hpD : (p:ℤ)∣D) (hprD : ¬(p:ℤ)^2∣D)
    (hrT : (r:ℤ)∣T) (hrrT : ¬(r:ℤ)^2∣T) (hps : ¬p∣s) (hrs : ¬r∣s)
    (hpT : ¬(p:ℤ)∣T) (hrD : ¬(r:ℤ)∣D) :
    ∃ L : ℕ, ∃ C : Finset ℕ, 0<L ∧ L.totient ≤ 4*C.card*s.totient ∧
      (∀ v∈C, v<L ∧ v.Coprime L) ∧
      ∀ q : ℕ, q.Prime → q%L∈C → s∣q+1 ∧ IsSquare (D:ZMod q) ∧ ¬IsSquare (T:ZMod q) := by
  classical
  obtain ⟨e,rfl⟩ := hpD
  obtain ⟨f,rfl⟩ := hrT
  have hep : ¬(p:ℤ)∣e := fun h => hprD (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  have hfr : ¬(r:ℤ)∣f := fun h => hrrT (by rw [pow_two]; exact mul_dvd_mul_left _ h)
  have hfp : ¬(p:ℤ)∣f := fun h => hpT (dvd_mul_of_dvd_right h _)
  have her : ¬(r:ℤ)∣e := fun h => hrD (dvd_mul_of_dvd_right h _)
  have he : 0<e.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul hD)
  have hf : 0<f.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul hT)
  let M := 4*s*e.natAbs*f.natAbs
  let L := M*(p*r)
  have Mpos : 0<M := by dsimp [M]; positivity
  have hd4 : 4∣M := by exact ⟨s*e.natAbs*f.natAbs,by dsimp [M]; ring⟩
  have hsM : s∣M := ⟨4*e.natAbs*f.natAbs,by dsimp [M]; ring⟩
  have heM : 4*e.natAbs∣M := ⟨s*f.natAbs,by dsimp [M]; ring⟩
  have hfM : 4*f.natAbs∣M := ⟨s*e.natAbs,by dsimp [M]; ring⟩
  have hDdiv : 4*((p:ℤ)*e).natAbs∣L := ⟨s*f.natAbs*r,by simp [M,L,Int.natAbs_mul]; ring⟩
  have hTdiv : 4*((r:ℤ)*f).natAbs∣L := ⟨s*e.natAbs*p,by simp [M,L,Int.natAbs_mul]; ring⟩
  have h4p : p.Coprime 4 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hp2 := hp.two_le; have := Nat.le_of_dvd (by decide : 0<4) h; omega
  have h4r : r.Coprime 4 := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have hr2 := hr.two_le; have := Nat.le_of_dvd (by decide : 0<4) h; omega
  have hpM : p.Coprime M := ((h4p.mul_right (hp.coprime_iff_not_dvd.mpr hps)).mul_right
    (coprime_of_int_nondvd hp hep)).mul_right (coprime_of_int_nondvd hp hfp)
  have hrM : r.Coprime M := ((h4r.mul_right (hr.coprime_iff_not_dvd.mpr hrs)).mul_right
    (coprime_of_int_nondvd hr her)).mul_right (coprime_of_int_nondvd hr hfr)
  let m := M-1
  have hmC : m.Coprime M := (Nat.coprime_self_sub_left Mpos).mpr (by simp)
  have hmOdd : Odd m := (hmC.coprime_dvd_right ((by decide : 2∣4).trans hd4)).odd_of_right
  have heC : e.gcd m=1 := (hmC.coprime_dvd_right ((dvd_mul_left _ 4).trans heM)).symm
  have hfC : f.gcd m=1 := (hmC.coprime_dvd_right ((dvd_mul_left _ 4).trans hfM)).symm
  obtain ⟨v,hvc,hv⟩ := sign_representative hp hp4 (jacobiSym.eq_one_or_neg_one heC)
  have hsg : -(jacobiSym f m)=1 ∨ -(jacobiSym f m)= -1 := by
    rcases jacobiSym.eq_one_or_neg_one hfC with hh|hh <;> rw [hh] <;> decide
  obtain ⟨z,hzc,hz⟩ := sign_representative hr hr4 hsg
  let a := Nat.chineseRemainder ((Nat.coprime_primes hp hr).mpr hpr) v z
  let w := Nat.chineseRemainder (hpM.symm.mul_right hrM.symm) m a.val
  have hwM : w.val ≡ m [MOD M] := w.property.1
  have hwp : w.val ≡ v [MOD p] := (w.property.2.of_mul_right r).trans a.property.1
  have hwr : w.val ≡ z [MOD r] := (w.property.2.of_mul_left p).trans a.property.2
  have hwC : w.val.Coprime L := by
    apply Nat.Coprime.mul_right
    · change w.val.gcd M=1; rw [hwM.gcd_eq]; exact hmC
    · apply Nat.Coprime.mul_right
      · change w.val.gcd p=1; rw [hwp.gcd_eq]; exact hvc
      · change w.val.gcd r=1; rw [hwr.gcd_eq]; exact hzc
  have hwOdd : Odd w.val := (hwC.coprime_dvd_right (((by decide : 2∣4).trans hd4).trans
    (dvd_mul_right M (p*r)))).odd_of_right
  have hDw : jacobiSym ((p:ℤ)*e) w.val=1 := by
    rw [jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four hp4 hwOdd,
      jacobi_congr_numerators hwp,hv,jacobi_congr hwOdd hmOdd (hwM.of_dvd heM),←pow_two]
    exact jacobiSym.sq_one heC
  have hTw : jacobiSym ((r:ℤ)*f) w.val= -1 := by
    rw [jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four hr4 hwOdd,
      jacobi_congr_numerators hwr,hz,jacobi_congr hwOdd hmOdd (hwM.of_dvd hfM),neg_mul,←pow_two,
      jacobiSym.sq_one hfC]
  have hws : s∣w.val+1 := by
    have h := ((hwM.of_dvd hsM).add_right 1).dvd_iff (dvd_refl s)
    exact h.mpr (by simpa only [m,Nat.sub_add_cancel Mpos] using hsM)
  have hL : 1<L := by
    have h4M := Nat.le_of_dvd Mpos hd4
    have := Nat.le_mul_of_pos_right M (Nat.mul_pos hp.pos hr.pos); dsimp [L]; omega
  obtain ⟨C,hC⟩ := quartic_classes_of_witness ((p:ℤ)*e) ((r:ℤ)*f) s L w.val hL
    (hsM.trans (dvd_mul_right ..)) hDdiv hTdiv hwC hws hDw hTw
  exact ⟨L,C,by omega,hC⟩

#print axioms quartic_prime_classes

end ErdosStraus.BinomialShift
