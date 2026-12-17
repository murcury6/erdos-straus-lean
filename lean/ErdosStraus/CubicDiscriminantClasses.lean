import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace ErdosStraus.BinomialShift

open Finset

theorem jacobi_congr {a : ℤ} {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (h : m ≡ n [MOD 4*a.natAbs]) : jacobiSym a m = jacobiSym a n := by
  rw [jacobiSym.mod_right a hm,jacobiSym.mod_right a hn,h]

/-- For a negative numerator, the Jacobi character on reduced classes takes
the value minus one at the class of minus one. -/
theorem jacobi_last (d : ℕ) (hd : 0<d) : jacobiSym (-(d:ℤ)) (4*d-1) = -1 := by
  let b := 4*d-1
  have hmod : b%4=3 := by dsimp [b]; omega
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have hcop : Int.gcd (2:ℤ) b=1 := ho.coprime_two_left
  have hfour : jacobiSym 4 b=1 := jacobiSym.sq_one' hcop
  have hcon : (1:ℤ) ≡ 4*d [ZMOD (b:ℤ)] := Int.modEq_iff_dvd.mpr (by
    have h : (b:ℤ)=4*d-1 := by dsimp [b]; omega
    rw [←h])
  have he := jacobiSym.mod_left' (b:=b) hcon.symm
  rw [jacobiSym.one_left,jacobiSym.mul_left,hfour,one_mul] at he
  change jacobiSym (-(d:ℤ)) b = -1
  rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_three_mod_four hmod,he,mul_one]

theorem residue_odd {L : ℕ} (h2 : 2∣L) (u : (ZMod L)ˣ) : Odd u.val.val :=
  ((ZMod.val_coe_unit_coprime u).coprime_dvd_right h2).odd_of_right

def residueJacobi (a : ℤ) (L : ℕ) (hL : 1<L) (hd : 4*a.natAbs∣L) : (ZMod L)ˣ →* ℤ where
  toFun u := jacobiSym a u.val.val
  map_one' := by simp [ZMod.val_one'' (by omega : L≠1)]
  map_mul' u v := by
    have h2 : 2 ∣ L := (dvd_mul_of_dvd_left (by decide : 2∣4) _).trans hd
    have hu := residue_odd h2 u
    have hv := residue_odd h2 v
    have hmul : (u*v).val.val ≡ u.val.val * v.val.val [MOD L] := by
      rw [Units.val_mul,ZMod.val_mul]; exact Nat.mod_modEq ..
    rw [jacobi_congr (residue_odd h2 (u*v)) (hu.mul hv) (hmul.of_dvd hd)]
    exact jacobiSym.mul_right' _ hu.pos.ne' hv.pos.ne'

/-- For any positive modulus `c` and negative discriminant, at least half
the expected reduced classes simultaneously have residue `-1` modulo `c`
and negative quadratic sign. The two moduli may have common factors. -/
theorem negative_discriminant_classes (Δ : ℤ) (c : ℕ) (hΔ : Δ<0) (hc : 0<c) :
    let L := c*(4*Δ.natAbs)
    ∃ C : Finset ℕ, L.totient ≤ 2*C.card*c.totient ∧
      (∀ v ∈ C, v<L ∧ v.Coprime L) ∧
      ∀ q : ℕ, q.Prime → q%L ∈ C → c∣q+1 ∧ ¬ IsSquare (Δ : ZMod q) := by
  classical
  intro L
  let m := 4*Δ.natAbs
  have hn : 0<Δ.natAbs := Int.natAbs_pos.mpr (by omega)
  have hm : 1<m := by dsimp [m]; omega
  have hL : 1<L := lt_of_lt_of_le hm (Nat.le_mul_of_pos_left m hc)
  letI : NeZero c := ⟨hc.ne'⟩
  letI : NeZero L := ⟨by omega⟩
  letI : Fact (1<L) := ⟨hL⟩
  have hdm : m∣L := dvd_mul_left ..
  have hdc : c∣L := dvd_mul_right ..
  have h2 : 2∣L := (dvd_mul_of_dvd_left (by decide : 2∣4) _).trans hdm
  let χ := residueJacobi Δ L hL hdm
  have hneg : χ (-1) = -1 := by
    have hodd := residue_odd h2 (-1 : (ZMod L)ˣ)
    have hv : ((-1 : (ZMod L)ˣ) : ZMod L).val=L-1 := by
      change (- (1:ZMod L)).val = _
      rw [ZMod.val_neg_of_ne_zero (1:ZMod L),ZMod.val_one]
    change jacobiSym Δ ((-1 : (ZMod L)ˣ) : ZMod L).val = -1
    rw [hv] at hodd ⊢
    have hcon : L-1 ≡ m-1 [MOD m] := by
      have h : L ≡ m [MOD m] := (Nat.modEq_zero_iff_dvd.mpr hdm).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)).symm
      exact Nat.ModEq.add_right_cancel' 1 (by simpa [Nat.sub_add_cancel (by omega : 1≤L),Nat.sub_add_cancel (by omega : 1≤m)] using h)
    have hodd' : Odd (m-1) := Nat.odd_iff.mpr (by dsimp [m]; omega)
    rw [jacobi_congr hodd hodd' hcon]
    exact (show Δ= -(Δ.natAbs:ℤ) by omega) ▸ jacobi_last Δ.natAbs hn
  let f := (ZMod.unitsMap hdc).prod χ.toHomUnits
  let g (u : f.ker) : ℕ := ((-(u.val) : (ZMod L)ˣ) : ZMod L).val
  have hgi : Function.Injective g := fun u v hh => Subtype.ext (neg_injective
    (Units.ext (ZMod.val_injective L hh)))
  refine ⟨univ.image g,?_,?_,?_⟩
  · rw [card_image_of_injective _ hgi,card_univ]
    have hcard := f.ker.card_mul_index
    rw [Subgroup.index_ker] at hcard
    have hbound := Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α:=(ZMod c)ˣ × ℤˣ),Fintype.card_prod,ZMod.card_units_eq_totient,Fintype.card_units_int] at hbound
    have mle := Nat.mul_le_mul_left (Nat.card f.ker) hbound
    rw [hcard,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at mle
    rw [Nat.card_eq_fintype_card] at mle
    simpa [mul_comm,mul_left_comm,mul_assoc] using mle
  · rintro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩
  · intro q _ hq
    obtain ⟨u,_,he⟩ := mem_image.mp hq
    have hu : f u = 1 := u.prop
    have hur : ZMod.unitsMap hdc u.val = 1 := congrArg Prod.fst hu
    have hus : χ u.val = 1 := congrArg Units.val (congrArg Prod.snd hu)
    have eqQ : (q:ZMod L) = ((-u.val : (ZMod L)ˣ):ZMod L) := ZMod.val_injective L (by simpa [ZMod.val_natCast,g] using he.symm)
    have hcQ := congrArg (ZMod.castHom hdc (ZMod c)) eqQ
    have hru : ZMod.castHom hdc (ZMod c) (u.val:ZMod L) = 1 := congrArg Units.val hur
    change ZMod.castHom hdc (ZMod c) (q:ZMod L) = ZMod.castHom hdc (ZMod c) (-(u.val:ZMod L)) at hcQ
    have hcQ' : (q:ZMod c)= -1 := by rwa [map_natCast,map_neg,hru] at hcQ
    refine ⟨(ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [hcQ']; simp),?_⟩
    have hqco : q.Coprime L := (ZMod.isUnit_iff_coprime ..).mp (eqQ ▸ (-u.val).isUnit)
    have hodd := (hqco.coprime_dvd_right h2).odd_of_right
    have hmQ : q ≡ g u [MOD L] := he.symm.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
    rw [jacobi_congr hodd (residue_odd h2 (-u.val)) (hmQ.of_dvd hdm)]
    change χ (-u.val) = -1
    rw [←neg_one_mul, map_mul,hneg,hus,mul_one]

#print axioms negative_discriminant_classes

end ErdosStraus.BinomialShift
