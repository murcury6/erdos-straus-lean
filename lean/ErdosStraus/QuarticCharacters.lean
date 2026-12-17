import ErdosStraus.CubicDiscriminantClasses

namespace ErdosStraus.BinomialShift

open Finset

/-- Once the two signs occur at one unit in the required shift class,
all its translates by the simultaneous kernel also work. -/
theorem quartic_classes_of_witness (D T : ℤ) (s L w : ℕ)
    (hL : 1<L) (hsL : s∣L) (hDL : 4*D.natAbs∣L) (hTL : 4*T.natAbs∣L)
    (hw : w.Coprime L) (hsw : s∣w+1)
    (hDw : jacobiSym D w=1) (hTw : jacobiSym T w= -1) :
    ∃ C : Finset ℕ, L.totient ≤ 4*C.card*s.totient ∧
      (∀ v∈C, v<L ∧ v.Coprime L) ∧
      ∀ q : ℕ, q.Prime → q%L∈C → s∣q+1 ∧ IsSquare (D:ZMod q) ∧ ¬IsSquare (T:ZMod q) := by
  classical
  have h2 : 2∣L := (dvd_mul_of_dvd_left (by decide : 2∣4) _).trans hDL
  letI : NeZero L := ⟨by omega⟩
  letI : NeZero s := ⟨by intro h; subst s; simp_all⟩
  let A := residueJacobi D L hL hDL
  let B := residueJacobi T L hL hTL
  let hwu := (ZMod.isUnit_iff_coprime w L).mpr hw
  let v : (ZMod L)ˣ := hwu.unit
  have hv : (v:ZMod L) = w := hwu.unit_spec
  have how := (hw.coprime_dvd_right h2).odd_of_right
  have hmodw : (v:ZMod L).val ≡ w [MOD L] := by rw [hv,ZMod.val_natCast]; exact Nat.mod_modEq ..
  have hAv : A v=1 := (jacobi_congr (residue_odd h2 v) how (hmodw.of_dvd hDL)).trans hDw
  have hBv : B v= -1 := (jacobi_congr (residue_odd h2 v) how (hmodw.of_dvd hTL)).trans hTw
  let f := (ZMod.unitsMap hsL).prod (A.toHomUnits.prod B.toHomUnits)
  let g (u : f.ker) := ((v*u.val:(ZMod L)ˣ):ZMod L).val
  have hginj : Function.Injective g := fun x y h => Subtype.ext
    (mul_left_cancel (Units.ext (ZMod.val_injective L h)))
  refine ⟨univ.image g,?_,?_,?_⟩
  · rw [card_image_of_injective _ hginj,card_univ]
    have hcard := f.ker.card_mul_index
    rw [Subgroup.index_ker] at hcard
    have hbound := Nat.card_le_card_of_injective (fun x : f.range => x.val) Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α:=(ZMod s)ˣ × (ℤˣ × ℤˣ)),Fintype.card_prod,
      Fintype.card_prod,ZMod.card_units_eq_totient,Fintype.card_units_int] at hbound
    have mle := Nat.mul_le_mul_left (Nat.card f.ker) hbound
    rw [hcard,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at mle
    rw [Nat.card_eq_fintype_card] at mle
    convert mle using 1
    ring
  · rintro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime _⟩
  · intro q hq hqc
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨u,_,he⟩ := mem_image.mp hqc
    have hu : f u = 1 := u.prop
    have hru : ZMod.castHom hsL (ZMod s) (u.val:ZMod L) = 1 :=
      congrArg Units.val (congrArg Prod.fst hu)
    have hAu : A u.val = 1 :=
      congrArg Units.val (congrArg Prod.fst (congrArg Prod.snd hu))
    have hBu : B u.val = 1 :=
      congrArg Units.val (congrArg Prod.snd (congrArg Prod.snd hu))
    have eqQ : (q:ZMod L) = ((v*u.val:(ZMod L)ˣ):ZMod L) := ZMod.val_injective L
      (by simpa [ZMod.val_natCast,g] using he.symm)
    have hcQ := congrArg (ZMod.castHom hsL (ZMod s)) eqQ
    rw [map_natCast,Units.val_mul,map_mul,hv,map_natCast,hru,mul_one] at hcQ
    have hcQ' : q ≡ w [MOD s] := (ZMod.natCast_eq_natCast_iff ..).mp hcQ
    refine ⟨((hcQ'.add_right 1).dvd_iff (dvd_refl s)).mpr hsw,?_,?_⟩
    all_goals
      have hqco : q.Coprime L := (ZMod.isUnit_iff_coprime ..).mp (eqQ ▸ (v*u.val).isUnit)
      have hodd := (hqco.coprime_dvd_right h2).odd_of_right
      have hmc : q ≡ g u [MOD L] := he.symm.trans (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
    · apply ZMod.isSquare_of_jacobiSym_eq_one
      rw [jacobi_congr hodd (residue_odd h2 (v*u.val)) (hmc.of_dvd hDL)]
      change A (v*u.val)=1
      rw [map_mul,hAv,hAu,mul_one]
    · apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
      rw [jacobi_congr hodd (residue_odd h2 (v*u.val)) (hmc.of_dvd hTL)]
      change B (v*u.val)= -1
      rw [map_mul,hBv,hBu,mul_one]

end ErdosStraus.BinomialShift
