import ErdosStraus.BinomialShiftSieve
import ErdosStraus.PowerSubsequence

namespace ErdosStraus.BinomialShift

open Finset QuadraticDensity

/-- Every nonsquare modulo the shift prime gives its own reduced prime
progression, all supplying a root of the same binomial. Counting all of
them cancels the factor ℓ in the CRT modulus. -/
theorem power_prime_classes (r t ℓ c : ℕ) (hr : 0<r) (ht : 0<t) (hc : 0<c)
    (hp : ℓ.Prime) (h4 : ℓ%4=1) (hcop : ℓ.Coprime (8*r*t*c)) :
    let D := 8*r*t*c
    ∃ C : Finset ℕ, 2*C.card+1=ℓ ∧
      (∀ v ∈ C, v<ℓ*D ∧ v.Coprime (ℓ*D)) ∧
      ∀ q : ℕ, q.Prime → q%(ℓ*D) ∈ C →
        c ∣ q+1 ∧ ∃ z : ZMod q, z^r = -(t*ℓ:ℕ) := by
  classical
  intro D
  have hD : 0<D := by dsimp [D]; positivity
  letI : Fact ℓ.Prime := ⟨hp⟩
  let U := univ.filter (fun u : ZMod ℓ => ¬IsSquare u)
  let crt (u : ZMod ℓ) := Nat.chineseRemainder hcop u.val (D-1)
  let g (u : ZMod ℓ) := (crt u).val
  have hinj : Function.Injective g := by
    intro u v h
    have he : u.val ≡ v.val [MOD ℓ] := (crt u).property.1.symm.trans
      ((show g u ≡ g v [MOD ℓ] from h ▸ Nat.ModEq.refl _).trans (crt v).property.1)
    exact ZMod.val_injective ℓ (by simpa [Nat.ModEq,Nat.mod_eq_of_lt u.val_lt,Nat.mod_eq_of_lt v.val_lt] using he)
  have hlt (u : ZMod ℓ) : g u < ℓ*D := Nat.chineseRemainder_lt_mul hcop _ _ hp.ne_zero hD.ne'
  refine ⟨U.image g,?_,?_,?_⟩
  · rw [card_image_of_injective _ hinj]
    exact nonsquare_class_count _ (by omega)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have hns := (mem_filter.mp hu).2
    have hpos : 0<u.val := by
      by_contra! hz
      have hz' : u=0 := ZMod.val_injective ℓ (by simpa using hz)
      exact hns (hz' ▸ IsSquare.zero)
    have huco := (hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt u.val_lt) (Nat.le_of_dvd hpos h))).symm
    exact ⟨hlt u,Nat.coprime_mul_iff_right.mpr
      ⟨coprime_congr_left (crt u).property.1 huco,coprime_congr_left (crt u).property.2
        ((Nat.coprime_self_sub_left hD).mpr (by simp))⟩⟩
  · intro q hq hv
    obtain ⟨u,hu,hv⟩ := mem_image.mp hv
    letI : Fact q.Prime := ⟨hq⟩
    have hmod : q ≡ g u [MOD ℓ*D] := hv.symm.trans (Nat.mod_eq_of_lt (hlt u)).symm
    have hqu : (q:ZMod ℓ)=u :=
      ((ZMod.natCast_eq_natCast_iff ..).mpr ((hmod.of_mul_right D).trans (crt u).property.1)).trans
        (ZMod.natCast_zmod_val u)
    have hs := ((hmod.of_mul_left ℓ).trans (crt u).property.2).add_right 1
    rw [Nat.sub_add_cancel hD] at hs
    have hd := Nat.modEq_zero_iff_dvd.mp (hs.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)))
    have hbase : 8*r*t ∣ D := dvd_mul_right ..
    have h8 := ((dvd_mul_right 8 r |>.trans (dvd_mul_right _ t) |>.trans hbase)).trans hd
    exact ⟨(dvd_mul_left ..).trans hd,power_root h4 (by omega) (hqu ▸ (mem_filter.mp hu).2)
      (((dvd_mul_left ..).trans hbase).trans hd) ((((dvd_mul_left r 8).trans (dvd_mul_right _ t)).trans hbase).trans hd)⟩

end ErdosStraus.BinomialShift
