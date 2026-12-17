import ErdosStraus.BinomialShiftSieve
import ErdosStraus.PowerSubsequence

namespace ErdosStraus.BinomialShift

open QuadraticDensity

/-- A chosen shift -tℓ has r-th roots at enough primes congruent to -1 mod c
to supply arbitrarily many divisors on almost every index of each progression. -/
theorem density_one_power_root_hits (r t ℓ c A M L B : ℕ)
    (hr : 0<r) (ht : 0<t) (hℓ : ℓ.Prime) (hℓ4 : ℓ%4=1) (hc : 0<c)
    (hcp : ℓ.Coprime (8*r*t*c)) (hM : 0<M) :
    DensityOne (fun j => ∃ S : Finset ℕ, S.card=L ∧ ∀ q ∈ S,
      q.Prime ∧ B<q ∧ c ∣ q+1 ∧ q ∣ (A+M*j)^r+t*ℓ) := by
  let D := 8*r*t*c
  have hD : 0<D := by dsimp [D]; positivity
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F:=ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hu0 : u.val ≠ 0 := by
    intro h
    have hz : u=0 := by rw [← ZMod.natCast_zmod_val u,h]; simp
    exact hu (hz ▸ IsSquare.zero)
  have huc : u.val.Coprime ℓ := (hℓ.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt u.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) h))).symm
  let v := Nat.chineseRemainder hcp u.val (D-1)
  have hlt : v.val < ℓ*D := Nat.chineseRemainder_lt_mul hcp _ _ hℓ.ne_zero hD.ne'
  have hcop : v.val.Coprime (ℓ*D) := Nat.coprime_mul_iff_right.mpr
    ⟨coprime_congr_left v.property.1 huc,coprime_congr_left v.property.2
      ((Nat.coprime_self_sub_left hD).mpr (by simp))⟩
  apply density_one_many_local_witnesses _ (ℓ*D) v.val (max B M) L
    (Nat.mul_pos hℓ.pos hD) hlt hcop
  intro q hq hv hqbig
  letI : Fact q.Prime := ⟨hq⟩
  have hv' : q ≡ v.val [MOD ℓ*D] := hv.trans (Nat.mod_eq_of_lt hlt).symm
  have hu' : (q:ZMod ℓ)=u :=
    ((ZMod.natCast_eq_natCast_iff ..).mpr ((hv'.of_mul_right D).trans v.property.1)).trans
      (ZMod.natCast_zmod_val u)
  have hDq := ((hv'.of_mul_left ℓ).trans v.property.2).add_right 1
  rw [Nat.sub_add_cancel hD] at hDq
  have hdq : D ∣ q+1 := Nat.modEq_zero_iff_dvd.mp <|
    hDq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl D))
  have hdbase : 8*r*t ∣ D := dvd_mul_right ..
  have h8 : 8 ∣ q+1 := (dvd_mul_right 8 r |>.trans (dvd_mul_right _ t) |>.trans hdbase).trans hdq
  have hrd : r ∣ q+1 := (((dvd_mul_left r 8).trans (dvd_mul_right _ t)).trans hdbase).trans hdq
  have htd : t ∣ q+1 := ((dvd_mul_left ..).trans hdbase).trans hdq
  have hcd : c ∣ q+1 := (dvd_mul_left ..).trans hdq
  obtain ⟨z,hz⟩ := power_root hℓ4 (by omega : q%8=7) (hu' ▸ hu) htd hrd
  obtain ⟨w,hw⟩ := index_attains hq A M hM ((le_max_right ..).trans_lt hqbig) z
  refine ⟨w,fun j hj => ⟨hq,(le_max_left ..).trans_lt hqbig,hcd,?_⟩⟩
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_pow,hw j hj,hz]; simp

end ErdosStraus.BinomialShift
