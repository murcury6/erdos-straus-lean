import ErdosStraus.BinomialMarkWeight
import ErdosStraus.RatioClusters

namespace ErdosStraus.BinomialShift

open Finset Filter
open ErdosStraus.SieveCutoff

/-- Logarithmic multiplicity on a progression where one fixed correction t
makes all shifted first denominators integral. -/
theorem binomial_logRatioRich_of_integral_shift (k a r t A M : ℕ) (b : ℤ) (hk : 0<k)
    (ha : 0<a) (hr : 0<r) (ht : 0<t) (hM : 0<M) (hb : b≠0)
    (hi : ∀ j, k ∣ a*((A+M*j)^r+t)) (H : ℝ) (hH : 0<H) :
    LogRatioRich k (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H := by
  obtain ⟨J,P,hf,hw⟩ := many_binomial_marks k a r t A M b hk ha hr ht hM hb hi (2*(H+1))
  apply logRatioRich_of_tail (J:=J)
  have hmass : ∀ᶠ Z : ℕ in atTop, 2*(H+1)*logLog Z ≤ P.system.mass Z := by
    filter_upwards [P.eventually_mass_lower,logLog_tendsto.eventually_ge_atTop 0] with Z hz hZ
    exact (mul_le_mul_of_nonneg_right hw.le hZ).trans hz
  exact logRatioRich_of_lower_mass hk hf P.system hH zero_lt_one hmass

/-- For any positive numerator, coefficient, exponent and progression step,
and any nonzero signed constant, every prescribed logarithmic saving holds.
The estimate counts indices of the given progression. -/
theorem signed_binomial_logRatioRich (k a r A M : ℕ) (b : ℤ) (hk : 0<k)
    (ha : 0<a) (hr : 0<r) (hM : 0<M) (hb : b≠0) (H : ℝ) (hH : 0<H) :
    LogRatioRich k (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H := by
  apply logRatioRich_of_residue_classes k hk
  intro i
  let u := A+M*i.val
  let v := M*k
  let t := k-(u^r%k)
  have hrem := Nat.mod_lt (u^r) hk
  have ht : 0<t := by dsimp [t]; omega
  have hstep : 0<v := Nat.mul_pos hM hk
  have hint (j : ℕ) : k ∣ a*((u+v*j)^r+t) := by
    have hzero : v*j ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left k M) j)
    have he : u+v*j ≡ u [MOD k] := by simpa using hzero.add_left u
    have h := ((he.pow r).trans (Nat.mod_modEq ..).symm).add_right t
    rw [show u^r%k+t=k by dsimp [t]; omega] at h
    exact dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)))) _
  have eqInput (j : ℕ) : A+M*(i.val+k*j)=u+v*j := by dsimp [u,v]; ring
  simp only [eqInput]
  exact binomial_logRatioRich_of_integral_shift k a r t u v b hk ha hr ht hstep hb hint H hH

theorem binomial_logRich_of_integral_shift (k a r t A M : ℕ) (b : ℤ) (hk : 0<k)
    (ha : 0<a) (hr : 0<r) (ht : 0<t) (hM : 0<M) (hb : b≠0)
    (hi : ∀ j, k ∣ a*((A+M*j)^r+t)) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H :=
  (binomial_logRatioRich_of_integral_shift k a r t A M b hk ha hr ht hM hb hi H hH).strict

theorem signed_binomial_logRich (k a r A M : ℕ) (b : ℤ) (hk : 0<k)
    (ha : 0<a) (hr : 0<r) (hM : 0<M) (hb : b≠0) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H :=
  (signed_binomial_logRatioRich k a r A M b hk ha hr hM hb H hH).strict

/-- Concrete instance in the residual quadratic family of the handoff. -/
theorem five_quadratic_logRatioRich (A M : ℕ) (hM : 0<M) (H : ℝ) (hH : 0<H) :
    LogRatioRich 5 (fun j => 1+5*(A+M*j)^2) H := by
  simpa [add_comm] using signed_binomial_logRatioRich 5 5 2 A M 1 (by decide) (by decide)
    (by decide) hM (by decide) H hH

theorem five_quadratic_logRich (A M : ℕ) (hM : 0<M) (H : ℝ) (hH : 0<H) :
    LogRich 5 (fun j => 1+5*(A+M*j)^2) H :=
  (five_quadratic_logRatioRich A M hM H hH).strict

#print axioms signed_binomial_logRich
#print axioms five_quadratic_logRich
#print axioms signed_binomial_logRatioRich
#print axioms five_quadratic_logRatioRich

end ErdosStraus.BinomialShift
