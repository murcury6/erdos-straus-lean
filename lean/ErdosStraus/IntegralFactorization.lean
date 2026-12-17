import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace ErdosStraus.BinomialShift

open Polynomial

/-- Reducibility of a nonconstant polynomial over the rationals gives an
actual product of two nonconstant integer polynomials, including when the
original polynomial has nonunit content. -/
theorem exists_integral_factorization_of_rat_reducible (P : Polynomial ℤ) (hpos : 0<P.natDegree)
    (hred : ¬ Irreducible (P.map (Int.castRingHom ℚ))) :
    ∃ Q R : Polynomial ℤ, 0<Q.natDegree ∧ 0<R.natDegree ∧ P=Q*R := by
  have hp : P≠0 := by rintro rfl; simp at hpos
  have hc : P.content≠0 := fun h => hp (content_eq_zero_iff.mp h)
  have hcast : (Int.castRingHom ℚ) P.content≠0 := by
    change (P.content:ℚ)≠0
    exact_mod_cast hc
  have hu : IsUnit (C ((Int.castRingHom ℚ) P.content)) := isUnit_C.mpr hcast.isUnit
  have hprim : ¬ Irreducible P.primPart := by
    intro h
    apply hred
    have he := congrArg (Polynomial.map (Int.castRingHom ℚ)) P.eq_C_content_mul_primPart
    rw [Polynomial.map_mul,Polynomial.map_C] at he
    rw [he,irreducible_isUnit_mul hu]
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast P.isPrimitive_primPart).mp h
  have hunit : ¬ IsUnit P.primPart := fun h => by
    have hd := natDegree_eq_zero_of_isUnit h
    rw [P.natDegree_primPart] at hd; omega
  rw [irreducible_iff,not_and] at hprim
  specialize hprim hunit
  push_neg at hprim
  obtain ⟨Q,R,hprod,hnQ,hnR⟩ := hprim
  have hleft (U : Polynomial ℤ) (hdiv : U∣P.primPart) (hun : ¬ IsUnit U) : 0<U.natDegree := by
    by_contra! hd
    have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    obtain hs := isPrimitive_of_dvd P.isPrimitive_primPart hdiv
    apply hun
    rw [h]
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hs) _ (h ▸ dvd_rfl))
  have hq := hleft Q ⟨R,hprod⟩ hnQ
  have hr := hleft R (hprod ▸ dvd_mul_left ..) hnR
  refine ⟨C P.content*Q,R,?_,hr,?_⟩
  · rwa [natDegree_C_mul hc]
  · calc P = C P.content*P.primPart := P.eq_C_content_mul_primPart
         _ = _ := by rw [hprod,mul_assoc]

#print axioms exists_integral_factorization_of_rat_reducible

end ErdosStraus.BinomialShift
