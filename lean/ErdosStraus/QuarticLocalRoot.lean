import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace ErdosStraus.BinomialShift

/-- If the quadratic in the squared variable splits and its roots have
nonsquare product, exactly one of those roots is a square. -/
theorem even_quartic_root {F : Type*} [Field F] [Fintype F] [NeZero (2:F)]
    (a b c : F) (ha : a≠0) (hD : IsSquare (b^2-4*a*c)) (hT : ¬IsSquare (a*c)) :
    ∃ x : F, a*x^4+b*x^2+c=0 := by
  classical
  obtain ⟨s,hs⟩ := hD
  let u := (-b+s)/(2*a)
  let v := (-b-s)/(2*a)
  have hd : discrim a b c=s*s := by simpa [discrim,pow_two] using hs
  have hu := (quadratic_eq_zero_iff ha hd u).mpr (Or.inl rfl)
  have hv := (quadratic_eq_zero_iff ha hd v).mpr (Or.inr rfl)
  have hprod : (a^2)*(u*v)=a*c := by
    dsimp [u,v]
    field_simp
    linear_combination hs
  have he : IsSquare u ∨ IsSquare v := by
    by_contra! h
    have hchar := congrArg (quadraticChar F) hprod
    rw [map_mul,map_mul,quadraticChar_sq_one' ha,quadraticChar_neg_one_iff_not_isSquare.mpr h.1,
      quadraticChar_neg_one_iff_not_isSquare.mpr h.2,quadraticChar_neg_one_iff_not_isSquare.mpr hT] at hchar
    norm_num at hchar
  rcases he with ⟨x,hx⟩ | ⟨x,hx⟩
  · refine ⟨x,?_⟩
    rw [hx] at hu
    convert hu using 1
    ring
  · refine ⟨x,?_⟩
    rw [hx] at hv
    convert hv using 1
    ring

#print axioms even_quartic_root

/-- If r divides q+1, every square in the prime field lifts to an
r-th power. The two quadratic characters therefore give a root for
any power substitution in the quadratic, with no restriction on r. -/
theorem quadratic_power_root {q r : ℕ} [Fact q.Prime] [NeZero (2:ZMod q)]
    (a b c : ZMod q) (ha : a≠0) (hD : IsSquare (b^2-4*a*c)) (hT : ¬IsSquare (a*c))
    (hr : r∣q+1) : ∃ x : ZMod q, a*(x^r)^2+b*x^r+c=0 := by
  obtain ⟨u,hu⟩ := even_quartic_root a b c ha hD hT
  obtain ⟨t,ht⟩ := hr
  refine ⟨u^t,?_⟩
  have hz : (u^t)^r=u^2 := by
    rw [←pow_mul,mul_comm t r,←ht,pow_succ]
    simp [pow_two]
  rw [hz,←pow_mul]
  exact hu

#print axioms quadratic_power_root

end ErdosStraus.BinomialShift
