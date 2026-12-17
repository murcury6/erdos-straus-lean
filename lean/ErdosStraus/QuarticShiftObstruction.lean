import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace ErdosStraus.BinomialShift

open Finset Polynomial

/-- A nonzero difference of linear coefficients of two monic quadratic
factors determines the shift uniquely. -/
private def recoveredShift (b c e T g : ℤ) : ℤ :=
  let u := (b+g)/2
  let w := b-u
  let h := (T/g-b*g)/4
  let v := (c-u*w-h)/2
  v*(c-u*w-v)-e

/-- For an asymmetric monic quartic only finitely many constant shifts
have a factorization into two monic integer quadratics. The possible
differences of their traces divide the fixed nonzero tilt. -/
theorem finite_quadratic_factor_shifts (b c d e : ℤ) (ht : b^3-4*b*c+8*d≠0) :
    ∃ S : Finset ℤ, ∀ s u v w z : ℤ, u+w=b → u*w+v+z=c → u*z+w*v=d → v*z=e+s →
      s∈S := by
  let T := b^3-4*b*c+8*d
  refine ⟨(Icc (-(T.natAbs:ℤ)) (T.natAbs:ℤ)).image (recoveredShift b c e T),?_⟩
  intro s u v w z hb hc hd he
  have fac : T=(u-w)*(b*(u-w)+4*(z-v)) := by
    dsimp [T]; rw [←hb,←hc,←hd]; ring
  have hg : u-w≠0 := by intro h; rw [h,zero_mul] at fac; exact ht fac
  have hbd : (u-w).natAbs≤T.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht)
    (by rw [fac,Int.natAbs_mul]; exact dvd_mul_right ..)
  apply mem_image.mpr
  refine ⟨u-w,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · have := Int.natAbs_eq (u-w); omega
  · have := Int.natAbs_eq (u-w); omega
  · have hdiv : T/(u-w)=b*(u-w)+4*(z-v) := by
      rw [fac,Int.mul_ediv_cancel_left _ hg]
    dsimp only [recoveredShift]
    rw [hdiv,show (b+(u-w))/2=u by omega,show b-u=w by omega,
      show (b*(u-w)+4*(z-v)-b*(u-w))/4=z-v by omega,
      show (c-u*w-(z-v))/2=v by omega,show c-u*w-v=z by omega]
    omega

/-- The monic integral polynomial associated to the four lower coefficients. -/
noncomputable def monicQuartic (b c d e : ℤ) : Polynomial ℤ :=
  X^4+C b*X^3+C c*X^2+C d*X+C e

private theorem monicQuartic_monic (b c d e : ℤ) : (monicQuartic b c d e).Monic := by
  dsimp [monicQuartic]; monicity!

private theorem factors_from_rational_quadratics {b c d e s : ℤ}
    (A B : Polynomial ℚ) (hA : A.Monic) (hB : B.Monic)
    (hdA : A.natDegree=2) (hdB : B.natDegree=2)
    (hprod : (monicQuartic b c d (e+s)).map (algebraMap ℤ ℚ)=A*B) :
    ∃ u v w z : ℤ, u+w=b ∧ u*w+v+z=c ∧ u*z+w*v=d ∧ v*z=e+s := by
  let P := monicQuartic b c d (e+s)
  have hP : P.Monic := monicQuartic_monic ..
  have lift (F : Polynomial ℚ) (hF : F.Monic) (hf : F∣P.map (algebraMap ℤ ℚ))
      (hd : F.natDegree=2) : ∃ u v : ℤ, (X^2+C u*X+C v:Polynomial ℤ).map (algebraMap ℤ ℚ)=F := by
    obtain ⟨G,hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hP hf
    rw [hF.leadingCoeff,C_1,mul_one] at hG
    have inj := IsFractionRing.injective ℤ ℚ
    have hdeg : G.natDegree=2 := by
      rw [←hG,Polynomial.natDegree_map_eq_of_injective inj] at hd; exact hd
    have hg2 : G.coeff 2=1 := inj (by
      rw [←coeff_map,hG,←hd]; exact hF.leadingCoeff)
    refine ⟨G.coeff 1,G.coeff 0,?_⟩
    rw [←hG]
    congr 1
    conv_rhs => rw [G.as_sum_range_C_mul_X_pow' (n:=3) (by omega)]
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,hg2,C_1,one_mul]
    ring
  obtain ⟨u,v,hu⟩ := lift A hA (hprod ▸ dvd_mul_right ..) hdA
  obtain ⟨w,z,hw⟩ := lift B hB (hprod ▸ dvd_mul_left ..) hdB
  have heq : P=(X^2+C u*X+C v)*(X^2+C w*X+C z) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
    rw [Polynomial.map_mul,hu,hw]; exact hprod
  have expn : (X^2+C u*X+C v)*(X^2+C w*X+C z) =
      monicQuartic (u+w) (u*w+v+z) (u*z+w*v) (v*z) := by
    simp only [monicQuartic,map_add,map_mul]; ring
  rw [expn] at heq
  have coeff (n : ℕ) := congrArg (fun Q : Polynomial ℤ => Q.coeff n) heq.symm
  refine ⟨u,v,w,z,?_,?_,?_,?_⟩
  · have h := coeff 3
    simp only [P,monicQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] at h
    norm_num at h; exact h
  · have h := coeff 2
    simp only [P,monicQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] at h
    norm_num at h; exact h
  · have h := coeff 1
    simp only [P,monicQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] at h
    norm_num at h; exact h
  · have h := coeff 0
    simp only [P,monicQuartic,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_C] at h
    norm_num at h; exact h

/-- The same finite obstruction applies to arbitrary rational
factorizations into monic quadratics, by Gauss's lemma. -/
theorem finite_rational_quadratic_factor_shifts (b c d e : ℤ) (ht : b^3-4*b*c+8*d≠0) :
    ∃ S : Finset ℤ, ∀ s : ℤ, ∀ A B : Polynomial ℚ, A.Monic → B.Monic →
      A.natDegree=2 → B.natDegree=2 → (monicQuartic b c d (e+s)).map (algebraMap ℤ ℚ)=A*B →
      s∈S := by
  obtain ⟨S,hS⟩ := finite_quadratic_factor_shifts b c d e ht
  refine ⟨S,?_⟩
  intro s A B hA hB hdA hdB hprod
  obtain ⟨u,v,w,z,h₁,h₂,h₃,h₄⟩ := factors_from_rational_quadratics A B hA hB hdA hdB hprod
  exact hS s u v w z h₁ h₂ h₃ h₄

#print axioms finite_rational_quadratic_factor_shifts

private theorem eventually_shift_positive (b c d e : ℤ) :
    ∃ N : ℕ, ∀ s : ℕ, N<s → ∀ x : ℤ, 0<(monicQuartic b c d (e+s)).eval x := by
  let l := c-b^2-1
  let a := 3*b^2+4
  let v := 4*d-2*b*l
  let C := 16*a*e-4*a*l^2-v^2
  have ha : 0<a := by dsimp [a]; nlinarith [sq_nonneg b]
  refine ⟨C.natAbs,?_⟩
  intro s hs x
  have hlast : 0<C+16*a*s := by
    have h := Int.natAbs_eq C
    have hscale := mul_nonneg (show (0:ℤ)≤16*a-1 by omega) (Int.natCast_nonneg s)
    have hh : (C.natAbs:ℤ)<s := by exact_mod_cast hs
    nlinarith only [hh,hscale,show -(C.natAbs:ℤ)≤C by omega]
  have hsum : 0<4*a*(2*x^2+b*x+l)^2+(2*a*x+v)^2+(C+16*a*s) :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (sq_nonneg _)) hlast
  have heq : 16*a*(monicQuartic b c d (e+s)).eval x =
      4*a*(2*x^2+b*x+l)^2+(2*a*x+v)^2+(C+16*a*s) := by
    simp [monicQuartic,a,l,v,C]; ring
  exact pos_of_mul_pos_right (heq ▸ hsum) (by omega)

private theorem linear_monic_root {A : Polynomial ℤ} (hA : A.Monic)
    (hd : A.natDegree=1) : ∃ x : ℤ, A.eval x=0 := by
  have h : A.coeff 1=1 := by simpa [Polynomial.leadingCoeff,hd] using hA.leadingCoeff
  refine ⟨-A.coeff 0,?_⟩
  rw [Polynomial.eval_eq_sum_range' (n:=2) (p:=A) (by omega)]
  simp [sum_range_succ,h]

/-- For a monic quartic with nonzero tilt, every sufficiently large
positive integer shift is irreducible over the rationals. Linear factors
are ruled out by positivity on all integers, and quadratic pairs by
the finite trace-difference obstruction. -/
theorem eventually_irreducible_quartic_shifts (b c d e : ℤ) (ht : b^3-4*b*c+8*d≠0) :
    ∃ N : ℕ, ∀ s : ℕ, N<s → Irreducible ((monicQuartic b c d (e+s)).map (algebraMap ℤ ℚ)) := by
  classical
  obtain ⟨S,hS⟩ := finite_rational_quadratic_factor_shifts b c d e ht
  obtain ⟨N,hN⟩ := eventually_shift_positive b c d e
  refine ⟨max N (S.sup Int.natAbs),?_⟩
  intro s hs
  let P := monicQuartic b c d (e+s)
  have hP : P.Monic := monicQuartic_monic ..
  have hd : P.natDegree=4 := by dsimp [P,monicQuartic]; compute_degree!
  have hP1 : P≠1 := by intro h; rw [h] at hd; simp at hd
  apply hP.irreducible_iff_irreducible_map_fraction_map.mp
  apply (Polynomial.irreducible_of_monic hP hP1).mpr
  intro A B hA hB heq
  by_contra! h
  have hdeg : A.natDegree+B.natDegree=4 := by
    rw [←Polynomial.natDegree_mul hA.ne_zero hB.ne_zero,heq,hd]
  have hg {F : Polynomial ℤ} (hm : F.Monic) (hn : F≠1) (hf : F∣P) : 1<F.natDegree := by
    by_contra! hle
    by_cases hz : F.natDegree=0
    · have h' : F.coeff 0=1 := by simpa [Polynomial.leadingCoeff,hz] using hm.leadingCoeff
      exact hn (by rw [Polynomial.eq_C_of_natDegree_eq_zero hz,h',C_1])
    obtain ⟨x,hx⟩ := linear_monic_root hm (by omega)
    obtain ⟨G,hG⟩ := hf
    have hzero : P.eval x=0 := by rw [hG,eval_mul,hx,zero_mul]
    exact (ne_of_gt (hN s ((le_max_left ..).trans_lt hs) x)) hzero
  have hAd := hg hA h.1 (heq ▸ dvd_mul_right ..)
  have hBd := hg hB h.2 (heq ▸ dvd_mul_left ..)
  let φ := algebraMap ℤ ℚ
  have inj : Function.Injective φ := IsFractionRing.injective ℤ ℚ
  have hmem := hS s (A.map φ) (B.map φ) (hA.map φ) (hB.map φ)
    (by rw [natDegree_map_eq_of_injective inj]; omega)
    (by rw [natDegree_map_eq_of_injective inj]; omega)
    (by change P.map φ=_; rw [←heq,Polynomial.map_mul])
  have hb := Finset.le_sup (f:=Int.natAbs) hmem
  simp only [Int.natAbs_natCast] at hb
  omega

#print axioms eventually_irreducible_quartic_shifts

end ErdosStraus.BinomialShift
