import ErdosStraus.EvenQuarticDensity

namespace ErdosStraus.BinomialShift

open Polynomial

/-- After clearing denominators and translating to eliminate the cubic
term, this coefficient is zero exactly when the remaining quartic is even. -/
def quarticTilt {R : Type*} [CommRing R] (P : Polynomial R) : R :=
  P.coeff 3^3 - 4*P.coeff 4*P.coeff 3*P.coeff 2 + 8*P.coeff 4^2*P.coeff 1

/-- The depressed-quartic substitution with integral normalizations. The
coefficient of its linear term is eight times the original tilt. -/
theorem depressed_quartic_identity (a b c d e x : ℤ) :
    let y := 4*a*x+b
    256*a^3*(a*x^4+b*x^3+c*x^2+d*x+e) =
      y^4+(16*a*c-6*b^2)*y^2+8*(b^3-4*a*b*c+8*a^2*d)*y+
        (256*a^3*e-64*a^2*b*d+16*a*b^2*c-3*b^4) := by
  dsimp; ring

/-- Quantitative multiplicity for even quartics transfers to quartics
that become even after translation by a rational number. -/
theorem quartic_logRich_of_zero_tilt_and_even (P : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hd : P.natDegree=4) (hl : 0<P.leadingCoeff) (hM : 0<M) (ht : quarticTilt P=0)
    (heven : ∀ b e : ℤ, ∀ t U V : ℕ, 0<t → 0<V →
      LogRich t (fun j => let y : ℤ := (U+V*j:ℕ); (y^4+b*y^2+e).toNat) H)
    (hk : 0<k) : LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  let a := (P.coeff 4).toNat
  let b := P.coeff 3
  let c := P.coeff 2
  let d := P.coeff 1
  let e := P.coeff 0
  have ha : 0<P.coeff 4 := by simpa [Polynomial.leadingCoeff,hd] using hl
  have he : (a:ℤ)=P.coeff 4 := Int.toNat_of_nonneg ha.le
  have hap : 0<a := by dsimp [a]; omega
  let β := 16*(a:ℤ)*c-6*b^2
  let γ := 256*(a:ℤ)^3*e-64*(a:ℤ)^2*b*d+16*(a:ℤ)*b^2*c-3*b^4
  let F : Polynomial ℤ := X^4+C β*X^2+C γ
  apply logRich_of_power_identity P F k 1 (256*a^3) (4*a) A M b H
    (by positivity) (by positivity) hM
  · intro U V hV
    simpa only [F,eval_add,eval_mul,eval_X,eval_C,eval_pow,pow_one]
      using heven β γ (256*a^3*k) U V (by positivity) hV
  · intro x
    have hP : P.eval x=(P.coeff 4)*x^4+b*x^3+c*x^2+d*x+e := by
      rw [Polynomial.eval_eq_sum_range' (n:=5) (p:=P) (by omega)]
      simp [b,c,d,e,Finset.sum_range_succ]; ring
    have hid := depressed_quartic_identity (P.coeff 4) b c d e x
    change b^3-4*(P.coeff 4)*b*c+8*(P.coeff 4)^2*d=0 at ht
    simp only [ht,mul_zero,zero_mul,add_zero] at hid
    simpa only [F,β,γ,hP,pow_one,eval_add,eval_mul,eval_X,eval_C,eval_pow,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,he] using hid

set_option maxHeartbeats 500000 in
/-- Composition of two quadratics has zero odd linear term after
translation to its point of symmetry. This works over the rationals. -/
theorem quarticTilt_comp_quadratics {R : Type*} [CommRing R] (P Q : Polynomial R)
    (hP : P.natDegree≤2) (hQ : Q.natDegree≤2) : quarticTilt (P.comp Q)=0 := by
  let a := P.coeff 2
  let b := P.coeff 1
  let c := P.coeff 0
  let u := Q.coeff 2
  let v := Q.coeff 1
  let w := Q.coeff 0
  have repr (F : Polynomial R) (h : F.natDegree≤2) :
      F = C (F.coeff 2)*X^2+C (F.coeff 1)*X+C (F.coeff 0) := by
    calc
      F = _ := F.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
      _ = _ := by simp [Finset.sum_range_succ]; ring
  have hqp : P.comp Q =
      C (a*u^2)*X^4+C (2*a*u*v)*X^3+C (a*v^2+2*a*u*w+b*u)*X^2+
      C (2*a*v*w+b*v)*X+C (a*w^2+b*w+c) := by
    conv_lhs => rw [repr P hP,repr Q hQ]
    simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp]
    dsimp only [a,b,c,u,v,w]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [hqp]
  simp only [quarticTilt,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
  norm_num
  ring

/-- A decomposition over the rational numbers suffices to detect the
integral zero-tilt condition. -/
theorem quarticTilt_zero_of_rational_composition (P : Polynomial ℤ) (F G : Polynomial ℚ)
    (hF : F.natDegree≤2) (hG : G.natDegree≤2) (h : P.map (Int.castRingHom ℚ)=F.comp G) :
    quarticTilt P=0 := by
  have hz := quarticTilt_comp_quadratics F G hF hG
  rw [← h] at hz
  dsimp only [quarticTilt] at hz ⊢
  simp only [coeff_map,Int.coe_castRingHom] at hz
  exact_mod_cast hz

/-- All prescribed logarithmic savings hold for every positive-leading
quartic whose depressed form is even. -/
theorem zero_tilt_quartic_logRich (P : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hd : P.natDegree=4) (hl : 0<P.leadingCoeff) (ht : quarticTilt P=0)
    (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  apply quartic_logRich_of_zero_tilt_and_even P k A M H hd hl hM ht _ hk
  intro b e t U V ht hV
  simpa only [Nat.cast_one,one_mul] using even_quartic_logRich 1 b e t U V H
    (by decide) ht hV hH

/-- The quartic conclusion includes every integer quartic that decomposes
over the rationals as a composition of two quadratics. -/
theorem rational_quadratic_composition_logRich (P : Polynomial ℤ) (F G : Polynomial ℚ)
    (k A M : ℕ) (H : ℝ) (hF : F.natDegree=2) (hG : G.natDegree=2)
    (hc : P.map (Int.castRingHom ℚ)=F.comp G) (hl : 0<P.leadingCoeff)
    (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  have hd : P.natDegree=4 := by
    rw [←Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective P,hc,
      Polynomial.natDegree_comp,hF,hG]
  exact zero_tilt_quartic_logRich P k A M H hd hl
    (quarticTilt_zero_of_rational_composition P F G hF.le hG.le hc) hk hM hH

#print axioms zero_tilt_quartic_logRich
#print axioms rational_quadratic_composition_logRich

end ErdosStraus.BinomialShift
