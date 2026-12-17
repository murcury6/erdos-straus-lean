import ErdosStraus.PrimePositionBiasProgression

namespace ErdosStraus.PrimePositionRowRigidity

open Finset Polynomial PrimePositionBiasCylinder PrimePositionBiasTransfer
open PrimePositionBiasProgression
open scoped Classical

private def a (r q : ℕ) : ℤ := 2*(r.factorization q:ℤ)
private def b (x q : ℕ) : ℤ := 2*(x.factorization q:ℤ)+1

private theorem eval_factors (r x : ℕ) (i : ℤ) :
    (towerPolynomial r x).eval i = ∏ q ∈ splitSupport r, (a r q*i+b x q) := by
  rw [towerPolynomial, eval_prod]
  apply prod_congr rfl
  intro q _
  change (C (a r q)*X+C (b x q)).eval i = _
  simp

private theorem weight_factors (r x : ℕ) :
    (weight r x : ℤ) = ∏ q ∈ splitSupport r, b x q := by
  simp [weight_eq, splitSupport, prod_filter, b, Nat.cast_prod]

theorem eval_zero (r x : ℕ) : (towerPolynomial r x).eval 0 = (weight r x:ℤ) := by
  simp [eval_factors,weight_factors]

/-- The sharp comparison at one split prime, in homogeneous integer form. -/
private theorem local_bound (u w : ℤ) (hu : 0 ≤ u) (hw : 0 < w) :
    (3:ℤ)^6*w*(2*u+w)^5 ≤ 5^5*(u+w)^6 ∧
    ((3:ℤ)^6*w*(2*u+w)^5 = 5^5*(u+w)^6 ↔ u=2*w) := by
  let c := 3125*u^4 + 7922*u^3*w + 7743*u^2*w^2 + 3464*u*w^3 + 599*w^4
  have hc : 0 < c := by dsimp [c]; positivity
  have id : 5^5*(u+w)^6-3^6*w*(2*u+w)^5 = (u-2*w)^2*c := by dsimp [c]; ring
  constructor
  · linarith [mul_nonneg (sq_nonneg (u-2*w)) hc.le]
  · constructor
    · intro h
      have z : (u-2*w)^2*c=0 := by linarith only [id,h]
      have z' := (mul_eq_zero.mp z).resolve_right hc.ne'
      nlinarith only [z', sq_nonneg (u-2*w-1), sq_nonneg (u-2*w+1)]
    · rintro rfl
      ring

/-- Once every split exponent has its calibrated value, all samples
of the tower polynomial follow the same odd-power law. -/
theorem eval_of_calibrated (r x : ℕ)
    (h : ∀ q ∈ splitSupport r, r.factorization q = 2*x.factorization q+1) (i : ℤ) :
    (towerPolynomial r x).eval i = (2*i+1)^(splitSupport r).card*(weight r x:ℤ) := by
  rw [eval_factors,weight_factors,←prod_const,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have he : (r.factorization q:ℤ) = 2*(x.factorization q:ℤ)+1 := by exact_mod_cast h q hq
  simp only [a,b,he]
  ring

/-- Two nonconstant samples of any degree detect the entire odd-power
profile, including every individual endpoint valuation. -/
theorem two_sample_iff (r x : ℕ) :
    ((towerPolynomial r x).eval 1 = 3^(splitSupport r).card*(weight r x:ℤ) ∧
     (towerPolynomial r x).eval 2 = 5^(splitSupport r).card*(weight r x:ℤ)) ↔
    ∀ q ∈ splitSupport r, r.factorization q = 2*x.factorization q+1 := by
  constructor
  · rintro ⟨one,two⟩
    let S := splitSupport r
    let L := fun q => (3:ℤ)^6*b x q*(2*a r q+b x q)^5
    let R := fun q => (5:ℤ)^5*(a r q+b x q)^6
    have leq (q : ℕ) := local_bound (a r q) (b x q)
      (by dsimp [a]; positivity) (by dsimp [b]; positivity)
    have e1 : ∏ q ∈ S, (a r q+b x q) = 3^S.card*(weight r x:ℤ) := by
      simpa [S,eval_factors] using one
    have e2 : ∏ q ∈ S, (2*a r q+b x q) = 5^S.card*(weight r x:ℤ) := by
      simpa [S,eval_factors,mul_comm] using two
    have equal : ∏ q ∈ S, L q = ∏ q ∈ S, R q := by
      have e0 : ∏ q ∈ S, b x q = (weight r x:ℤ) := (weight_factors r x).symm
      simp only [L,R,prod_mul_distrib,prod_const,prod_pow,e0,e1,e2]
      rw [mul_pow,mul_pow]
      simp only [←pow_mul]
      ring_nf
    intro q hq
    have e : L q=R q := by
      by_contra ne
      have strict := prod_lt_prod (s:=S) (f:=L) (g:=R)
        (fun j _ => by dsimp [L,a,b]; positivity) (fun j _ => (leq j).1)
        ⟨q,hq,lt_of_le_of_ne (leq q).1 ne⟩
      exact strict.ne equal
    have ev := (leq q).2.mp e
    dsimp [a,b] at ev
    exact_mod_cast (show (r.factorization q:ℤ)=2*(x.factorization q:ℤ)+1 by omega)
  · intro h
    constructor
    · simpa using eval_of_calibrated r x h 1
    · simpa using eval_of_calibrated r x h 2

#print axioms eval_of_calibrated
#print axioms eval_zero
#print axioms two_sample_iff

end ErdosStraus.PrimePositionRowRigidity
