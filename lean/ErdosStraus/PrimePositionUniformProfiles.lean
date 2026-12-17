import ErdosStraus.PrimePositionUniformSlopes
import Mathlib.Algebra.GCDMonoid.Finset

namespace ErdosStraus.PrimePositionUniformProfiles

open Finset PrimePositionRowSpectrum
open scoped Classical

private theorem cross {e f v w : ℕ} (h : localSlope e v = localSlope f w) :
    e*(2*w+1)=(2*v+1)*f := by
  unfold localSlope at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact_mod_cast (show (e:ℚ)*(2*w+1)=(2*v+1)*f by linarith only [h])

private theorem scale {g b e m v : ℕ} (he : e=g*b) (hv : 2*v+1=(2*m+1)*b) :
    localSlope e v=2*(g:ℚ)/(2*(m:ℚ)+1) := by
  have lifted : 2*(v:ℚ)+1=(2*(m:ℚ)+1)*b := by exact_mod_cast hv
  unfold localSlope
  rw [div_eq_div_iff (by positivity) (by positivity),lifted,he]
  push_cast
  ring

/-- For a fixed nonempty support with positive multiplier exponents, every
uniform profile is an odd multiple of the exponent vector divided by its gcd.
The odd multiple also determines the common rational slope. -/
theorem uniform_iff_odd_multiple {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (e v : ι → ℕ) (he : ∀ q ∈ S, 0 < e q) (c : ℚ) :
    (∀ q ∈ S, localSlope (e q) (v q)=c) ↔
    ∃ m : ℕ, c=2*((S.gcd e:ℕ):ℚ)/(2*(m:ℚ)+1) ∧
      ∀ q ∈ S, 2*v q+1=(2*m+1)*(e q/S.gcd e) := by
  obtain ⟨q₀,h₀⟩ := hs
  let g := S.gcd e
  let D := fun q => 2*v q+1
  let H := S.gcd D
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => (he q₀ h₀).ne'
    (gcd_eq_zero_iff.mp hz q₀ h₀))
  have factor (q : ι) (hq : q ∈ S) : e q=g*(e q/g) :=
    (Nat.mul_div_cancel' (gcd_dvd hq)).symm
  constructor
  · intro h
    have ho : ¬2 ∣ H := fun hd => (show ¬2 ∣ D q₀ by dsimp [D]; omega)
      (hd.trans (gcd_dvd h₀))
    have oddH : H = 2*(H/2)+1 := by omega
    have profile (q : ι) (hq : q∈S) : D q=(2*(H/2)+1)*(e q/g) := by
      have common : S.gcd (fun j => e q * D j) = S.gcd (fun j => D q * e j) :=
        gcd_congr rfl (fun j hj => cross ((h q hq).trans (h j hj).symm))
      simp only [Finset.gcd_mul_left,normalize_eq] at common
      change e q * H = D q * g at common
      rw [←oddH]
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*D q = e q*H := by rw [mul_comm,common]
        _ = g*(H*(e q/g)) := by
          conv_lhs => rw [factor q hq]
          ring
    exact ⟨H/2,(h q₀ h₀).symm.trans (scale (factor q₀ h₀) (profile q₀ h₀)),profile⟩
  · rintro ⟨m,rfl,h⟩ q hq
    exact scale (factor q hq) (h q hq)

/-- All attainable common slopes are indexed by odd denominators. Such
a slope is attainable precisely when all reduced exponents are odd. -/
theorem attainable_iff {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (e : ι→ℕ) (he : ∀ q ∈ S, 0 < e q) (c : ℚ) :
    (∃ v : ι→ℕ, ∀ q ∈ S, localSlope (e q) (v q)=c) ↔
    (∀ q ∈ S, Odd (e q/S.gcd e)) ∧ ∃ m : ℕ, c=2*((S.gcd e:ℕ):ℚ)/(2*(m:ℚ)+1) := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨m,hc,hm⟩ := (uniform_iff_odd_multiple S hs e v he c).mp h
    refine ⟨fun q hq => ?_,m,hc⟩
    have odd : Odd ((2*m+1)*(e q/S.gcd e)) := by rw [←hm q hq]; exact ⟨v q,rfl⟩
    exact (Nat.odd_mul.mp odd).2
  · rintro ⟨odd,m,hm⟩
    let v := fun q => ((2*m+1)*(e q/S.gcd e))/2
    refine ⟨v,(uniform_iff_odd_multiple S hs e v he c).mpr ⟨m,hm,?_⟩⟩
    intro q hq
    have od : Odd ((2*m+1)*(e q/S.gcd e)) := (show Odd (2*m+1) from ⟨m,rfl⟩).mul (odd q hq)
    obtain ⟨k,hk⟩ := od
    dsimp [v]
    omega

/-- Distinct dyadic orders among the multiplier exponents preclude a
common slope for every endpoint profile. -/
theorem different_tags {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    (tags : e.factorization 2≠f.factorization 2) (v w : ℕ) :
    localSlope e v≠localSlope f w := by
  intro h
  have eq := congrArg (fun n : ℕ => n.factorization 2) (cross h)
  have odd (k : ℕ) : (2*k+1).factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  simp only [Nat.factorization_mul he.ne' (by omega : 2*w+1≠0),
    Nat.factorization_mul (by omega : 2*v+1≠0) hf.ne',Finsupp.add_apply,odd,add_zero,zero_add] at eq
  exact tags eq

/-- Equal dyadic orders are also sufficient: the odd parts of the
exponents furnish a valuation profile with a common slope. -/
theorem exists_uniform_iff_tags {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (e : ι→ℕ) (he : ∀ q ∈ S, 0 < e q) :
    (∃ (c : ℚ) (v : ι→ℕ), ∀ q ∈ S, localSlope (e q) (v q)=c) ↔
    ∃ t : ℕ, ∀ q ∈ S, (e q).factorization 2=t := by
  constructor
  · rintro ⟨c,v,h⟩
    obtain ⟨j,hj⟩ := hs
    refine ⟨(e j).factorization 2,fun q hq => ?_⟩
    by_contra diff
    exact different_tags (he q hq) (he j hj) diff _ _ ((h q hq).trans (h j hj).symm)
  · rintro ⟨t,h⟩
    let b := fun q => ordCompl[2] (e q)
    refine ⟨2*((2^t:ℕ):ℚ),fun q => b q/2,fun q hq => ?_⟩
    have nd : ¬2 ∣ b q := Nat.not_dvd_ordCompl Nat.prime_two (he q hq).ne'
    have de : e q=2^t*b q := by
      rw [←h q hq]
      exact (Nat.ordProj_mul_ordCompl_eq_self (e q) 2).symm
    have hv : 2*(b q/2)+1=(2*0+1)*b q := by omega
    simpa using scale de hv

/-- Two positive observations fail to recover a general three-slope
spectrum even with the multiplier held fixed. The third distinguishes
these two profiles. -/
theorem cubic_collision :
    let r := 7^3*13^2*19
    let x := 7*19^4
    let y := 13^3*19
    readout r x 1=55/3 ∧ readout r y 1=55/3 ∧ readout r x 2=65 ∧ readout r y 2=65 ∧
      readout r x 3=455/3 ∧ readout r y 3=1083/7 := by
  let r : ℕ := 7^3*13^2*19
  let x : ℕ := 7*19^4
  let y : ℕ := 13^3*19
  have p : Nat.Prime 7 := by decide
  have q : Nat.Prime 13 := by decide
  have t : Nat.Prime 19 := by decide
  have S : PrimePositionBiasCylinder.splitSupport r={7,13,19} := by
    unfold PrimePositionBiasCylinder.splitSupport
    dsimp only [r]
    rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) p,Nat.primeFactors_prime_pow (by decide) q,t.primeFactors]
    decide
  have fr : r.factorization=Finsupp.single 7 3 + Finsupp.single 13 2 + Finsupp.single 19 1 := by
    dsimp only [r]
    rw [Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
      p.factorization_pow,q.factorization_pow,t.factorization]
  have fx : x.factorization=Finsupp.single 7 1 + Finsupp.single 19 4 := by
    dsimp only [x]
    rw [Nat.factorization_mul (by decide) (by decide),p.factorization,t.factorization_pow]
  have fy : y.factorization=Finsupp.single 13 3 + Finsupp.single 19 1 := by
    dsimp only [y]
    rw [Nat.factorization_mul (by decide) (by decide),q.factorization_pow,t.factorization]
  change readout r x 1=_ ∧ readout r y 1=_ ∧ readout r x 2=_ ∧ readout r y 2=_ ∧
    readout r x 3=_ ∧ readout r y 3=_
  simp only [readout_prod,S,localSlope,fr,fx,fy,Finsupp.add_apply,Finsupp.single_apply]
  norm_num

#print axioms uniform_iff_odd_multiple
#print axioms attainable_iff
#print axioms different_tags
#print axioms exists_uniform_iff_tags
#print axioms cubic_collision

end ErdosStraus.PrimePositionUniformProfiles
