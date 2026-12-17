import ErdosStraus.PrimePositionRowSpectrum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace ErdosStraus.PrimePositionUniformSlopes

open Finset PrimePositionRowSpectrum PrimePositionBiasCylinder
open scoped Classical

/-- If the later product equals a constant-slope product, every earlier
positive product lies above the corresponding constant-slope value.
Equality holds precisely when every local slope equals the prescribed one. -/
theorem earlier_product {ι : Type*} (S : Finset ι) (f : ι→ℝ) {a u v : ℝ}
    (ha : 0≤a) (hu : 0<u) (huv : u<v) (hf : ∀ q ∈ S, 0≤f q)
    (later : ∏ q ∈ S, (1+f q*v) = (1+a*v)^S.card) :
    (1+a*u)^S.card ≤ ∏ q ∈ S, (1+f q*u) ∧
    ((1+a*u)^S.card = ∏ q ∈ S, (1+f q*u) ↔ ∀ q ∈ S, f q=a) := by
  have hv := hu.trans huv
  let U := fun q => (1+f q*u)/(1+a*u)
  let V := fun q => (1+f q*v)/(1+a*v)
  let p := u*(1+a*v)/(v*(1+a*u))
  have hp : 0<p := by dsimp [p]; positivity
  have small : p<1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    linarith only [huv]
  have uv (q : ι) : U q = 1+p*(V q-1) := by
    dsimp [U,V,p]
    field_simp
    ring
  have pos (q : ι) (hq : q∈S) : 0<V q := by
    have := hf q hq
    dsimp [V]
    positivity
  have pv : (∏ q ∈ S, V q) = 1 := by
    rw [show (∏ q ∈ S, V q)=(∏ q ∈ S, (1+f q*v))/(1+a*v)^S.card by
      simp [V,prod_div_distrib],later,div_self (by positivity)]
  have powprod : ∏ q ∈ S, (V q)^p = 1 := by
    rw [Real.finset_prod_rpow _ _ (fun q hq => (pos q hq).le),pv,Real.one_rpow]
  have bound (q : ι) (hq : q∈S) : (V q)^p ≤ U q := by
    have h := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ V q-1 by linarith [pos q hq]) hp.le small.le
    rw [uv q]
    convert h using 1
    ring_nf
  have strict (q : ι) (hq : q∈S) (h : f q≠a) : (V q)^p < U q := by
    have ne : V q-1≠0 := by
      intro eq
      have ve : (1+f q*v)/(1+a*v)=1 := by change V q=1; linarith
      have coeff := (div_eq_iff (by positivity : 1+a*v≠0)).mp ve
      exact h (mul_right_cancel₀ hv.ne' (show f q*v=a*v by linarith only [coeff]))
    have st := rpow_one_add_lt_one_add_mul_self
      (show -1≤V q-1 by linarith [pos q hq]) ne hp small
    rw [uv q]
    convert st using 1
    ring_nf
  have ratio : ∏ q ∈ S, U q = (∏ q ∈ S, (1+f q*u))/(1+a*u)^S.card := by
    simp [U,prod_div_distrib]
  have denom : 0<(1+a*u)^S.card := by positivity
  constructor
  · have leq := prod_le_prod (fun q hq => Real.rpow_nonneg (pos q hq).le p) bound
    rw [powprod,ratio] at leq
    simpa using (le_div_iff₀ denom).mp leq
  · constructor
    · intro eq q hq
      by_contra h
      have st := prod_lt_prod (fun q hq => Real.rpow_pos_of_pos (pos q hq) p)
        bound ⟨q,hq,strict q hq h⟩
      rw [powprod,ratio,←eq,div_self denom.ne'] at st
      exact lt_irrefl _ st
    · intro h
      simp [prod_congr rfl (fun q hq => congrArg (fun z => 1+z*u) (h q hq))]

/-- Two arbitrary positive observations identify any prescribed uniform
slope in a tower of any degree. A single later observation already gives
a sharp lower bound for every earlier one. -/
theorem earlier_readout (r x i j : ℕ) {c : ℚ} (hc : 0 ≤ c) (hi : 0 < i) (hij : i < j)
    (later : readout r x j=(1+c*j)^(splitSupport r).card) :
    (1+c*i)^(splitSupport r).card ≤ readout r x i ∧
    ((1+c*i)^(splitSupport r).card = readout r x i ↔
      ∀ q ∈ splitSupport r, localSlope (r.factorization q) (x.factorization q)=c) := by
  let f := fun q => localSlope (r.factorization q) (x.factorization q)
  have evalR (n : ℕ) : (readout r x n:ℝ) = ∏ q ∈ splitSupport r, (1+(f q:ℝ)*n) := by
    rw [readout_prod]
    push_cast
    rfl
  have laterR : ∏ q ∈ splitSupport r, (1+(f q:ℝ)*j)=(1+(c:ℝ)*j)^(splitSupport r).card := by
    rw [←evalR]
    exact_mod_cast later
  have gen := earlier_product (splitSupport r) (fun q => (f q:ℝ))
    (by exact_mod_cast hc : 0 ≤ (c:ℝ)) (by exact_mod_cast hi : (0:ℝ) < i)
    (by exact_mod_cast hij : (i:ℝ) < j) (fun q _ => by dsimp [f,localSlope]; positivity) laterR
  rw [←evalR] at gen
  constructor
  · exact_mod_cast gen.1
  · constructor
    · intro h q hq
      have hh : (f q:ℝ)=(c:ℝ) := gen.2.mp (by exact_mod_cast h) q hq
      exact_mod_cast hh
    · intro h
      have hh (q : ℕ) (hq : q ∈ splitSupport r) : (f q:ℝ)=(c:ℝ) := by
        exact_mod_cast h q hq
      exact_mod_cast gen.2.mpr hh

theorem readout_of_uniform (r x n : ℕ) {c : ℚ}
    (h : ∀ q ∈ splitSupport r, localSlope (r.factorization q) (x.factorization q)=c) :
    readout r x n = (1+c*n)^(splitSupport r).card := by
  rw [readout_prod,←prod_const]
  exact prod_congr rfl (fun q hq => congrArg (fun z : ℚ => 1+z*n) (h q hq))

/-- The test applies at any two positive positions and to any prescribed
nonnegative rational slope, independently of the number of split primes. -/
theorem two_readouts_iff (r x i j : ℕ) {c : ℚ} (hc : 0 ≤ c) (hi : 0 < i) (hij : i < j) :
    (readout r x i=(1+c*i)^(splitSupport r).card ∧
      readout r x j=(1+c*j)^(splitSupport r).card) ↔
    ∀ q ∈ splitSupport r, localSlope (r.factorization q) (x.factorization q)=c := by
  constructor
  · rintro ⟨one,two⟩
    exact (earlier_readout r x i j hc hi hij two).2.mp one.symm
  · exact fun h => ⟨readout_of_uniform r x i h,readout_of_uniform r x j h⟩

#print axioms earlier_product
#print axioms earlier_readout
#print axioms readout_of_uniform
#print axioms two_readouts_iff

end ErdosStraus.PrimePositionUniformSlopes
