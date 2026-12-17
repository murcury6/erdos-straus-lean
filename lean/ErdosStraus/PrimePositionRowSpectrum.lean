import ErdosStraus.PrimePositionRowRigidity
import Mathlib.LinearAlgebra.Lagrange

namespace ErdosStraus.PrimePositionRowSpectrum

open Finset Polynomial PrimePositionBiasProgression PrimePositionBiasTransfer PrimePositionBiasCylinder
open scoped Classical

/-- Slope of one Euler factor after normalization at the endpoint. -/
def localSlope (e v : ℕ) : ℚ := (2*(e:ℚ))/(2*(v:ℚ)+1)

/-- The normalized slopes at the split primes, with multiplicities. -/
def spectrum (r x : ℕ) : Multiset ℚ :=
  (splitSupport r).val.map fun q => localSlope (r.factorization q) (x.factorization q)

private def sample (m : Multiset ℚ) (z : ℚ) := (m.map fun s => 1+s*z).prod

private noncomputable def charPoly (m : Multiset ℚ) : ℚ[X] :=
  (m.map (fun s => X - C s)).prod

private theorem sample_charPoly (m : Multiset ℚ) {z : ℚ} (hz : z ≠ 0) :
    sample m z = (-z)^m.card*(charPoly m).eval (-z⁻¹) := by
  induction m using Multiset.induction_on with
  | empty => simp [sample,charPoly]
  | cons s m ih =>
    simp only [sample,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
    simp only [charPoly,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,eval_mul,
      eval_sub,eval_X,eval_C] at ih ⊢
    rw [ih,pow_succ]
    field_simp
    ring

private theorem degree_charPoly (m : Multiset ℚ) : (charPoly m).degree = m.card := by
  unfold charPoly
  rw [degree_eq_natDegree (monic_multisetProd_X_sub_C m).ne_zero]
  simp

/-- The products of d arbitrary affine factors, each with constant term
one, identify their slopes from d distinct prescribed positive samples. -/
private theorem identify (m n : Multiset ℚ) (hcard : m.card=n.card)
    (h : ∀ j < m.card, sample m (j+1:ℕ) = sample n (j+1:ℕ)) : m=n := by
  let v := fun j : ℕ => -((j+1:ℕ):ℚ)⁻¹
  have hi : Set.InjOn v (range m.card) := by
    intro i hi j hj he
    simp only [v,neg_inj,inv_inj] at he
    exact Nat.succ.inj (by exact_mod_cast he)
  have eq : charPoly m=charPoly n := by
    apply eq_of_degree_le_of_eval_index_eq (range m.card) hi
    · simp [degree_charPoly]
    · simp [degree_charPoly,hcard]
    · exact (monic_multisetProd_X_sub_C m).trans (monic_multisetProd_X_sub_C n).symm
    · intro j hj
      have hpos : ((j+1:ℕ):ℚ) ≠ 0 := by positivity
      have eq := h j (mem_range.mp hj)
      rw [sample_charPoly m hpos,sample_charPoly n hpos,←hcard] at eq
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr hpos)) eq
  simpa only [charPoly,roots_multiset_prod_X_sub_C] using congrArg roots eq

/-- The tower value divided by its nonzero endpoint value. -/
noncomputable def readout (r x i : ℕ) : ℚ :=
  (((towerPolynomial r x).eval (i:ℤ):ℤ):ℚ)/(weight r x:ℚ)

private theorem readout_eq (r x i : ℕ) : readout r x i = sample (spectrum r x) i := by
  have wt : (weight r x:ℚ) = ∏ q ∈ splitSupport r, (2*(x.factorization q:ℚ)+1) := by
    simp [weight_eq,splitSupport,prod_filter,Nat.cast_prod]
  have ev : (((towerPolynomial r x).eval (i:ℤ):ℤ):ℚ) =
      ∏ q ∈ splitSupport r, (2*(r.factorization q:ℚ)*i+(2*(x.factorization q:ℚ)+1)) := by
    rw [towerPolynomial,eval_prod,Int.cast_prod]
    apply prod_congr rfl
    intro q _
    change (((C (2*(r.factorization q:ℤ))*X+C (2*(x.factorization q:ℤ)+1)).eval (i:ℤ):ℤ):ℚ) = _
    simp
  rw [readout,wt,ev,←prod_div_distrib]
  simp only [spectrum,sample,Multiset.map_map,Function.comp_def]
  change _ = ∏ q ∈ splitSupport r, (1+localSlope (r.factorization q) (x.factorization q)*i)
  apply prod_congr rfl
  intro q _
  unfold localSlope
  have h : 2*(x.factorization q:ℚ)+1≠0 := by positivity
  field_simp
  ring

theorem readout_prod (r x i : ℕ) :
    readout r x i = ∏ q ∈ splitSupport r,
      (1+localSlope (r.factorization q) (x.factorization q)*i) := by
  rw [readout_eq]
  simp only [sample,spectrum,Multiset.map_map,Function.comp_def]
  rfl

/-- For towers with equally many split primes, the first d normalized
positive samples agree exactly when the two slope multisets agree. -/
theorem readouts_iff_spectrum (r x s y : ℕ) (hdeg : (splitSupport r).card=(splitSupport s).card) :
    (∀ j < (splitSupport r).card, readout r x (j+1)=readout s y (j+1)) ↔
      spectrum r x=spectrum s y := by
  have hc (t z : ℕ) : (spectrum t z).card=(splitSupport t).card := by simp [spectrum]
  constructor
  · intro h
    apply identify _ _ (by simpa only [hc] using hdeg)
    intro j hj
    simpa only [readout_eq] using h j (by rwa [hc] at hj)
  · intro h j _
    simp only [readout_eq,h]

/-- Once the first d positive samples agree, the complete profiles agree. -/
theorem all_readouts_of_initial (r x s y : ℕ) (hdeg : (splitSupport r).card=(splitSupport s).card)
    (h : ∀ j < (splitSupport r).card, readout r x (j+1)=readout s y (j+1)) (i : ℕ) :
    readout r x i = readout s y i := by
  simp only [readout_eq,(readouts_iff_spectrum r x s y hdeg).mp h]

/-- Explicit inverse polynomial obtained from samples 1 through d.
Its roots, counted with multiplicities, recover the local slopes. -/
noncomputable def reconstruction (d : ℕ) (obs : ℕ → ℚ) : ℚ[X] :=
  let node := fun j : ℕ => -((j+1:ℕ):ℚ)⁻¹
  X^d + Lagrange.interpolate (range d) node (fun j =>
    obs (j+1)/(-((j+1:ℕ):ℚ))^d - (node j)^d)

/-- A finite initial row gives the actual multiset of local slopes
as the rational roots of an explicitly interpolated monic polynomial. -/
theorem roots_reconstruction (r x : ℕ) :
    (reconstruction (splitSupport r).card (readout r x)).roots = spectrum r x := by
  let m := spectrum r x
  let d := (splitSupport r).card
  let node := fun j : ℕ => -((j+1:ℕ):ℚ)⁻¹
  have hcard : m.card=d := by simp [m,d,spectrum]
  have hdegree : (charPoly m).degree=d := by rw [degree_charPoly,hcard]
  have inj : Set.InjOn node (range d) := by
    intro i _ j _ hij
    simp only [node,neg_inj,inv_inj] at hij
    exact Nat.succ.inj (by exact_mod_cast hij)
  have heq : charPoly m - X^d = Lagrange.interpolate (range d) node (fun j =>
      readout r x (j+1)/(-((j+1:ℕ):ℚ))^d - (node j)^d) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ inj
    · have sub := degree_sub_lt (hdegree.trans (degree_X_pow d).symm)
        (monic_multisetProd_X_sub_C m).ne_zero
        ((monic_multisetProd_X_sub_C m).trans (leadingCoeff_X_pow d).symm)
      simpa only [card_range,hdegree] using sub
    · intro j _
      rw [eval_sub,eval_pow,eval_X]
      congr 1
      have hz : ((j+1:ℕ):ℚ) ≠ 0 := by positivity
      apply (eq_div_iff (pow_ne_zero _ (neg_ne_zero.mpr hz))).mpr
      have hx := sample_charPoly m hz
      rw [readout_eq]
      rw [hcard] at hx
      simpa only [node,mul_comm] using hx.symm
  change (X^d + _).roots = m
  rw [←heq,add_sub_cancel]
  exact roots_multiset_prod_X_sub_C m

#print axioms readouts_iff_spectrum
#print axioms all_readouts_of_initial
#print axioms readout_prod
#print axioms roots_reconstruction

end ErdosStraus.PrimePositionRowSpectrum
