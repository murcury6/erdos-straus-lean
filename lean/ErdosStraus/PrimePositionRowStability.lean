import ErdosStraus.PrimePositionObservedSpectrum

namespace ErdosStraus.PrimePositionRowStability

open Finset PrimePositionBiasCylinder PrimePositionRowSpectrum PrimePositionObservedSpectrum
open scoped Classical

/-- The two-observation statistic, normalized to zero on the odd-power profile. -/
def defect (s : ℕ) (R₁ R₂ : ℚ) : ℚ := (5^5/3^6:ℚ)^s*R₁^6/R₂^5-1

/-- Quadratic distance from slope two, with the natural linear weight at infinity. -/
def errorTerm (a : ℚ) : ℚ := (a-2)^2/(1+2*a)

private def single (a : ℚ) : ℚ := (5^5/3^6:ℚ)*(1+a)^6/(1+2*a)^5

private theorem local_stability {a : ℚ} (ha : 0≤a) :
    (3125/11664:ℚ)*errorTerm a ≤ single a-1 := by
  have den : 0<1+2*a := by positivity
  have poly : 0≤26752*a^3+48888*a^2+30424*a+6459 := by positivity
  unfold single errorTerm
  field_simp [den.ne']
  nlinarith only [mul_nonneg (sq_nonneg (a-2)) poly]

private theorem single_ge_one {a : ℚ} (ha : 0≤a) : 1≤single a := by
  have h := local_stability ha
  have e : 0≤errorTerm a := by unfold errorTerm; positivity
  linarith

private theorem sum_le_prod {ι : Type*} (S : Finset ι) (f : ι→ℚ) (h : ∀ q∈S,0≤f q) :
    1+∑ q∈S,f q ≤ ∏ q∈S,(1+f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have h' (q : ι) (hq : q∈S) := h q (mem_insert_of_mem hq)
    have ih' := ih h'
    have hp := Finset.sum_nonneg h'
    have hf := h u (mem_insert_self u S)
    rw [sum_insert hu,prod_insert hu]
    calc
      _ ≤ (1+f u)*(1+∑ q∈S,f q) := by nlinarith only [mul_nonneg hf hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih' (by linarith)

/-- The two samples bound the total quadratic deviation of all slopes.
The coefficient is independent of the number of factors. -/
theorem product_stability {ι : Type*} (S : Finset ι) (a : ι→ℚ) (ha : ∀ q∈S,0≤a q) :
    (3125/11664:ℚ)*(∑ q∈S,errorTerm (a q)) ≤
      defect S.card (∏ q∈S,(1+a q)) (∏ q∈S,(1+2*a q)) := by
  have l := Finset.sum_le_sum fun q hq => local_stability (ha q hq)
  have g := sum_le_prod S (fun q => single (a q)-1) (fun q hq => sub_nonneg.mpr (single_ge_one (ha q hq)))
  simp only [add_sub_cancel] at g
  have eq : (∏ q∈S,single (a q)) =
      (5^5/3^6:ℚ)^S.card*(∏ q∈S,(1+a q))^6/(∏ q∈S,(1+2*a q))^5 := by
    simp only [single,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.prod_pow,div_pow]
  rw [←Finset.mul_sum] at l
  rw [eq] at g
  unfold defect
  linarith

theorem readout_stability (r x : ℕ) :
    (3125/11664:ℚ)*(∑ q∈splitSupport r,errorTerm (localSlope (r.factorization q) (x.factorization q))) ≤
      defect (splitSupport r).card (readout r x 1) (readout r x 2) := by
  simpa [readout_prod,mul_comm] using product_stability (splitSupport r)
    (fun q => localSlope (r.factorization q) (x.factorization q)) (fun q _ => by
      unfold localSlope; positivity)

private theorem denom_bound {d e u : ℚ} (hd : 0≤d) (he : 0≤e) (hu : 1≤u) (h : d≤e+u) :
    d*(d+4*e) ≤ (e+1)*(5*e+1)*u^2 := by
  have l : d ≤ (e+1)*u := by nlinarith [mul_nonneg he (sub_nonneg.mpr hu)]
  have r : d+4*e ≤ (5*e+1)*u := by nlinarith [mul_nonneg he (sub_nonneg.mpr hu)]
  calc d*(d+4*e) ≤ ((e+1)*u)*((5*e+1)*u) :=
         mul_le_mul l r (by positivity) (hd.trans l)
       _ = _ := by ring

/-- Every erroneous valuation has a positive cost depending only on the
multiplier exponent, even when the denominator exponent is unbounded. -/
theorem arithmetic_separation (e v : ℕ) (wrong : e≠2*v+1) :
    4/(((e:ℚ)+1)*(5*e+1)) ≤ errorTerm (localSlope e v) := by
  let d : ℚ := 2*(v:ℚ)+1
  have hd : 0<d := by dsimp [d]; positivity
  have he : (0:ℚ)≤e := by positivity
  have eq : errorTerm (localSlope e v) = 4*((e:ℚ)-d)^2/(d*(d+4*e)) := by
    change ((2*(e:ℚ)/d-2)^2/(1+2*(2*e/d)))=_
    field_simp [hd.ne', show d+4*(e:ℚ)≠0 by positivity]
    ring
  rw [eq,div_le_div_iff₀ (by positivity) (by positivity)]
  rcases lt_or_gt_of_ne wrong with h|h
  · have h' : (e:ℚ)+1 ≤ d := by dsimp [d]; exact_mod_cast (show e+1≤2*v+1 by omega)
    have bd := denom_bound hd.le he (show 1≤d-e by linarith) (show d≤e+(d-e) by linarith)
    nlinarith only [bd]
  · have h' : d+1 ≤ (e:ℚ) := by dsimp [d]; exact_mod_cast (show 2*v+1+1≤e by omega)
    have bd := denom_bound hd.le he (show 1≤(e:ℚ)-d by linarith) (show d≤e+(e-d) by linarith)
    nlinarith only [bd]

/-- A sum over only the misidentified prime exponents is bounded by a
statistic of the two measured discrepancy ratios. -/
theorem observed_error_budget {t r N p x : ℕ} (R : Row t r N p x) (length : 2≤N) :
    (3125/2916:ℚ)*(∑ q∈(splitSupport r).filter (fun q => r.factorization q≠2*x.factorization q+1),
      1/(((r.factorization q:ℚ)+1)*(5*r.factorization q+1))) ≤
      defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2) := by
  rw [observed_eq_readout R (by omega : 1≤N),observed_eq_readout R length]
  apply le_trans _ (readout_stability r x)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro q _
  split_ifs with h
  · have le := arithmetic_separation _ _ h
    convert mul_le_mul_of_nonneg_left le (by norm_num : (0:ℚ)≤3125/11664) using 1
    ring
  · have h : 0≤errorTerm (localSlope (r.factorization q) (x.factorization q)) := by
      unfold errorTerm localSlope
      positivity
    positivity

/-- A uniform upper bound on the multiplier exponents turns the weighted
error budget into a bound for the number of incorrect prime exponents. -/
theorem error_count_bound {t r N p x E : ℕ} (R : Row t r N p x) (length : 2≤N)
    (cap : ∀ q∈splitSupport r, r.factorization q≤E) :
    (3125/2916:ℚ)*(((splitSupport r).filter (fun q =>
      r.factorization q≠2*x.factorization q+1)).card:ℚ) ≤
      (((E:ℚ)+1)*(5*E+1))*defect (splitSupport r).card
        (observed r N p x 1) (observed r N p x 2) := by
  let S := (splitSupport r).filter (fun q => r.factorization q≠2*x.factorization q+1)
  let D : ℚ := (E+1:ℚ)*(5*E+1)
  have dp : 0<D := by dsimp [D]; positivity
  have per (q : ℕ) (hq : q∈S) :
      1/D ≤ 1/(((r.factorization q:ℚ)+1)*(5*r.factorization q+1)) := by
    have le : (r.factorization q:ℚ)≤E := by exact_mod_cast cap q (mem_filter.mp hq).1
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have sum := Finset.sum_le_sum per
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  have scaled := mul_le_mul_of_nonneg_left sum (by norm_num : (0:ℚ)≤3125/2916)
  have obs := observed_error_budget R length
  change _ ≤ D * _
  rw [mul_comm D]
  apply (div_le_iff₀ dp).mp
  calc (3125/2916:ℚ)*(S.card:ℚ)/D = (3125/2916:ℚ)*((S.card:ℚ)*(1/D)) := by ring
       _ ≤ _ := scaled.trans obs

/-- Within the explicit radius the whole row must agree exactly with the
target, even without any a priori upper bound on the prime exponents of x. -/
theorem within_radius {t r N p x E : ℕ} (R : Row t r N p x) (length : 2≤N)
    (cap : ∀ q∈splitSupport r, r.factorization q≤E)
    (small : defect (splitSupport r).card (observed r N p x 1) (observed r N p x 2) <
      (3125/2916:ℚ)/(((E:ℚ)+1)*(5*E+1))) :
    (∀ q∈splitSupport r, r.factorization q=2*x.factorization q+1) ∧
    ∀ i≤N, observed r N p x i=(1+2*(i:ℚ))^(splitSupport r).card := by
  have cnt := error_count_bound R length cap
  have strict := (lt_div_iff₀ (by positivity)).mp small
  rw [mul_comm] at strict
  have align (q : ℕ) (hq : q∈splitSupport r) : r.factorization q=2*x.factorization q+1 := by
    by_contra bad
    have mem : q∈(splitSupport r).filter (fun q => r.factorization q≠2*x.factorization q+1) :=
      mem_filter.mpr ⟨hq,bad⟩
    have pos := Finset.card_pos.mpr ⟨q,mem⟩
    have one : (1:ℚ)≤(((splitSupport r).filter (fun q =>
        r.factorization q≠2*x.factorization q+1)).card:ℚ) := by exact_mod_cast pos
    linarith only [cnt,strict,one]
  refine ⟨align,fun i hi => ?_⟩
  rw [observed_eq_readout R hi]
  apply PrimePositionUniformSlopes.readout_of_uniform
  intro q hq
  unfold localSlope
  rw [align q hq]
  push_cast
  field_simp

private theorem local_upper {a : ℚ} (ha : 0≤a) :
    single a-1 ≤ ((3125/11664:ℚ)+(6459/11664)/(1+2*a))*errorTerm a := by
  have den : 0<1+2*a := by positivity
  have poly : 0≤24920*a^3+28620*a^2+8330*a := by positivity
  unfold single errorTerm
  field_simp [den.ne']
  nlinarith only [mul_nonneg (sq_nonneg (a-2)) poly]

/-- Even single Euler factors with integer multiplier exponents and
denominator exponent zero rule out every larger universal coefficient. -/
theorem optimal_coefficient (c : ℚ)
    (valid : ∀ e : ℕ, c*errorTerm (localSlope e 0) ≤
      defect 1 (1+localSlope e 0) (1+2*localSlope e 0)) : c≤3125/11664 := by
  by_contra! large
  obtain ⟨e,he⟩ := exists_nat_gt ((6459/11664:ℚ)/(c-3125/11664)+2)
  have pos : 0<c-3125/11664 := by linarith
  have dpos : 0<(6459/11664:ℚ)/(c-3125/11664) := by positivity
  have el : 1<(e:ℚ) := by linarith
  have epos : 0≤2*(e:ℚ) := by positivity
  have err : 0<errorTerm (2*(e:ℚ)) := by
    unfold errorTerm
    exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have smaller : (6459/11664:ℚ)/(1+2*(2*(e:ℚ))) < c-3125/11664 := by
    rw [div_lt_iff₀ (by positivity)]
    have bound : (6459/11664:ℚ)/(c-3125/11664) < 1+2*(2*(e:ℚ)) := by linarith
    simpa [mul_comm] using (div_lt_iff₀ pos).mp bound
  have l : c*errorTerm (2*(e:ℚ)) ≤ single (2*(e:ℚ))-1 := by
    simpa [single,defect,localSlope] using valid e
  have both := le_of_mul_le_mul_right (l.trans (local_upper epos)) err
  linarith

#print axioms product_stability
#print axioms readout_stability
#print axioms arithmetic_separation
#print axioms observed_error_budget
#print axioms error_count_bound
#print axioms within_radius
#print axioms optimal_coefficient

end ErdosStraus.PrimePositionRowStability
