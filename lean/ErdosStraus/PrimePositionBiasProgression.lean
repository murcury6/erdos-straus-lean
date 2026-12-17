import ErdosStraus.PrimePositionBiasCylinder
import Mathlib.Algebra.Group.ForwardDiff

namespace ErdosStraus.PrimePositionBiasProgression

open Finset Polynomial Filter PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionThreePowerDensity PrimePositionThreePowerTower PrimePositionThreeExact
open PrimePositionBiasTransfer PrimePositionBiasCylinder PrimePositionOppositeBias
open scoped Topology Classical

private noncomputable def linearFactor (r x q : ℕ) : ℤ[X] :=
  C (2*(r.factorization q:ℤ))*X + C (2*(x.factorization q:ℤ)+1)

/-- As the prescribed first denominator is multiplied repeatedly by r,
each split prime of r contributes one affine Euler factor. -/
noncomputable def towerPolynomial (r x : ℕ) : ℤ[X] :=
  ∏ q∈splitSupport r, linearFactor r x q

/-- The number of distinct split prime divisors gives the exact degree. -/
theorem tower_degree (r x : ℕ) :
    (towerPolynomial r x).natDegree=(splitSupport r).card := by
  have deg (q : ℕ) (hq : q∈splitSupport r) : (linearFactor r x q).natDegree=1 := by
    obtain ⟨qp,div,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
    have pos := (qp.dvd_iff_one_le_factorization nz).mp div
    unfold linearFactor
    rw [natDegree_add_C,natDegree_C_mul_X]
    positivity
  rw [towerPolynomial,natDegree_prod _ _ (fun q hq => by
    have d := deg q hq
    intro z
    simp [z] at d)]
  simpa using sum_congr rfl deg

private theorem eval_weight {r x : ℕ} (hr : r≠0) (hx : x≠0) (i : ℕ) :
    (towerPolynomial r x).eval (i:ℤ)=(weight r (r^i*x):ℤ) := by
  rw [towerPolynomial,eval_prod,splitSupport,prod_filter,weight_eq,Nat.cast_prod]
  apply prod_congr rfl
  intro q _
  by_cases mem : q%3=1
  · simp [mem,linearFactor,Nat.factorization_mul (pow_ne_zero _ hr) hx,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    ring
  · simp [mem]

theorem bias_polynomial {r x : ℕ} (hr : r≠0) (hx : x≠0) (i : ℕ) :
    (weight r x:ℤ)*threeBias (r^i*x)=(threeBias x:ℤ)*(towerPolynomial r x).eval (i:ℤ) := by
  rw [eval_weight hr hx]
  rcases Nat.eq_zero_or_pos i with z|pos
  · simp [z,mul_comm]
  · have same (y : ℕ) : weight (r^i) y=weight r y := by
      simp only [weight_eq,Nat.primeFactors_pow _ pos.ne']
    have b := bias_product_transfer (pow_ne_zero i hr) hx
    rw [same,same,mul_comm _ (threeBias x)] at b
    exact_mod_cast b

/-- Signs are normalized by the numerator class modulo three. -/
def orientation (n : ℕ) : ℤ := if n%3=1 then 1 else -1

noncomputable def orientedCount (t n p x : ℕ) : ℤ := orientation n * ((3:ℤ)^t*discrepancy n p x)

private def accurate (t n p : ℕ) : Prop := ∀ x : ℕ, n*x=p+gap t →
  orientedCount t n p x = if p%3=1 then 0 else (threeBias x:ℤ)

private theorem accurate_of_marks {t n p x : ℕ} (hp : p.Prime) (hn : 2≤n) (big : gap t<p)
    (edge : n*x=p+gap t) (marks : Marks t x) :
    orientedCount t n p x=if p%3=1 then 0 else (threeBias x:ℤ) := by
  have eq := gap_discrepancy hp hn big edge marks
  unfold orientedCount discrepancy
  rw [eq]
  by_cases c : p%3=1 <;> by_cases s : n%3=1 <;> simp [orientation,c,s]

private theorem accurate_density (t n : ℕ) (hn : 2≤n) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬accurate t n p)) atTop (𝓝 0) := by
  apply zero_of_eventually_imp _ (prime_discrepancy t n hn)
  filter_upwards [eventually_gt_atTop (gap t)] with p big
  rintro ⟨hp,no⟩
  by_contra! all
  apply no
  intro x edge
  have eq := all hp x big edge
  unfold orientedCount discrepancy
  rw [eq]
  by_cases c : p%3=1 <;> by_cases s : n%3=1 <;> simp [orientation,c,s]

private theorem finite_failures (t : ℕ) (S : Finset ℕ) (good : ∀ n∈S,2≤n) :
    Tendsto (primeShare (fun p => ∃ n∈S,p.Prime ∧ ¬accurate t n p)) atTop (𝓝 0) := by
  induction S using Finset.induction_on with
  | empty =>
    have eq : primeShare (fun p => ∃ n∈(∅:Finset ℕ),p.Prime ∧ ¬accurate t n p)=fun _=>0 := by
      funext X
      simp [primeShare]
    rw [eq]
    exact tendsto_const_nhds
  | @insert n S h ih =>
    apply zero_of_eventually_imp _
      (union_zero (accurate_density t n (good n (mem_insert_self ..)))
        (ih fun k hk => good k (mem_insert_of_mem hk)))
    apply Eventually.of_forall
    rintro p ⟨k,hk,hp⟩
    rcases mem_insert.mp hk with rfl|mem
    · exact Or.inl hp
    · exact Or.inr ⟨k,mem,hp⟩

/-- For 0 ≤ i ≤ N the numerator is k r^(N-i) and the first denominator
is r^i x. The same polynomial predicts every oriented count in this row. -/
def towerLaw (t k r N p : ℕ) : Prop :=
  ∀ x : ℕ, (k*r^N)*x=p+gap t → ∀ i≤N,
    (weight r x:ℤ)*orientedCount t (k*r^(N-i)) p (r^i*x) =
      (if p%3=1 then 0 else (threeBias x:ℤ))*(towerPolynomial r x).eval (i:ℤ)

private theorem predicted {t k r N p : ℕ} (hr : 0<r)
    (acc : ∀ j≤N, accurate t (k*r^j) p) : towerLaw t k r N p := by
  intro x edge i le
  have hx : x≠0 := by
    intro z
    have gp : 0<gap t := by unfold gap; positivity
    simp [z] at edge
    omega
  have e : (k*r^(N-i))*(r^i*x)=p+gap t := by
    calc (k*r^(N-i))*(r^i*x) = k*(r^(N-i)*r^i)*x := by ring
         _ = p+gap t := by rw [←pow_add,Nat.sub_add_cancel le,edge]
  rw [acc (N-i) (Nat.sub_le ..) _ e]
  by_cases c : p%3=1
  · simp [c]
  · simpa [c] using bias_polynomial hr.ne' hx i

/-- Fixed-length numerator towers obey the polynomial law away from
a set of prime inputs of relative density zero, at every fixed ternary gap. -/
theorem tower_density_zero (t k r N : ℕ) (hk : 2≤k) (hr : 0<r) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬towerLaw t k r N p)) atTop (𝓝 0) := by
  let S := (range (N+1)).image (fun j => k*r^j)
  have good (n : ℕ) (mem : n∈S) : 2≤n := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    exact hk.trans (Nat.le_mul_of_pos_right _ (pow_pos hr _))
  apply zero_of_eventually_imp _ (finite_failures t S good)
  apply Eventually.of_forall
  rintro p ⟨hp,bad⟩
  by_contra! well
  apply bad
  apply predicted hr
  intro j small
  exact well _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩) hp

/-- At gap three every prime above three obeys the full polynomial law. -/
theorem gap_three_tower {k r N p : ℕ} (hk : 2≤k) (hr : 0<r) (hp : p.Prime) (big : 3<p) :
    towerLaw 0 k r N p := by
  apply predicted hr
  intro j _ x edge
  exact accurate_of_marks hp (hk.trans (Nat.le_mul_of_pos_right _ (pow_pos hr _)))
    big edge (fun i hi => by omega)

/-- The d-th forward difference of the observed sign-normalized counts,
starting at position s in the numerator tower. -/
noncomputable def rowDifference (t k r N p x s d : ℕ) : ℤ :=
  ∑ i∈range (d+1), ((-1:ℤ)^(d-i)*(d.choose i)) *
    orientedCount t (k*r^(N-(s+i))) p (r^(s+i)*x)

private theorem weighted_difference {t k r N p x s d : ℕ}
    (law : towerLaw t k r N p) (edge : (k*r^N)*x=p+gap t) (en : s+d≤N) :
    (weight r x:ℤ)*rowDifference t k r N p x s d =
      (if p%3=1 then 0 else (threeBias x:ℤ)) *
        ((fwdDiff (1:ℤ))^[d] (towerPolynomial r x).eval) s := by
  rw [fwdDiff_iter_eq_sum_shift,rowDifference,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have small := mem_range.mp hi
  have eq := law x edge (s+i) (by omega)
  rw [mul_left_comm,eq]
  simp [mul_left_comm]

/-- Every higher-order finite difference of the observed discrepancies
vanishes once its order exceeds the number of distinct split primes. -/
theorem higher_difference_zero {t k r N p x s d : ℕ} (law : towerLaw t k r N p)
    (edge : (k*r^N)*x=p+gap t) (en : s+d≤N) (order : (splitSupport r).card<d) :
    rowDifference t k r N p x s d=0 := by
  have zero := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (by rwa [tower_degree] : (towerPolynomial r x).natDegree<d)
  have val := weighted_difference law edge en
  rw [zero,Pi.zero_apply,mul_zero] at val
  have pos : 0<weight r x := by
    rw [weight_eq]
    apply prod_pos
    intro q _
    split <;> omega
  exact (mul_eq_zero.mp val).resolve_left (by exact_mod_cast pos.ne')

/-- The first potentially nonzero difference is constant along the tower
and is determined by its leading coefficient. -/
theorem degree_difference {t k r N p x s d : ℕ} (law : towerLaw t k r N p)
    (edge : (k*r^N)*x=p+gap t) (en : s+d≤N) (dEq : d=(splitSupport r).card) :
    (weight r x:ℤ)*rowDifference t k r N p x s d =
      (if p%3=1 then 0 else (threeBias x:ℤ)) *
      ((towerPolynomial r x).leadingCoeff * (d.factorial:ℤ)) := by
  have exactDiff := (towerPolynomial r x).fwdDiff_iter_degree_eq_factorial
  rw [tower_degree,←dEq] at exactDiff
  rw [weighted_difference law edge en,exactDiff]
  rfl

#print axioms tower_degree
#print axioms bias_polynomial
#print axioms tower_density_zero
#print axioms gap_three_tower
#print axioms higher_difference_zero
#print axioms degree_difference

end ErdosStraus.PrimePositionBiasProgression
