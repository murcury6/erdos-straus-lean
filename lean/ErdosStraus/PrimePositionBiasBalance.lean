import ErdosStraus.PrimePositionBiasGrowth

namespace ErdosStraus.PrimePositionBiasBalance

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionThreeExact PrimePositionOppositeBias PrimePositionThreePowerTower
open PrimePositionThreePowerDensity PrimePositionBiasGrowth
open scoped Classical Topology

/-- Total of Type I and doubled Type II counts at an actual first denominator. -/
noncomputable def weightedCount (k p x : ℕ) := typeICount k p x + 2*typeIICount k p x

private theorem divisor_parts {x : ℕ} (hx : x≠0) (hx3 : ¬3∣x) :
    (x^2).divisors.card = threeBias x * factorPart 3 2 x := by
  rw [threeBias,factorPart,←prod_mul_distrib,Nat.card_divisors (pow_ne_zero 2 hx),
    Nat.primeFactors_pow _ (by decide)]
  apply prod_congr rfl
  intro q hq
  have hneq : q≠3 := by intro eq; exact hx3 (eq ▸ Nat.dvd_of_mem_primeFactors hq)
  have qr : q%3=1 ∨ q%3=2 := by
    by_contra! miss
    have dv := Nat.dvd_of_mod_eq_zero (show q%3=0 by omega)
    exact hneq (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp dv).resolve_left (by decide)).symm
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  rcases qr with a|a <;> simp [a]

private theorem bottom {x n : ℕ} (unit : n%3≠0) :
    fiber 3 x n = ((x^2).divisors.filter (fun d => d%3=3-n%3)).card := by
  unfold fiber
  congr 1
  ext d
  simp only [mem_filter,Nat.dvd_iff_mod_eq_zero]
  apply and_congr_right
  intro _
  rw [Nat.add_mod]
  omega

/-- At a marked power-of-three gap and p=2 modulo three, the two
disjoint divisor classes together account for the entire divisor count. -/
theorem weighted_count_identity {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : k*x=p+gap t) (H : Marks t x) (pc : p%3=2) :
    3^t*weightedCount k p x = (x^2).divisors.card := by
  have expon : gap t=3^t*3 := by simp [gap,pow_succ]
  have size : 3≤gap t := by
    have positive : 0<(3:ℕ)^t := by positivity
    omega
  have dg : 3∣gap t := expon ▸ dvd_mul_left ..
  have prod : k%3*(x%3)%3=2 := by
    rw [←Nat.mul_mod,edge,Nat.add_mod,Nat.mod_eq_zero_of_dvd dg,pc]
  have xn : x%3≠0 := by intro z; simp [z] at prod
  have xn' : (p*x)%3≠0 := by
    rw [Nat.mul_mod,pc]
    rcases (show x%3=1 ∨ x%3=2 by omega) with a|a <;> rw [a] <;> decide
  have hz : x≠0 := by intro z; simp [z] at xn
  have h3 : ¬3∣x := fun d => xn (Nat.mod_eq_zero_of_dvd d)
  have ci := exact_fiber H xn'
  have cii := exact_fiber H xn
  have one : typeICount k p x=fiber (gap t) x (p*x) := typeI_exact hp hk (by omega) large edge
  have both : 2*typeIICount k p x=fiber (gap t) x x := by
    simpa [show ¬gap t∣2 by intro d; have := Nat.le_of_dvd (by decide : 0<2) d; omega]
      using typeII_exact hp hk (by omega) large edge
  rw [weightedCount,mul_add,one,both,ci,cii,bottom xn',bottom xn,Nat.mul_mod,pc]
  have sum := (square_residue_counts hz h3).2
  rcases (show x%3=1 ∨ x%3=2 by omega) with a|a <;> norm_num [a] <;> omega

private theorem scaled_abs {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : k*x=p+gap t) (H : Marks t x) (pc : p%3=2) :
    3^t*(discrepancy k p x).natAbs = threeBias x := by
  have mag := gap_discrepancy hp hk large edge H
  by_cases kc : k%3=1 <;> simpa [discrepancy,pc,kc,Int.natAbs_mul] using congrArg Int.natAbs mag

/-- The reciprocal of the normalized nonzero discrepancy is exactly the
product of 2v_q(x)+1 over q=2 modulo three dividing the first denominator. -/
theorem relative_discrepancy_identity {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : k*x=p+gap t) (H : Marks t x) (pc : p%3=2) :
    (discrepancy k p x).natAbs * factorPart 3 2 x = weightedCount k p x := by
  have dg : 3∣gap t := by unfold gap; rw [pow_succ]; exact dvd_mul_left ..
  have per : (p+gap t)%3=2 := by rw [Nat.add_mod,pc,Nat.mod_eq_zero_of_dvd dg]
  have hx3 : ¬3∣x := fun d => by
    have zz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right d k)
    rw [edge,per] at zz
    contradiction
  have hz : x≠0 := by intro z; simp [z] at hx3
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^t)
  rw [←mul_assoc,scaled_abs hp hk large edge H pc,←divisor_parts hz hx3,
    weighted_count_identity hp hk large edge H pc]

/-- The absolute discrepancy is at least a logarithmic power while its
share of the weighted count is bounded above by an inverse logarithmic power. -/
def bounds (k p x : ℕ) (a b : ℝ) : Prop :=
  (Real.log p)^a ≤ ((discrepancy k p x).natAbs:ℝ) ∧
  ((discrepancy k p x).natAbs:ℝ)*(Real.log p)^b ≤ weightedCount k p x

/-- The absolute imbalance counts the exact common divisor of the two
completion counts, uniformly over all marked three-power gaps. -/
theorem discrepancy_gcd {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : k*x=p+gap t) (H : Marks t x) (pc : p%3=2) :
    (typeICount k p x).gcd (typeIICount k p x) = (discrepancy k p x).natAbs := by
  let a := typeICount k p x
  let b := typeIICount k p x
  let g := (discrepancy k p x).natAbs
  have oddBias : Odd (threeBias x) := by
    unfold threeBias
    apply Finset.prod_induction _ (Odd : ℕ → Prop) (fun _ _ ha hb => Odd.mul ha hb) odd_one
    intro q _
    split
    · exact ⟨x.factorization q,rfl⟩
    · exact odd_one
  have oddG : Odd g := Odd.of_dvd_nat oddBias
    ⟨3^t,by simpa only [mul_comm] using (scaled_abs hp hk large edge H pc).symm⟩
  have sum : g∣a+2*b := ⟨_,(relative_discrepancy_identity hp hk large edge H pc).symm⟩
  have plus : (g:ℤ)∣(a:ℤ)+2*b := by exact_mod_cast sum
  have minus : (g:ℤ)∣2*(b:ℤ)-a := Int.natAbs_dvd.mpr dvd_rfl
  have twice : g∣2*a := by
    have eq : ((a:ℤ)+2*b)-(2*b-a)=2*a := by ring
    exact_mod_cast (eq ▸ dvd_sub plus minus)
  have four : g∣(2^2)*b := by
    have eq : ((a:ℤ)+2*b)+(2*b-a)=2^2*b := by ring
    exact_mod_cast (eq ▸ dvd_add plus minus)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (oddG.coprime_two_right.dvd_of_dvd_mul_left twice)
    ((oddG.coprime_two_right.pow_right 2).dvd_of_dvd_mul_left four))
  have da : ((a.gcd b:ℕ):ℤ)∣(a:ℤ) := by exact_mod_cast Nat.gcd_dvd_left a b
  have db : ((a.gcd b:ℕ):ℤ)∣(b:ℤ) := by exact_mod_cast Nat.gcd_dvd_right a b
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_sub (dvd_mul_of_dvd_right db 2) da))

/-- For every fixed three-power gap and numerator, all but a set of
relative prime density zero obey both bounds on the nonsquare branch. -/
theorem prime_balance (t k : ℕ) (hk : 2≤k) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ Tendsto (primeShare (fun p => p%3=2 ∧
      ∃ x : ℕ, k*x=p+gap t ∧ ¬bounds k p x a b)) atTop (𝓝 0) := by
  have gp : 0<gap t := by unfold gap; positivity
  obtain ⟨a,ap,split⟩ := factor_part_density k (gap t) 3 1 t (by omega) gp
    (by decide) (by decide) (by decide)
  obtain ⟨b,bp,inert⟩ := factor_part_density k (gap t) 3 2 0 (by omega) gp
    (by decide) (by decide) (by decide)
  let E (p : ℕ) := p.Prime ∧ p%3=2 ∧ ∃ x : ℕ, k*x=p+gap t ∧ ¬bounds k p x a b
  have main : Tendsto (primeShare E) atTop (𝓝 0) := by
    apply zero_of_eventually_imp _ (union_zero (missing_density_zero t (gap t) k gp) (union_zero split inert))
    filter_upwards [eventually_gt_atTop (gap t)] with p large
    rintro ⟨hp,pc,x,edge,fail⟩
    by_contra! ok
    obtain ⟨marks,left,right⟩ := ok
    have H := marks_of_witnesses (by omega : 0<k) gp edge marks
    have S : (3:ℝ)^t*(Real.log p)^a ≤ threeBias x := left x edge
    have R : (Real.log p)^b ≤ factorPart 3 2 x := by simpa using right x edge
    have mag : (3:ℝ)^t*((discrepancy k p x).natAbs:ℝ)=threeBias x := by
      exact_mod_cast scaled_abs hp hk large edge H pc
    have ratio : ((discrepancy k p x).natAbs:ℝ)*factorPart 3 2 x = weightedCount k p x := by
      exact_mod_cast relative_discrepancy_identity hp hk large edge H pc
    apply fail
    rw [←mag] at S
    exact ⟨le_of_mul_le_mul_left S (by positivity),
      (mul_le_mul_of_nonneg_left R (by positivity)).trans_eq ratio⟩
  refine ⟨a,b,ap,bp,?_⟩
  apply main.congr
  intro X
  unfold primeShare
  apply congrArg (fun c : ℕ => (c:ℝ)/(((range X).filter Nat.Prime).card:ℝ))
  apply congrArg Set.ncard
  ext p
  simp [E,and_assoc,and_left_comm,and_comm]

/-- At both first denominators of the opposite-sign pair, the imbalance
grows but its normalized magnitude tends to zero at a logarithmic rate.
These simultaneous bounds retain the full one-eighth density. -/
theorem balanced_opposite_eighth (t : ℕ) :
    ∃ e a b c d : ℝ, 0<e ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      Tendsto (primeShare (fun p => paired t e p ∧
        let x := (p+gap t)/8
        bounds 4 p (2*x) a b ∧ bounds 8 p x c d)) atTop (𝓝 (1/8)) := by
  obtain ⟨e,ep,base⟩ := opposite_eighth t
  obtain ⟨a,b,ap,bp,left⟩ := prime_balance t 4 (by decide)
  obtain ⟨c,d,cp,dp,right⟩ := prime_balance t 8 (by decide)
  refine ⟨e,a,b,c,d,ep,ap,bp,cp,dp,transfer base (union_zero left right) ?_⟩
  intro p hp good
  obtain ⟨l,r⟩ := not_or.mp good
  refine ⟨And.left,fun full => ⟨full,?_⟩⟩
  let x := (p+gap t)/8
  have edge : 8*x=p+gap t := Nat.mul_div_cancel' full.2.1
  exact ⟨by by_contra bad; exact l ⟨full.1,2*x,by omega,bad⟩,
    by by_contra bad; exact r ⟨full.1,x,edge,bad⟩⟩

#print axioms weighted_count_identity
#print axioms relative_discrepancy_identity
#print axioms discrepancy_gcd
#print axioms prime_balance
#print axioms balanced_opposite_eighth

end ErdosStraus.PrimePositionBiasBalance
