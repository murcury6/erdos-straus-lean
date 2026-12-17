import ErdosStraus.PrimePositionInverseDensity

namespace ErdosStraus.PrimePositionSampleSharpness

open Finset Polynomial Filter PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionBiasCylinder PrimePositionBiasTransfer PrimePositionBiasProgression
open PrimePositionRowSamples PrimePositionRowInverse PrimePositionInverseDensity
open PrimePositionThreePowerTower
open scoped Topology Classical

-- 4459 = 7^3 * 13.
private theorem factors : (4459:ℕ).primeFactors = {7,13} := by
  change (7^3*13:ℕ).primeFactors=_
  rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_prime_pow (by decide) (by decide)]
  simp [show Nat.Prime 13 by decide]
  decide
private theorem support : splitSupport 4459 = {7,13} := by rw [splitSupport,factors]; decide
private theorem v7 : (4459:ℕ).factorization 7 = 3 := by
  change (7^3*13:ℕ).factorization 7=_
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.factorization_pow_self (by decide),Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7∣13)]
private theorem v13 : (4459:ℕ).factorization 13 = 1 := by
  change (7^3*13:ℕ).factorization 13=_
  rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13∣7^3),(show Nat.Prime 13 by decide).factorization_self]

/-- The two families giving a first ratio of 9 for this multiplier. -/
theorem first_ratio_iff (x : ℕ) :
    (towerPolynomial 4459 x).eval 1=9*(weight 4459 x:ℤ) ↔
    (x.factorization 7=1 ∧ x.factorization 13=0) ∨
    (x.factorization 7=0 ∧ x.factorization 13=3) := by
  have ev : (towerPolynomial 4459 x).eval 1 =
      (2*(x.factorization 7:ℤ)+7)*(2*(x.factorization 13:ℤ)+3) := by
    rw [towerPolynomial,eval_prod,support]
    simp only [Finset.prod_insert (by decide : (7:ℕ)∉{13}),prod_singleton]
    change (C (2*((4459:ℕ).factorization 7:ℤ))*X+C (2*(x.factorization 7:ℤ)+1)).eval 1 *
      (C (2*((4459:ℕ).factorization 13:ℤ))*X+C (2*(x.factorization 13:ℤ)+1)).eval 1 = _
    simp [v7,v13]
    ring
  have w : (weight 4459 x:ℤ)=(2*(x.factorization 7:ℤ)+1)*(2*(x.factorization 13:ℤ)+1) := by
    simp [weight_eq,factors,show (7:ℕ)%3=1 by decide]
  rw [ev,w]
  constructor
  · intro eq
    have cross : 0≤(x.factorization 7:ℤ)*x.factorization 13 := by positivity
    have key : 8*((x.factorization 7:ℤ)*x.factorization 13)+3*x.factorization 7+x.factorization 13=3 := by
      linarith only [eq]
    have cases : x.factorization 7=0 ∨ x.factorization 7=1 := by omega
    rcases cases with h|h <;> simp [h] at key ⊢ <;> omega
  · rintro (⟨a,b⟩|⟨a,b⟩) <;> norm_num [a,b]

def misleading (t N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*4459^N)*x=p+gap t ∧
  rowEntry 4459 N p x 1=9*rowEntry 4459 N p x 0 ∧
  rowEntry 4459 N p x 2≠25*rowEntry 4459 N p x 0

private def vals (q : ℕ) := if q=13 then 3 else 0

private theorem is_misleading {t N p : ℕ} (en : 2≤N) (law : towerLaw t 4 4459 N p) :
    misleading t N p ↔ cylinder t (4*4459^N) (splitSupport 4459) vals p := by
  have card : (splitSupport 4459).card=2 := by rw [support]; decide
  have alignedPair (x : ℕ) : (∀ q∈splitSupport 4459,
      (4459:ℕ).factorization q=2*x.factorization q+1) ↔
      x.factorization 7=1 ∧ x.factorization 13=0 := by
    rw [support]
    simp [v7,v13]
  have badPair (x : ℕ) : (∀ q∈splitSupport 4459,x.factorization q=vals q) ↔
      x.factorization 7=0 ∧ x.factorization 13=3 := by simp [support,vals]
  have get {x : ℕ} (pc : p%3=2) (edge : (4*4459^N)*x=p+gap t) := 
    (observed_ratio (by decide : 4459%3=1) pc edge law).2
  constructor
  · rintro ⟨pc,x,edge,one,two⟩
    have a := (get pc edge 1 (by omega) _).mp one
    rcases (first_ratio_iff x).mp a with h|h
    · have cal := (alignedPair x).mpr h
      have eq := (PrimePositionRowRigidity.two_sample_iff 4459 x).mpr cal
      exact (two ((get pc edge 2 en _).mpr (by simpa [card] using eq.2))).elim
    · exact ⟨pc,x,edge,(badPair x).mpr h⟩
  · rintro ⟨pc,x,edge,h⟩
    have val := (badPair x).mp h
    have eq := (first_ratio_iff x).mpr (Or.inr val)
    refine ⟨pc,x,edge,(get pc edge 1 (by omega) _).mpr eq,?_⟩
    intro second
    have eq2 := (get pc edge 2 en _).mp second
    have cal := (PrimePositionRowRigidity.two_sample_iff 4459 x).mp
      ⟨by simpa [card] using eq,by simpa [card] using eq2⟩
    have ok := (alignedPair x).mp cal
    omega

/-- At every row length the primes on which one test gives a false positive
have this exact, strictly positive relative density. -/
theorem misleading_density (t N : ℕ) (en : 2≤N) :
    Tendsto (primeShare (misleading t N)) atTop (𝓝 (1/(4*(4459:ℝ)^N*13^3))) := by
  have split : ∀ q∈(4459:ℕ).primeFactors,q%3=1 := by simp [factors]
  have sub : splitSupport 4459 ⊆ (4*4459^N).primeFactors := by
    rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ (by decide : 4459≠0)),
      Nat.primeFactors_pow _ (by omega : N≠0)]
    exact fun q h => mem_union_right _ (mem_filter.mp h).1
  have dist := cylinder_density t (4*4459^N) (by rw [class_four (by decide : 4459%3=1)]; decide) _ sub vals
  rw [cylinder_mass (by decide : 4459%3=1) (by omega) split] at dist
  have product : (∏ q∈splitSupport 4459,(q:ℝ)^vals q)=13^3 := by norm_num [support,vals]
  rw [product] at dist
  exact transfer dist (tower_density_zero t 4 4459 N (by decide) (by decide))
    (fun p hp good => is_misleading en (by by_contra bad; exact good ⟨hp,bad⟩))

#print axioms first_ratio_iff
#print axioms misleading_density

end ErdosStraus.PrimePositionSampleSharpness
