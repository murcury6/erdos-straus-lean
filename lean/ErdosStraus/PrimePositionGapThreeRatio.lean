import ErdosStraus.PrimePositionRatioLaw

namespace ErdosStraus.PrimePositionGapThreeRatio

open Finset PrimePositionBiasTransfer PrimePositionRatioBase PrimePositionRatioLaw
open PrimePositionThreePowerTower PrimePositionThreeExact PrimePositionOppositeBias

/-- At the first ternary gap no generating factors need to be found.
The split-prime transfer therefore holds at every prime above three. -/
theorem gap_three_split {p q k : ℕ} (hp : p.Prime) (large : 3<p) (hk : 2≤k)
    (kc : k%3=1) (hq : q.Prime) (qc : q%3=1) : splitLaw 0 k q p := by
  intro x edge pc
  have hx : x≠0 := by intro z; simp [z,gap] at edge
  have marks (y : ℕ) : Marks 0 y := by intro i hi; omega
  have rk := hk.trans (Nat.le_mul_of_pos_left k hq.pos)
  have ec : k*(q*x)=p+gap 0 := by rw [←edge]; ring
  have active (a y : ℕ) (ha : 2≤a) (ac : a%3=1) (eq : a*y=p+gap 0) :
      discrepancy a p y=(threeBias y:ℤ) := by
    simpa [discrepancy,pc,ac] using gap_discrepancy (t:=0) hp ha large eq (marks y)
  rw [active k (q*x) hk kc ec,
    active (q*k) x rk (by simp [Nat.mul_mod q k 3,qc,kc]) edge]
  have pos : 0<threeBias x := by apply prod_pos; intro r _; split <;> omega
  refine ⟨by exact_mod_cast pos,?_⟩
  have h := bias_product_transfer hq.ne_zero hx
  simp only [weight_split_prime hq qc,Nat.factorization_mul hq.ne_zero hx,Finsupp.add_apply,
    hq.factorization_self] at h
  have hz : (2*(x.factorization q:ℤ)+1)*(threeBias (q*x):ℤ) =
      (2*(1+(x.factorization q:ℤ))+1)*(threeBias x:ℤ) := by exact_mod_cast h
  convert hz using 1 <;> ring

/-- The exact gap-three ratio at a prime can be read from a pair of
divisibility tests, with no exceptional set of primes. -/
theorem gap_three_ratio_iff {p q e : ℕ} (hp : p.Prime) (large : 3<p)
    (hq : q.Prime) (qc : q%3=1) :
    RatioAt 0 q e p ↔ p%3=2 ∧ 4∣p+3 ∧ q^(e+1)∣p+3 ∧ ¬q^(e+2)∣p+3 := by
  rw [ratio_iff hq qc (gap_three_split hp large (by decide) (by decide) hq qc)]
  simp [Base,gap,PrimePositionCRTProduct.Exact,and_assoc]

#print axioms gap_three_split
#print axioms gap_three_ratio_iff

end ErdosStraus.PrimePositionGapThreeRatio
