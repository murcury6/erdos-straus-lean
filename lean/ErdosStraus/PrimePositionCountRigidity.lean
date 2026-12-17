import ErdosStraus.PrimePositionBiasBalance
import ErdosStraus.PrimePositionBiasCylinder

namespace ErdosStraus.PrimePositionCountRigidity

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionThreeExact PrimePositionOppositeBias PrimePositionThreePowerTower
open PrimePositionThreePowerDensity PrimePositionBiasGrowth PrimePositionBiasBalance
open scoped Topology Classical

/-- The two ordered count pairs at the same gap have zero determinant. -/
def proportional (k r p x : ℕ) : Prop :=
  typeICount k p (r*x) * typeIICount (r*k) p x =
    typeICount (r*k) p x * typeIICount k p (r*x)

private def localFactor (x q : ℕ) : ℕ := if q%3=2 then 2*x.factorization q+1 else 1

private theorem absent {x q : ℕ} (h : q∉x.primeFactors) : x.factorization q=0 := by
  simpa only [←Nat.support_factorization,Finsupp.notMem_support_iff] using h

/-- Multiplication preserves the inert part of the divisor count exactly
when the multiplier has no inert prime factor, even when it overlaps x. -/
theorem inert_part_eq_iff {r x : ℕ} (hr : r≠0) (hx : x≠0) :
    factorPart 3 2 (r*x)=factorPart 3 2 x ↔ ∀ q∈r.primeFactors,q%3≠2 := by
  let S := (r*x).primeFactors
  have u : S=r.primeFactors∪x.primeFactors := Nat.primeFactors_mul hr hx
  have sx : x.primeFactors⊆S := u ▸ subset_union_right
  have extend : factorPart 3 2 x=∏ q∈S,localFactor x q := by
    apply prod_subset sx
    intro q _ h
    simp [absent h]
  change (∏ q∈S,localFactor (r*x) q)=_ ↔ _
  rw [extend]
  constructor
  · intro eq q hq inert
    have v := (Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hr |>.mp
      (Nat.dvd_of_mem_primeFactors hq)
    apply (ne_of_lt (Finset.prod_lt_prod
      (fun i (_ : i∈S) => show 0<localFactor x i by unfold localFactor; split <;> omega)
      (fun i _ => show localFactor x i≤localFactor (r*x) i by
        simp only [localFactor,Nat.factorization_mul hr hx,Finsupp.add_apply]
        split <;> omega)
      ⟨q,u ▸ mem_union_left _ hq,by simp [localFactor,inert,Nat.factorization_mul hr hx]; omega⟩))
      eq.symm
  · intro h
    apply prod_congr rfl
    intro q _
    by_cases inert : q%3=2
    · have v := absent (fun mem => h q mem inert)
      simp [localFactor,inert,Nat.factorization_mul hr hx,v]
    · simp [localFactor,inert]

/-- A multiplier prime to three with no inert prime factor lies in class one. -/
theorem residue_of_no_inert {r : ℕ} (rc : r%3≠0) (h : ∀ q∈r.primeFactors,q%3≠2) :
    r%3=1 := by
  have nonzero : r≠0 := by omega
  have hq : ∀ q∈r.primeFactors,q%3=1 := by
    intro q mem
    have n2 := h q mem
    have n0 : q%3≠0 := fun z => rc (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.dvd_of_mod_eq_zero z) (Nat.dvd_of_mem_primeFactors mem)))
    omega
  have prod : (∏ q∈r.primeFactors,q^r.factorization q)%3=1 := by
    apply prod_induction _ (fun a : ℕ => a%3=1) _ (by decide)
    · intro q mem
      rw [Nat.pow_mod,hq q mem,one_pow]
      decide
    · intro a b ha hb
      rw [Nat.mul_mod,ha,hb]
  have expand : (∏ q∈r.primeFactors,q^r.factorization q)=r :=
    Nat.factorization_prod_pow_eq_self nonzero
  rwa [expand] at prod

private def oriented (k x : ℕ) : ℤ :=
  if k%3=1 then (factorPart 3 2 x:ℤ) else -(factorPart 3 2 x:ℤ)

private theorem signed_factor {t k p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : k*x=p+gap t) (H : Marks t x) (pc : p%3=2) :
    discrepancy k p x≠0 ∧ discrepancy k p x*oriented k x=(weightedCount k p x:ℤ) := by
  have b : 0<threeBias x := by apply prod_pos; intro q _; split <;> omega
  have eq := gap_discrepancy hp hk large edge H
  change (3:ℤ)^t*discrepancy k p x=_ at eq
  have absEq : |discrepancy k p x| * (factorPart 3 2 x:ℤ)=(weightedCount k p x:ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast relative_discrepancy_identity hp hk large edge H pc
  have powPos : (0:ℤ)<3^t := by positivity
  by_cases kc : k%3=1
  · simp [pc,kc] at eq
    have pos : 0<discrepancy k p x := pos_of_mul_pos_right (eq ▸ by exact_mod_cast b) powPos.le
    exact ⟨pos.ne',by simpa [oriented,kc,abs_of_pos pos] using absEq⟩
  · simp [pc,kc] at eq
    have neg : discrepancy k p x<0 := neg_of_mul_neg_right (eq ▸ by omega) powPos.le
    exact ⟨neg.ne,by simpa [oriented,kc,abs_of_neg neg] using absEq⟩

private theorem collinear_iff {k r p x : ℕ} :
    proportional k r p x ↔
      (weightedCount k p (r*x):ℤ)*discrepancy (r*k) p x =
        (weightedCount (r*k) p x:ℤ)*discrepancy k p (r*x) := by
  unfold proportional weightedCount discrepancy
  push_cast
  constructor
  · intro h
    zify at h
    linarith only [h]
  · intro h
    zify
    linarith only [h]

/-- At a common marked three-power gap on the nonsquare branch, the actual
Type I and Type II count pairs are proportional precisely when every prime
factor of the numerator multiplier avoids the residue 2 modulo 3. -/
theorem proportional_iff {t k r p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : (r*k)*x=p+gap t) (H : Marks t x) (H' : Marks t (r*x))
    (pc : p%3=2) : proportional k r p x ↔ ∀ q∈r.primeFactors,q%3≠2 := by
  have rc : r%3≠0 := by
    intro z
    have gd : 3∣gap t := by unfold gap; rw [pow_succ]; exact dvd_mul_left ..
    have lhs := Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero z) k) x)
    rw [edge,Nat.add_mod,Nat.mod_eq_zero_of_dvd gd,pc] at lhs
    contradiction
  have rp : 0<r := by omega
  have gp : 0<gap t := by unfold gap; positivity
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  have e' : k*(r*x)=p+gap t := by rw [←edge]; ring
  obtain ⟨n1,w1⟩ := signed_factor hp hk large e' H' pc
  obtain ⟨n2,w2⟩ := signed_factor hp (hk.trans (Nat.le_mul_of_pos_left k rp)) large edge H pc
  rw [collinear_iff,←w1,←w2]
  have cancel : discrepancy k p (r*x) * oriented k (r*x) * discrepancy (r*k) p x =
      discrepancy (r*k) p x * oriented (r*k) x * discrepancy k p (r*x) ↔
        oriented k (r*x)=oriented (r*k) x := by
    rw [show discrepancy k p (r*x) * oriented k (r*x) * discrepancy (r*k) p x =
      (discrepancy k p (r*x)*discrepancy (r*k) p x)*oriented k (r*x) by ring,
      show discrepancy (r*k) p x * oriented (r*k) x * discrepancy k p (r*x) =
      (discrepancy k p (r*x)*discrepancy (r*k) p x)*oriented (r*k) x by ring]
    simp [mul_ne_zero n1 n2]
  rw [cancel]
  constructor
  · intro eq
    apply (inert_part_eq_iff rp.ne' hx).mp
    have ab := congrArg Int.natAbs eq
    by_cases a : k%3=1 <;> by_cases b : (r*k)%3=1 <;> simpa [oriented,a,b] using ab
  · intro h
    have rc1 := residue_of_no_inert rc h
    have kc : (r*k)%3=k%3 := by rw [Nat.mul_mod,rc1,one_mul,Nat.mod_mod]
    simp [oriented,kc,(inert_part_eq_iff rp.ne' hx).mpr h]

/-- For gap three the criterion holds pointwise, without any factor witnesses. -/
theorem gap_three_proportional_iff {k r p x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (large : 3<p) (edge : (r*k)*x=p+3) (pc : p%3=2) :
    proportional k r p x ↔ ∀ q∈r.primeFactors,q%3≠2 :=
  proportional_iff (t:=0) hp hk large edge (fun _ h => by omega) (fun _ h => by omega) pc

/-- On the square branch both discrepancies vanish, so every multiplier
preserves the common ratio at a marked three-power gap. -/
theorem proportional_square {t k r p x : ℕ} (hp : p.Prime) (hk : 2≤k) (rp : 0<r)
    (large : gap t<p) (edge : (r*k)*x=p+gap t) (H : Marks t x) (H' : Marks t (r*x))
    (pc : p%3=1) : proportional k r p x := by
  have vanish {a y : ℕ} (ha : 2≤a) (e : a*y=p+gap t) (m : Marks t y) :
      discrepancy a p y=0 := by
    have v := gap_discrepancy hp ha large e m
    change (3:ℤ)^t*discrepancy a p y=_ at v
    simpa [pc] using v
  rw [collinear_iff,vanish hk (by rw [←edge]; ring) H',
    vanish (hk.trans (Nat.le_mul_of_pos_left k rp)) edge H]
  simp

/-- For every fixed power-of-three gap, the pointwise two-branch
classification fails only on a set of relative prime density zero. -/
theorem proportional_density_zero (t k r : ℕ) (hk : 2≤k) (rc : r%3≠0) :
    Tendsto (primeShare (fun p => p.Prime ∧ ∃ x : ℕ, (r*k)*x=p+gap t ∧
      ¬(proportional k r p x ↔ p%3=1 ∨ ∀ q∈r.primeFactors,q%3≠2))) atTop (𝓝 0) := by
  have rp : 0<r := by omega
  have gp : 0<gap t := by unfold gap; positivity
  apply zero_of_eventually_imp _
    (union_zero (missing_density_zero t (gap t) k gp) (missing_density_zero t (gap t) (r*k) gp))
  filter_upwards [eventually_gt_atTop (max (gap t) 3)] with p big
  rintro ⟨hp,x,edge,fail⟩
  by_contra! both
  obtain ⟨w1,w2⟩ := both
  have large : gap t<p := lt_of_le_of_lt (le_max_left ..) big
  have m := marks_of_witnesses (Nat.mul_pos rp (by omega : 0<k)) gp edge w2
  have e' : k*(r*x)=p+gap t := by rw [←edge]; ring
  have m' := marks_of_witnesses (by omega : 0<k) gp e' w1
  apply fail
  by_cases pc : p%3=1
  · simp [pc,proportional_square hp hk rp large edge m m' pc]
  · have p3 : p%3≠0 := by
      intro z
      have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    simpa [pc] using proportional_iff hp hk large edge m m' (by omega)

/-- The unconditional relative prime density of admissible positions with
different count ratios is either zero or exactly one half of the admissible
prime density, according to the prime factors of the numerator multiplier. -/
theorem nonproportional_density (t k r : ℕ) (hk : 2≤k) (kc : k%3≠0) (rc : r%3≠0) :
    Tendsto (primeShare (fun p => ∃ x : ℕ, (r*k)*x=p+gap t ∧ ¬proportional k r p x))
      atTop (𝓝 (if ∀ q∈r.primeFactors,q%3≠2 then 0 else 1/(2*((r*k).totient:ℝ)))) := by
  have bad := proportional_density_zero t k r hk rc
  by_cases split : ∀ q∈r.primeFactors,q%3≠2
  · rw [if_pos split]
    have no : Tendsto (primeShare (fun _ => False)) atTop (𝓝 0) := by
      have z : primeShare (fun _=>False)=fun _=>0 := by funext X; simp [primeShare]
      rw [z]
      exact tendsto_const_nhds
    apply transfer no bad
    intro p hp good
    simp only [iff_false]
    rintro ⟨x,edge,fail⟩
    exact good ⟨hp,x,edge,fun eq => fail (eq.mpr (Or.inr split))⟩
  · rw [if_neg split]
    have nz : (r*k)%3≠0 := by
      rw [Nat.mul_mod]
      rcases (show r%3=1 ∨ r%3=2 by omega) with a|a <;>
        rcases (show k%3=1 ∨ k%3=2 by omega) with b|b <;> simp [a,b]
    have raw := PrimePositionBiasCylinder.cylinder_density t (r*k) nz ∅ (empty_subset _) (fun _=>0)
    simp only [prod_empty,mul_one] at raw
    let E (p : ℕ) := p≤3 ∨ p.Prime ∧ ∃ x : ℕ, (r*k)*x=p+gap t ∧
      ¬(proportional k r p x ↔ p%3=1 ∨ ∀ q∈r.primeFactors,q%3≠2)
    have eZero : Tendsto (primeShare E) atTop (𝓝 0) := by
      apply zero_of_eventually_imp _ bad
      filter_upwards [eventually_gt_atTop 3] with p big
      exact fun h => h.resolve_left big.not_ge
    apply transfer raw eZero
    intro p hp good
    obtain ⟨big,law⟩ := not_or.mp good
    have pc : p%3≠0 := by
      intro z
      have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero z)
      omega
    have eq (x : ℕ) (edge : (r*k)*x=p+gap t) : proportional k r p x ↔ p%3=1 := by
      have v : proportional k r p x ↔ p%3=1 ∨ ∀ q∈r.primeFactors,q%3≠2 := by
        by_contra fail
        exact law ⟨hp,x,edge,fail⟩
      simpa only [split,or_false] using v
    simp only [PrimePositionBiasCylinder.cylinder,notMem_empty,IsEmpty.forall_iff,implies_true,
      and_true]
    constructor
    · rintro ⟨x,edge,fail⟩
      have n1 := mt (eq x edge).mpr fail
      exact ⟨by omega,x,edge⟩
    · rintro ⟨two,x,edge⟩
      exact ⟨x,edge,fun prop => by have := (eq x edge).mp prop; omega⟩

#print axioms inert_part_eq_iff
#print axioms residue_of_no_inert
#print axioms proportional_iff
#print axioms gap_three_proportional_iff
#print axioms proportional_square
#print axioms proportional_density_zero
#print axioms nonproportional_density

end ErdosStraus.PrimePositionCountRigidity
