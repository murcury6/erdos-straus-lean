import ErdosStraus.PrimePositionOppositeBias

namespace ErdosStraus.PrimePositionBiasTransfer

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionThreeExact PrimePositionThreePowerDensity PrimePositionThreePowerTower
open PrimePositionOppositeBias
open scoped Topology Classical

private def localBias (x q : ℕ) := if q%3=1 then 2*x.factorization q+1 else 1

/-- The portion of the cubic bias supported on the primes dividing r. -/
def weight (r x : ℕ) : ℕ := ∏ q ∈ r.primeFactors, localBias x q

theorem weight_eq (r x : ℕ) : weight r x =
    ∏ q∈r.primeFactors, if q%3=1 then 2*x.factorization q+1 else 1 := rfl

private theorem absent (x q : ℕ) (h : q∉x.primeFactors) : x.factorization q=0 := by
  simpa only [←Nat.support_factorization,Finsupp.notMem_support_iff] using h

/-- Multiplication by r changes only local factors at the split primes
dividing r, even when these primes already divide the first denominator. -/
theorem bias_product_transfer {r x : ℕ} (hr : r≠0) (hx : x≠0) :
    weight r x * threeBias (r*x) = weight r (r*x) * threeBias x := by
  let S := (r*x).primeFactors
  have u : S = r.primeFactors ∪ x.primeFactors := Nat.primeFactors_mul hr hx
  have sr : r.primeFactors ⊆ S := u ▸ subset_union_left
  have sx : x.primeFactors ⊆ S := u ▸ subset_union_right
  have extend : threeBias x=∏ q∈S,localBias x q := by
    apply prod_subset sx
    intro q _ h
    simp [absent x q h]
  have same : ∏ q∈S\r.primeFactors,localBias (r*x) q =
      ∏ q∈S\r.primeFactors,localBias x q := by
    apply prod_congr rfl
    intro q h
    simp [localBias,Nat.factorization_mul hr hx,Finsupp.add_apply,absent r q (mem_sdiff.mp h).2]
  change weight r x * (∏ q∈S,localBias (r*x) q) = weight r (r*x) * threeBias x
  rw [extend,←prod_sdiff (f:=localBias x) sr,←prod_sdiff (f:=localBias (r*x)) sr,same]
  unfold weight
  ring

/-- The factor supported on q for a prime q congruent to one modulo three. -/
theorem weight_split_prime {q x : ℕ} (hq : q.Prime) (qc : q%3=1) :
    weight q x = 2*x.factorization q+1 := by simp [weight,localBias,hq,qc]

private def sign (r : ℕ) : ℤ := if r%3=1 then 1 else -1

private theorem sign_relation {k r : ℕ} (kc : k%3≠0) (rc : r%3≠0) :
    sign k = sign r * sign (r*k) := by
  rcases (show r%3=1 ∨ r%3=2 by omega) with hr|hr <;>
    rcases (show k%3=1 ∨ k%3=2 by omega) with hk|hk <;>
    norm_num [sign,Nat.mul_mod r k 3,hr,hk]

private def base (t k p : ℕ) : Prop := ∀ x : ℕ, k*x=p+gap t →
  (3:ℤ)^t*discrepancy k p x = (if p%3=1 then 0 else 1)*sign k*(threeBias x:ℤ)

private theorem base_density (t k : ℕ) (hk : 2≤k) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬base t k p)) atTop (𝓝 0) := by
  apply zero_of_eventually_imp _ (prime_discrepancy t k hk)
  filter_upwards [eventually_gt_atTop (gap t)] with p big
  rintro ⟨hp,no⟩
  by_contra! good
  apply no
  intro x edge
  have val := good hp x big edge
  by_cases pc : p%3=1 <;> by_cases kc : k%3=1 <;>
    simpa [discrepancy,sign,pc,kc] using val

/-- Signed discrepancy transfer at a common gap across any two numerators
k and rk coprime to three. The Euler factors in the equation are integers. -/
def transferLaw (t k r p : ℕ) : Prop := ∀ x : ℕ, (r*k)*x=p+gap t →
  (weight r x:ℤ)*discrepancy k p (r*x) =
    (if r%3=1 then (weight r (r*x):ℤ) else -(weight r (r*x):ℤ))*discrepancy (r*k) p x

/-- The transfer equation holds outside a set of relative prime density zero. -/
theorem transfer_density_zero (t k r : ℕ) (hk : 2≤k) (kc : k%3≠0) (rc : r%3≠0) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬transferLaw t k r p)) atTop (𝓝 0) := by
  have rp : 0<r := by omega
  have rk := hk.trans (Nat.le_mul_of_pos_left k rp)
  apply zero_of_eventually_imp _ (union_zero (base_density t k hk) (base_density t (r*k) rk))
  apply Eventually.of_forall
  rintro p ⟨pr,bad⟩
  by_contra! both
  obtain ⟨ak,ark⟩ := both
  apply bad
  intro x edge
  have hx : x≠0 := by
    intro eq
    have gp : 0<gap t := by unfold gap; positivity
    simp [eq] at edge
    omega
  have a' := ak pr (r*x) (by rw [←edge]; ring)
  have b := ark pr x edge
  have localEq : (weight r x:ℤ)*threeBias (r*x)=(weight r (r*x):ℤ)*threeBias x := by
    exact_mod_cast bias_product_transfer rp.ne' hx
  have ep : (if r%3=1 then (weight r (r*x):ℤ) else -(weight r (r*x):ℤ)) =
      sign r * (weight r (r*x):ℤ) := by by_cases h : r%3=1 <;> simp [sign,h]
  rw [ep]
  apply mul_left_cancel₀ (show (3:ℤ)^t≠0 by positivity)
  calc
    (3:ℤ)^t * (_ * _) = (weight r x:ℤ) * ((3:ℤ)^t * discrepancy k p (r*x)) := by ring
    _ = ((if p%3=1 then 0 else 1) * sign k) * ((weight r x:ℤ)*threeBias (r*x)) := by rw [a']; ring
    _ = ((if p%3=1 then 0 else 1) * (sign r*sign (r*k))) *
        ((weight r (r*x):ℤ)*threeBias x) := by rw [localEq,sign_relation kc rc]
    _ = (sign r * (weight r (r*x):ℤ)) * ((3:ℤ)^t*discrepancy (r*k) p x) := by rw [b]; ring
    _ = _ := by ring

/-- On the nonsquare branch, multiplication of the numerator by a split
prime q gives a positive discrepancy ratio (2v+3)/(2v+1), v=v_q(x). -/
def splitLaw (t k q p : ℕ) : Prop := ∀ x : ℕ, (q*k)*x=p+gap t → p%3=2 →
  0 < discrepancy (q*k) p x ∧
  (2*(x.factorization q:ℤ)+1)*discrepancy k p (q*x) =
    (2*(x.factorization q:ℤ)+3)*discrepancy (q*k) p x

theorem split_prime_density_zero (t k q : ℕ) (hk : 2≤k) (kc : k%3=1)
    (hq : q.Prime) (qc : q%3=1) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬splitLaw t k q p)) atTop (𝓝 0) := by
  have rk := hk.trans (Nat.le_mul_of_pos_left k hq.pos)
  apply zero_of_eventually_imp _
    (union_zero (transfer_density_zero t k q hk (by omega) (by omega)) (base_density t (q*k) rk))
  apply Eventually.of_forall
  rintro p ⟨pr,bad⟩
  by_contra! both
  obtain ⟨law,high⟩ := both
  apply bad
  intro x edge pc
  have hx : x≠0 := by
    intro eq
    have gp : 0<gap t := by unfold gap; positivity
    simp [eq] at edge
    omega
  have positive : 0<threeBias x := by apply prod_pos; intro q' _; split <;> omega
  have sg : sign (q*k)=1 := by norm_num [sign,Nat.mul_mod q k 3,qc,kc]
  have eq := high pr x edge
  simp [pc,sg] at eq
  constructor
  · by_contra! no
    have no' := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)≤3^t by positivity) no
    omega
  · have res := law pr x edge
    simp only [qc,if_true,weight_split_prime hq qc,Nat.factorization_mul hq.ne_zero hx,
      Finsupp.add_apply,hq.factorization_self,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat] at res
    convert res using 1; ring

/-- On the nonsquare branch the signed formula has a strictly positive
Euler product in absolute value. -/
theorem nonzero_density_zero (t k : ℕ) (hk : 2≤k) :
    Tendsto (primeShare (fun p => p.Prime ∧ p%3=2 ∧ ∃ x : ℕ, k*x=p+gap t ∧
      discrepancy k p x=0)) atTop (𝓝 0) := by
  apply zero_of_eventually_imp _ (base_density t k hk)
  apply Eventually.of_forall
  rintro p ⟨pr,pc,x,edge,z⟩
  refine ⟨pr,fun b => ?_⟩
  have val := b x edge
  have bp : 0<threeBias x := by apply prod_pos; intro q _; split <;> omega
  rcases eq_or_ne (k%3) 1 with ck|ck <;> simp [z,pc,sign,ck] at val <;> omega

#print axioms bias_product_transfer
#print axioms weight_split_prime
#print axioms weight_eq
#print axioms nonzero_density_zero
#print axioms transfer_density_zero
#print axioms split_prime_density_zero

end ErdosStraus.PrimePositionBiasTransfer
