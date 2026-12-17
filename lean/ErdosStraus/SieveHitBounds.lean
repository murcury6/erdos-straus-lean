import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ErdosStraus.SieveHitBounds

/-- Average a uniform upper sieve over all subsets of the available primes.
Each parameter with j hits survives a fraction 2^(-j) of these sieves. -/
theorem thinning_bound {α β : Type*} [DecidableEq β] (I : Finset α) (P : Finset β)
    (hit : α → Finset β) (loss : β → ℝ) (M : ℝ)
    (hsieve : ∀ S ⊆ P, ((I.filter fun x => ∀ p ∈ S, p ∉ hit x).card : ℝ) ≤
      M * ∏ p ∈ S, (1-loss p)) :
    ∑ x ∈ I, (1/2 : ℝ)^(P.filter fun p => p ∈ hit x).card ≤
      M * ∏ p ∈ P, (1-loss p/2) := by
  classical
  let u (x : α) (p : β) : ℝ := if p ∉ hit x then 1 else 0
  have hcount (x : α) :
      ∏ p ∈ P, ((1+u x p)/2) = (1/2 : ℝ)^(P.filter fun p => p ∈ hit x).card := by
    have hw (p : β) : (1+u x p)/2 = if p ∈ hit x then 1/2 else 1 := by
      by_cases h : p ∈ hit x <;> norm_num [u,h]
    simp_rw [hw]
    rw [Finset.prod_ite]
    simp
  have hsum : ∑ x ∈ I, ∏ p ∈ P, (1+u x p) ≤ M*∏ p ∈ P, (1+(1-loss p)) := by
    simp_rw [Finset.prod_one_add]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    simpa only [u,Finset.prod_boole,Finset.sum_boole] using hsieve S (Finset.mem_powerset.mp hS)
  have hpos : (0 : ℝ) < 2^P.card := by positivity
  calc
    _ = (∑ x ∈ I, ∏ p ∈ P, (1+u x p))/(2:ℝ)^P.card := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [← hcount,Finset.prod_div_distrib,Finset.prod_const]
    _ ≤ (M*∏ p ∈ P, (1+(1-loss p)))/(2:ℝ)^P.card := div_le_div_of_nonneg_right hsum hpos.le
    _ = M * ∏ p ∈ P, (1-loss p/2) := by
      rw [mul_div_assoc,← Finset.prod_const,← Finset.prod_div_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p _
      ring

/-- Turn the average of 2^(-J) into a bound on the count of parameters
with at most L hits. No independence assumptions on J are needed. -/
theorem count_few_hits {α : Type*} (I : Finset α) (J : α → ℕ) (L : ℕ) :
    ((I.filter fun x => J x ≤ L).card : ℝ) ≤
      (2:ℝ)^L * ∑ x ∈ I, (1/2 : ℝ)^(J x) := by
  classical
  let S := I.filter fun x => J x ≤ L
  have hsum : (S.card : ℝ)*(1/2 : ℝ)^L ≤ ∑ x ∈ I, (1/2 : ℝ)^(J x) := by
    calc
      _ = ∑ _x ∈ S, (1/2 : ℝ)^L := by simp
      _ ≤ ∑ x ∈ S, (1/2 : ℝ)^(J x) := by
        apply Finset.sum_le_sum
        intro x hx
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x ∈ I, (1/2 : ℝ)^(J x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
  change (S.card : ℝ) ≤ _
  calc
    _ = (2:ℝ)^L * ((S.card : ℝ)*(1/2:ℝ)^L) := by
      rw [mul_comm _ ((S.card:ℝ)*_),mul_assoc,← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- At least one shift contributes more than L hits if the total does. -/
theorem some_shift_has_many_hits {β : Type*} (B : Finset β) (J : β → ℕ) (L : ℕ)
    (h : B.card*L < ∑ b ∈ B, J b) : ∃ b ∈ B, L < J b := by
  by_contra! hh
  have he : ∑ b ∈ B, J b ≤ ∑ _b ∈ B, L := Finset.sum_le_sum hh
  exact (not_le_of_gt h) (by simpa using he)

#print axioms thinning_bound
#print axioms count_few_hits

end ErdosStraus.SieveHitBounds
