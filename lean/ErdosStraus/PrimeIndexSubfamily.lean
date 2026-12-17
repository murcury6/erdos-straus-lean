import ErdosStraus.LogarithmicSubfamilies
import Mathlib.Data.Nat.Choose.Factorization

namespace ErdosStraus.BinomialShift

open Finset Filter

/-- An elementary Chebyshev lower bound for the number of prime indices,
obtained by factoring a central binomial coefficient. -/
theorem prime_index_count_lower (X : ℕ) (hX : 10≤X) :
    (Real.log 2/4)*X/Real.log X ≤ (Set.ncard {j : ℕ | j<X ∧ j.Prime} : ℝ) := by
  let n := (X-1)/2
  have hn : 4≤n := by dsimp [n]; omega
  have hnX : 2*n<X := by dsimp [n]; omega
  have hXn : X≤4*n := by dsimp [n]; omega
  have hlow : 2^n ≤ n.centralBinom := by
    have hpow : n*2^n ≤ 4^n := by
      rw [show (4:ℕ)=2*2 by decide,mul_pow]
      exact Nat.mul_le_mul_right _ n.lt_two_pow_self.le
    exact Nat.le_of_mul_le_mul_left (hpow.trans (Nat.four_pow_lt_mul_centralBinom n hn).le)
      (by omega)
  let P := (range X).filter Nat.Prime
  have hsub : n.centralBinom.primeFactors ⊆ P := by
    intro p hp
    have hm : p ∈ n.centralBinom.factorization.support := hp
    have hpn := Nat.le_two_mul_of_factorization_centralBinom_pos
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm))
    exact mem_filter.mpr ⟨mem_range.mpr (hpn.trans_lt hnX),Nat.prime_of_mem_primeFactors hp⟩
  have hu : n.centralBinom ≤ X^P.card := calc
    _ = ∏ p ∈ n.centralBinom.primeFactors,p^n.centralBinom.factorization p :=
      (Nat.factorization_prod_pow_eq_self (Nat.centralBinom_ne_zero n)).symm
    _ ≤ ∏ _p ∈ n.centralBinom.primeFactors,X := by
      apply prod_le_prod' (fun p _ => ?_)
      exact (Nat.pow_factorization_choose_le (by omega : 0<2*n)).trans hnX.le
    _ = X^n.centralBinom.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hreal : (2:ℝ)^n ≤ (X:ℝ)^P.card := by exact_mod_cast hlow.trans hu
  have hl := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow,Real.log_pow] at hl
  have he : Set.ncard {j : ℕ | j<X ∧ j.Prime} = P.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext j; simp [P]
  rw [he,div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1<X by omega)))]
  have hlin : (X:ℝ) ≤ 4*(n:ℝ) := by exact_mod_cast hXn
  have hl2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith only [hl,mul_le_mul_of_nonneg_right hlin hl2]

/-- Sampling only prime input indices costs one logarithmic exponent in
the relative exceptional fraction. The denominator values `f p` can be
arbitrary. -/
theorem logRich_relative_prime_indices {k : ℕ} {f : ℕ → ℕ} {A : ℝ}
    (h : LogRich k f (A+1)) : ∃ ε : ℝ, 0<ε ∧ ∃ K : ℝ, 0<K ∧
      ∀ᶠ X : ℕ in atTop, exceptionalFraction k f {p | p.Prime} ε X ≤
        K*(Real.log X)^(-A) := by
  apply logRich_relative (c:=Real.log 2/4) (by positivity) _ h
  filter_upwards [eventually_ge_atTop (10:ℕ)] with X hX
  simpa only [Set.mem_setOf_eq,Real.rpow_neg_one,div_eq_mul_inv] using prime_index_count_lower X hX

#print axioms prime_index_count_lower
#print axioms logRich_relative_prime_indices

end ErdosStraus.BinomialShift
