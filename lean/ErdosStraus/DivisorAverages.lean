import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace ErdosStraus

noncomputable def divisorAverage {m : ℕ} (χ : DirichletCharacter ℂ m) (N : ℕ) : ℂ :=
  (∑ D ∈ (N^2).divisors, χ (D : ZMod m)) / ((N^2).divisors.card : ℂ)

noncomputable def localAverage (z : ℂ) (e : ℕ) : ℂ :=
  (∑ i ∈ Finset.range (2*e+1), z^i) / ((2*e+1 : ℕ) : ℂ)

/-- The mean value of a character over the divisors of a square factors
into means over the possible exponents at its individual primes. -/
theorem divisor_average_factors {m N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ m) :
    divisorAverage χ N = ∏ p ∈ N.primeFactors, localAverage (χ (p:ZMod m)) (N.factorization p) := by
  have hs (n : ℕ) : χ.zetaMul n = ∑ D ∈ n.divisors, χ (D:ZMod m) := by
    rw [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply]
    exact Finset.sum_congr rfl (fun D hD => (χ.apply_eq_toArithmeticFunction_apply
      (Nat.pos_of_mem_divisors hD).ne').symm)
  have hpow := pow_ne_zero 2 hN
  unfold divisorAverage localAverage
  rw [← hs, χ.isMultiplicative_zetaMul.multiplicative_factorization _ hpow]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [Nat.card_divisors hpow, Nat.primeFactors_pow _ (by decide : 2≠0)]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  simp [hs,Nat.sum_divisors_prime_pow hp']

theorem norm_local_average_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (e : ℕ) :
    ‖localAverage z e‖ ≤ 1 := by
  let t := 2*e+1
  change ‖(∑ i ∈ Finset.range t, z^i) / (t:ℂ)‖ ≤ 1
  have ht : 0 < (t:ℝ) := by dsimp [t]; positivity
  rw [norm_div,Complex.norm_natCast,div_le_one ht]
  calc
    _ ≤ ∑ i ∈ Finset.range t, ‖z^i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range t, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    _ = _ := by simp

/-- A finite set of contracting prime factors gives exponential decay of
the normalized character sum. The other prime powers each contribute at most one. -/
theorem divisor_average_bound {m N : ℕ} (hN : N ≠ 0) (χ : DirichletCharacter ℂ m)
    (T : Finset ℕ) (hT : T ⊆ N.primeFactors) (θ : ℝ)
    (hθ : ∀ p ∈ T, ∀ e : ℕ, 0 < e →
      ‖(∑ i ∈ Finset.range (2*e+1), χ (p:ZMod m)^i) / ((2*e+1 : ℕ) : ℂ)‖ ≤ θ) :
    ‖divisorAverage χ N‖ ≤ θ^T.card := by
  classical
  rw [divisor_average_factors hN, norm_prod]
  calc
    _ ≤ ∏ p ∈ N.primeFactors, (if p ∈ T then θ else 1) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro p hp
      split_ifs with ht
      · exact hθ p ht _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (N.support_factorization.symm ▸ hp)))
      · exact norm_local_average_le_one (χ.norm_le_one _) _
    _ = θ^T.card := by rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]; simp

end ErdosStraus
