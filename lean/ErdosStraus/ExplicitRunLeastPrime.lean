import ErdosStraus.ExplicitRunInputs

namespace ErdosStraus.ExplicitRunTransfer

open Filter Finset

/-- The short-interval estimate itself produces polynomially bounded auxiliary
primes in every reduced class, including small moduli below its asymptotic
threshold. The construction can therefore use the same analytic input twice. -/
theorem least_prime_of_intervals (hi : UniformPrimeIntervals) :
    ∃ A : ℕ, ∀ n a : ℕ, 0 < n → a.Coprime n →
      ∃ q : ℕ, q.Prime ∧ q ≡ a [MOD n] ∧ q ≤ (2*n)^A := by
  obtain ⟨η,hη,h⟩ := hi (9/10) 1 (by norm_num) (by norm_num) zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨b,hb⟩ := exists_nat_gt (1/η)
  let A := max N b
  have hbA : (b : ℝ) ≤ A := by exact_mod_cast le_max_right N b
  have hA : 1 ≤ η*(A:ℝ) := by
    have := (div_lt_iff₀ hη).mp (hb.trans_le hbA)
    linarith
  refine ⟨A,?_⟩
  intro n a hn ha
  let X := (2*n)^A
  have base : 2 ≤ 2*n := by omega
  have hX : N ≤ X := (le_max_left N b).trans
    (A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left base A))
  have xpos : 0 < X := pow_pos (by omega : 0 < 2*n) _
  have xr : (1:ℝ) ≤ X := by exact_mod_cast xpos
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  have bn : (0:ℝ) ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have size : Real.log n ≤ η * Real.log X := by
    calc
      Real.log n ≤ Real.log (2*(n:ℝ)) := Real.log_le_log hr (by linarith)
      _ ≤ (η*(A:ℝ))*Real.log (2*(n:ℝ)) := by
        simpa using mul_le_mul_of_nonneg_right hA bn
      _ = η*Real.log X := by simp [X,Real.log_pow,mul_assoc]
  have cover : (X:ℝ)^(9/10:ℝ) ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le xr (show (9/10:ℝ) ≤ 1 by norm_num)
  have bound := hN X hX X n a cover le_rfl hn ha size
  have pc : 0 < primeCount X X (fun p => p ≡ a [MOD n]) := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)*(X:ℝ)^(-(1:ℝ))) bound)
  classical
  unfold primeCount at pc
  obtain ⟨q,hq⟩ := card_pos.mp pc
  simp only [mem_filter,mem_Ioc] at hq
  exact ⟨q,hq.2.1,hq.2.2,hq.1.2⟩

#print axioms least_prime_of_intervals

end ErdosStraus.ExplicitRunTransfer
