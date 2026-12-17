import ErdosStraus.LogarithmicPrimeProgressions
import ErdosStraus.SimultaneousNumerators
import ErdosStraus.Five997

namespace ErdosStraus.BinomialShift

open Finset Filter

private theorem logRich_identity (k : ℕ) (hk : 0<k) : LogRich k id 2 := by
  apply logRich_of_tail (J:=1)
  simpa [add_comm] using signed_binomial_logRich k 1 1 0 1 1 hk
    (by decide) (by decide) (by decide) (by decide) 2 (by norm_num)

/-- In every reduced residue class the reciprocal sum of prime denominators
giving polylogarithmically many strict triples for every numerator up to `T`
grows at least as a constant times `log log X`. -/
theorem simultaneous_prime_denominator_mass (T : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q → ∀ᶠ X : ℕ in atTop,
      SieveCutoff.logLog X/(64*(Q:ℝ)) ≤ ∑ p ∈ range (X+1), reciprocalOn
        (fun p => p.Prime ∧ B<p ∧ p%Q=a ∧ ∀ k, 0<k → k≤T →
          HasStrictTriples k p ((Real.log p)^ε)) p := by
  classical
  obtain ⟨ε,hε,hm⟩ := logRich_good_prime_progression_mass
    (logRich_identity T.factorial (Nat.factorial_pos T))
  refine ⟨ε,hε,?_⟩
  intro Q a B hQ ha hco
  filter_upwards [hm Q a B hQ ha hco] with X hx
  refine hx.trans (sum_le_sum fun p _ => ?_)
  unfold reciprocalOn
  split_ifs with hp hsim hsim
  · rfl
  · exact False.elim (hsim ⟨hp.1,hp.2.1,hp.2.2.1,fun k hk hkT =>
      hasStrictTriples_of_dvd_numerator (Nat.factorial_pos T) (Nat.dvd_factorial hk hkT) hp.2.2.2⟩)
  · positivity
  · rfl

/-- The actual residual prime denominators of the 997 checkpoint contain
arbitrarily large primes simultaneously giving polylogarithmically many
strictly ordered three-term representations for all numerators through `T`. -/
theorem residual_primes_polylog_triples (T : ℕ) : ∃ ε : ℝ, 0<ε ∧ ∀ B : ℕ,
    ∃ p : ℕ, p.Prime ∧ B<p ∧ B5 ∣ p-1 ∧ ∀ k, 0<k → k≤T →
      HasStrictTriples k p ((Real.log p)^ε) := by
  obtain ⟨ε,hε,hm⟩ := logRich_arbitrarily_large_primes
    (logRich_identity T.factorial (Nat.factorial_pos T))
  refine ⟨ε,hε,fun B => ?_⟩
  have hB : 1<B5 := by decide +kernel
  obtain ⟨p,hp,hpB,hres,hrep⟩ := hm B5 1 B (by omega) hB (Nat.coprime_one_left _)
  have hc : 1 ≡ p [MOD B5] := by change 1%B5=p%B5; rw [Nat.mod_eq_of_lt hB,hres]
  exact ⟨p,hp,hpB,(Nat.modEq_iff_dvd' hp.one_le).mp hc,fun k hk hkT =>
    hasStrictTriples_of_dvd_numerator (Nat.factorial_pos T) (Nat.dvd_factorial hk hkT) hrep⟩

#print axioms simultaneous_prime_denominator_mass
#print axioms residual_primes_polylog_triples

end ErdosStraus.BinomialShift
