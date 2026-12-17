import ErdosStraus.ShiftedPrimeFactors

namespace ErdosStraus.PrimeGapSieve

open Filter SieveCutoff

/-- Apart from O(X/(log X)^(1+1/256)) prime inputs, p+4 contains a positive
multiple of log log X distinct prime factors congruent to three modulo four. -/
theorem few_shifted_factors :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        (((p+4).primeFactors.filter fun q => q%4=3).card:ℝ) ≤ c*logLog X} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ)) := by
  obtain ⟨c,hc,he⟩ := few_shifted_factors_for_gap 4 (by decide) (1/256)
    (by norm_num) (by rw [show Nat.totient 4=2 by decide]; norm_num)
  have hiff (q : ℕ) : 4∣q+1 ↔ q%4=3 := by omega
  exact ⟨c,hc,by simpa only [hiff] using he⟩

#print axioms few_shifted_factors

end ErdosStraus.PrimeGapSieve
