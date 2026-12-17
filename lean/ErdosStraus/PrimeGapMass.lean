import ErdosStraus.IdealPrimeHarmonicSharp
import ErdosStraus.PrimeHarmonicLower

namespace ErdosStraus.PrimeGapSieve

open Filter Finset SieveCutoff PrimeHarmonic

/-- Removing any finite initial segment costs only an additive constant in
the coefficient-one rational prime reciprocal lower bound. -/
theorem rational_prime_lower_above (B : ℕ) :
    ∃ C : ℝ, ∀ᶠ Z : ℕ in atTop, logLog Z-C ≤ ∑ q∈(range (Z+1)).filter (fun q => q.Prime ∧ B<q),(q:ℝ)⁻¹ := by
  classical
  obtain ⟨C,hC⟩ := IdealPrimeHarmonic.eventually_degree_one_harmonic_lower_additive ℚ
  refine ⟨C+(B+1:ℕ),?_⟩
  filter_upwards [hC] with Z hz
  simp only [Module.finrank_self, Nat.cast_one, div_one] at hz
  have pt (q : ℕ) (_ : q∈range (Z+1)) : SplitPrimeHarmonic.term ℚ q ≤
      (if q<B+1 then (1:ℝ) else 0)+(if q.Prime ∧ B<q then (q:ℝ)⁻¹ else 0) := by
    unfold SplitPrimeHarmonic.term
    split
    · rename_i hg
      have hp := hg.1
      by_cases hq : q<B+1
      · simp [hq,show ¬B<q by omega]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
      · simp [hq,hp,show B<q by omega]
    · split_ifs <;> positivity
  have hsum := sum_le_sum pt
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hsum
  have hsub : ((range (Z+1)).filter (fun q => q<B+1))⊆range (B+1) :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have hsize : (((range (Z+1)).filter (fun q => q<B+1)).card:ℝ)≤(B+1:ℕ) := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_range (B+1))
  change _ ≤ _ + (∑ q∈(range (Z+1)).filter (fun q => q.Prime ∧ B<q),(q:ℝ)⁻¹) at hsum
  dsimp only [logLog]
  push_cast at *
  linarith

end ErdosStraus.PrimeGapSieve
