-- M12 Long runs of exact doubling

-- M12.1 Construct a single prime progression for a whole run
import ErdosStraus.PrimePositionCountLift
import ErdosStraus.PrimePositionRunProgression

-- M12.2 Abundance and scarcity at growing lengths
import ErdosStraus.PrimePositionRareRuns
import ErdosStraus.PrimePositionWindowDensity

-- M12.3 Quantitative lengths and the cost of a common modulus
import ErdosStraus.ExplicitRunIntervalResults
import ErdosStraus.PrimePositionCompositeCost

-- M12.T Reconcile sparse runs with a lower bound in dyadic intervals
section
open Filter ErdosStraus.PrimeDensityDiagonal ErdosStraus.PrimePositionAbundantRuns

-- The same growing run is sparse globally and abundant in dyadic intervals.
example : ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
    Tendsto (primeShare (fun p => p ≡ 1 [MOD 840] ∧ rich (B p) p)) atTop (nhds 0) ∧
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ (1 / 2 : ℝ) ≤
      (dyadic (fun p => p ≡ 1 [MOD 840] ∧ rich (B p) p) X : ℝ) := by
  obtain ⟨B, _, grows, sparse, abundant⟩ :=
    ErdosStraus.PrimePositionRareRuns.rare_and_abundant 840 (by decide)
  exact ⟨B, grows, sparse, abundant (1 / 2) (by norm_num)⟩
end

#print axioms ErdosStraus.ExplicitRunTransfer.markers_for_exponent
#print axioms ErdosStraus.ExplicitRunTransfer.window_ge_four
#print axioms ErdosStraus.PrimePositionRareRuns.rare_and_abundant
