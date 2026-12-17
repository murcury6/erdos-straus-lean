import ErdosStraus.PrimePositionAbundantRuns
import ErdosStraus.PrimePositionRunSparsity

namespace ErdosStraus.PrimePositionRareRuns

open Filter PrimeDensityDiagonal PrimePositionAbundantRuns
open scoped Topology

/-- One and the same set has relative prime density zero and at least X^s
members in every sufficiently large dyadic interval for each fixed s<1.
Its required window and both strict completion counts grow without bound. -/
theorem rare_and_abundant (M : ℕ) (hM : 0<M) :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
      Tendsto (primeShare (fun p => p ≡ 1 [MOD M] ∧ rich (B p) p)) atTop (𝓝 0) ∧
      ∀ s : ℝ, s<1 → ∀ᶠ X : ℕ in atTop, (X:ℝ)^s ≤
        (dyadic (fun p => p ≡ 1 [MOD M] ∧ rich (B p) p) X : ℝ) := by
  obtain ⟨B,mono,top,counts⟩ := abundant_growing_runs M hM
  refine ⟨B,mono,top,?_,counts⟩
  let J (p : ℕ) := (B p+1)/4
  have jtop : Tendsto J atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [top.eventually_ge_atTop (4*n)] with p h
    dsimp [J]
    omega
  apply zero_of_eventually_imp _ (PrimePositionRunSparsity.growing_run_density_zero J jtop)
  apply Eventually.of_forall
  intro p hp j hj hJ
  have h4 : 4*j≤B p+1 := by dsimp [J] at hJ; omega
  exact (hp.2 4 j (by decide) hj (by omega) h4).1

#print axioms rare_and_abundant

end ErdosStraus.PrimePositionRareRuns
