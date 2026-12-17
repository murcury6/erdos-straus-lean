import ErdosStraus.RatioClusterGeometry
import ErdosStraus.Five997

namespace ErdosStraus.BinomialShift

open Filter

/-- Outside one exceptional set, all positive numerators up to N have
many squarefree completion ratios and share a uniform first-term gap bound. -/
theorem simultaneous_ratio_clusters (N : ℕ) (H : ℝ) (hH : 0<H) :
    ∃ B : ℕ, LogAbundance (fun j t => ∀ k, 0<k → k≤N → HasRatioCluster k j B t) H := by
  have h : LogRatioRich N.factorial id H := by
    apply logRatioRich_of_tail (J:=1)
    simpa [add_comm] using signed_binomial_logRatioRich N.factorial 1 1 0 1 1
      (Nat.factorial_pos _) (by decide) (by decide) (by decide) (by decide) H hH
  obtain ⟨B,hB⟩ := h
  exact ⟨B,hB.mono fun _ _ hc k hk hkN =>
    hc.of_dvd_numerator (Nat.factorial_pos N) (Nat.dvd_factorial hk hkN)⟩

/-- The 997 checkpoint's residual primes failing to have a bounded-gap
ratio cluster for 5/p have cardinality O_H(X/(log X)^H) for every H>0. -/
theorem five_residual_ratio_cluster_exceptional (H : ℝ) (hH : 0<H) :
    ∃ B : ℕ, ∃ ε : ℝ, 0<ε ∧ ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p | p<X ∧ p.Prime ∧ p ≡ 1 [MOD B5] ∧
        ¬HasRatioCluster 5 p B ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-H) := by
  obtain ⟨B,ε,hε,C,hC,hb⟩ := simultaneous_ratio_clusters 5 H hH
  refine ⟨B,ε,hε,C,hC,?_⟩
  filter_upwards [hb] with X hX
  apply le_trans _ hX
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun p hp => ⟨hp.1,fun h => hp.2.2.2 (h 5 (by decide) le_rfl)⟩)
    ((Finset.range X).finite_toSet.subset fun p hp => Finset.mem_range.mpr hp.1)

#print axioms simultaneous_ratio_clusters
#print axioms five_residual_ratio_cluster_exceptional

end ErdosStraus.BinomialShift
