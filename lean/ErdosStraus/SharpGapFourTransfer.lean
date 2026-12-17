import ErdosStraus.ResidualRatioClusters
import ErdosStraus.GapFourStrictCount

namespace ErdosStraus.GapFour

open Filter BinomialShift

/-- Residual primes at which the arithmetically least first denominator
allows no pair of positive unit fractions after it. -/
def residualMinimumFailures (X : ℕ) : Set ℕ :=
  {p | p<X ∧ p.Prime ∧ p ≡ 1 [MOD B5] ∧ ¬CompositeShift.WithFirst 5 p ((p+4)/5)}

/-- From the external half-dimensional sieve lower bound, subtract the
smaller exceptional set without bounded-gap clusters. Half of the original
lower constant works eventually at the same scale. -/
theorem residual_many_clusters_without_minimum {c : ℝ} (hc : 0<c)
    (hcount : ∀ᶠ X : ℕ in atTop,
      c*X*(Real.log X)^(-(3/2:ℝ)) ≤ ((residualMinimumFailures X).ncard:ℝ)) :
    ∃ B : ℕ, ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (c/2)*X*(Real.log X)^(-(3/2:ℝ)) ≤
        (Set.ncard {p | p∈residualMinimumFailures X ∧
          HasRatioCluster 5 p B ((Real.log X)^ε)}:ℝ) := by
  classical
  obtain ⟨B,ε,hε,C,_,hbad⟩ := five_residual_ratio_cluster_exceptional 2 (by norm_num)
  refine ⟨B,ε,hε,?_⟩
  have ht : Tendsto (fun X : ℕ => C * (Real.log X)^(-(1/2:ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hcount,hbad,ht.eventually (gt_mem_nhds (by linarith : 0<c/2)),
    eventually_gt_atTop (1:ℕ)] with X hX hbadX hsmall hx
  let P (p : ℕ) := HasRatioCluster 5 p B ((Real.log X)^ε)
  let G := {p | p∈residualMinimumFailures X ∧ P p}
  let E := {p | p<X ∧ p.Prime ∧ p ≡ 1 [MOD B5] ∧ ¬P p}
  have sub : residualMinimumFailures X ⊆ G ∪ E := by
    intro p hp
    by_cases h : P p
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
  have hfin : (G ∪ E).Finite := (Finset.range X).finite_toSet.subset (by
    intro p hp
    rcases hp with h|h
    · exact Finset.mem_range.mpr h.1.1
    · exact Finset.mem_range.mpr h.1)
  have hcardN := (Set.ncard_le_ncard sub hfin).trans (Set.ncard_union_le ..)
  have hcard : ((residualMinimumFailures X).ncard:ℝ) ≤ (G.ncard:ℝ)+E.ncard := by
    exact_mod_cast hcardN
  have hl : 0<Real.log X := Real.log_pos (by exact_mod_cast hx)
  have herror : C*X*(Real.log X)^(-(2:ℝ)) ≤ (c/2)*X*(Real.log X)^(-(3/2:ℝ)) := calc
    _ = (C*(Real.log X)^(-(1/2:ℝ))) * (X*(Real.log X)^(-(3/2:ℝ))) := by
      rw [show -(2:ℝ)=-(1/2:ℝ)+ -(3/2:ℝ) by norm_num,Real.rpow_add hl]; ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsmall.le
        (show 0≤(X:ℝ)*(Real.log X)^(-(3/2:ℝ)) by positivity)
  change (E.ncard:ℝ)≤_ at hbadX
  change _≤(G.ncard:ℝ)
  linarith only [hX,hcard,hbadX,herror]

#print axioms residual_many_clusters_without_minimum

end ErdosStraus.GapFour
