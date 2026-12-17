import ErdosStraus.LogarithmicProgressions

namespace ErdosStraus.BinomialShift

open Filter

/-- The fraction of sampled indices below `X` having fewer than the required
number of strictly ordered Egyptian triples. -/
noncomputable def exceptionalFraction (k : ℕ) (f : ℕ → ℕ) (S : Set ℕ)
    (ε : ℝ) (X : ℕ) : ℝ :=
  (Set.ncard {j | j<X ∧ j∈S ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
    (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (f j) r} : ℝ) /
    Set.ncard {j | j<X ∧ j∈S}

/-- Restricting to a subfamily of size at least `c X / (log X)^D` costs
`D` in the exceptional-set exponent. The original multiplicity exponent works
on the subfamily. -/
theorem logRich_relative {k : ℕ} {f : ℕ → ℕ} {S : Set ℕ} {A D c : ℝ} (hc : 0<c)
    (hS : ∀ᶠ X : ℕ in atTop,
      c*X*(Real.log X)^(-D) ≤ (Set.ncard {j | j<X ∧ j∈S}:ℝ))
    (h : LogRich k f (A+D)) :
    ∃ ε : ℝ, 0<ε ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
      exceptionalFraction k f S ε X ≤ K*(Real.log X)^(-A) := by
  obtain ⟨ε,hε,C,hC,hbad⟩ := h
  refine ⟨ε,hε,C/c,div_pos hC hc,?_⟩
  filter_upwards [hS,hbad,eventually_gt_atTop (1:ℕ)] with X hs hb hX
  have hl : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hspos : 0 < (Set.ncard {j | j<X ∧ j∈S}:ℝ) := lt_of_lt_of_le (by positivity) hs
  unfold exceptionalFraction
  apply (div_le_iff₀ hspos).mpr
  calc
    _ ≤ (Set.ncard {j | j<X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
      (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (f j) r}:ℝ) := by
        apply Nat.cast_le.mpr
        exact Set.ncard_le_ncard (fun j hj => ⟨hj.1,hj.2.2⟩)
          ((Finset.range X).finite_toSet.subset fun j hj => Finset.mem_range.mpr hj.1)
    _ ≤ C*X*(Real.log X)^(-(A+D)) := hb
    _ = (C/c*(Real.log X)^(-A))*(c*X*(Real.log X)^(-D)) := by
      rw [neg_add,Real.rpow_add hl]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- For a positive remaining exponent, the exceptional proportion tends
to zero even with a growing multiplicity threshold. -/
theorem tendsto_exceptionalFraction_of_logRich {k : ℕ} {f : ℕ → ℕ}
    {S : Set ℕ} {A D c : ℝ} (hA : 0<A) (hc : 0<c)
    (hS : ∀ᶠ X : ℕ in atTop,
      c*X*(Real.log X)^(-D) ≤ (Set.ncard {j | j<X ∧ j∈S}:ℝ))
    (h : LogRich k f (A+D)) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (exceptionalFraction k f S ε) atTop (nhds 0) := by
  obtain ⟨ε,hε,K,_,hb⟩ := logRich_relative hc hS h
  refine ⟨ε,hε,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hb⟩
  · simpa using (tendsto_const_nhds (x:=K)).mul ((tendsto_rpow_neg_atTop hA).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Filter.Eventually.of_forall fun X => by unfold exceptionalFraction; positivity

/-- A prime or a product of two different primes. -/
def PrimeOrTwoDistinctPrimes (n : ℕ) : Prop :=
  n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p*q

/-- The relative estimate for squarefree almost-prime values assumes the
quantitative lower bound on their count explicitly. -/
theorem logRich_relative_almostPrimes {k : ℕ} {f : ℕ → ℕ} {A c : ℝ} (hc : 0<c)
    (hP₂ : ∀ᶠ X : ℕ in atTop, c*X/Real.log X ≤
      (Set.ncard {j | j<X ∧ PrimeOrTwoDistinctPrimes (f j)} : ℝ))
    (h : LogRich k f (A+1)) :
    ∃ ε : ℝ, 0<ε ∧ ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
      exceptionalFraction k f {j | PrimeOrTwoDistinctPrimes (f j)} ε X ≤
        K*(Real.log X)^(-A) := by
  apply logRich_relative hc _ h
  filter_upwards [hP₂,eventually_gt_atTop (1:ℕ)] with X hX h1
  simpa only [Real.rpow_neg_one,div_eq_mul_inv,Set.mem_setOf_eq] using hX

#print axioms logRich_relative
#print axioms tendsto_exceptionalFraction_of_logRich
#print axioms logRich_relative_almostPrimes

end ErdosStraus.BinomialShift
