import ErdosStraus.PrimePositionCubicProgressions
import ErdosStraus.PrimePositionSevenInequality

namespace ErdosStraus.PrimePositionCubicClassification

open Filter PrimePositionCounts PrimePositionCubicProgressions PrimePositionSevenInequality

def squareSeven (p : ℕ) : Prop := p%7=1 ∨ p%7=2 ∨ p%7=4

/-- At the actual second position the prime residue predicts equality.
On the other three classes it predicts the sign and the exact difference. -/
def countsClassified (p : ℕ) : Prop :=
  (balancedSeven p ↔ squareSeven p) ∧ (¬squareSeven p →
    typeICount 4 p (p/4+2) < 2*typeIICount 4 p (p/4+2) ∧
    3*(2*(typeIICount 4 p (p/4+2):ℤ) - (typeICount 4 p (p/4+2):ℤ)) =
      (sevenBias (p/4+2):ℤ))

theorem classified_of_mark {p : ℕ} (hp : p.Prime) (hp7 : 7<p) (hp4 : p%4=1)
    (hm : HasCubicMark p) : countsClassified p := by
  obtain ⟨q,hq,hv,hr⟩ := sevenWitness_of_mark hp4 hm
  have he : 4*(p/4+2)=p+7 := by omega
  have lift {a : ℕ} (h : p%7=a) : (p:ZMod 7)=(a:ℕ) := by rw [← ZMod.natCast_mod p 7,h]
  by_cases hs : squareSeven p
  · have hpr : (p:ZMod 7)=1 ∨ (p:ZMod 7)=2 ∨ (p:ZMod 7)=4 := by
      rcases hs with h|h|h
      · exact Or.inl (lift h)
      · exact Or.inr (Or.inl (lift h))
      · exact Or.inr (Or.inr (lift h))
    have bal := PrimePositionCubicSymmetry.gap_seven_type_ratio hp (by decide : 2≤4) hp7 he hq hv
      (Or.inl hr) hpr
    exact ⟨⟨fun _ => hs,fun _ => bal⟩,fun n => (n hs).elim⟩
  · have nonzero : p%7≠0 := by
      intro hz
      have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hpr : (p:ZMod 7)=3 ∨ (p:ZMod 7)=5 ∨ (p:ZMod 7)=6 := by
      have hn : p%7=3 ∨ p%7=5 ∨ p%7=6 := by unfold squareSeven at hs; omega
      rcases hn with h|h|h
      · exact Or.inl (lift h)
      · exact Or.inr (Or.inl (lift h))
      · exact Or.inr (Or.inr (lift h))
    have hlt := gap_seven_typeI_lt_twice_typeII hp hp7 he hq hv (Or.inl hr) hpr
    exact ⟨⟨fun hb => (hlt.ne hb).elim,fun h => (hs h).elim⟩,fun _ =>
      ⟨hlt,gap_seven_exact_bias hp hp7 he hq hv (Or.inl hr) hpr⟩⟩

def classificationException (p : ℕ) : Prop := 7<p ∧ p%4=1 ∧ ¬countsClassified p

private theorem exception_unmarked (p : ℕ) (hp : p.Prime) (h : classificationException p) :
    ¬HasCubicMark p := fun hm => h.2.2 (classified_of_mark hp h.1 h.2.1 hm)

/-- A power saving over the prime count for failures of the exact
two-sided classification at the second denominator of 4/p. -/
theorem few_classification_exceptions (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1/192) :
    ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ classificationException p}:ℝ)
        ≤ 7*X*(Real.log X)^(-(1+δ)) :=
  few_exceptions_of_mark exception_unmarked δ hδ hδ'

theorem seven_classification_exceptions_density_zero :
    Tendsto (PrimeDensityDiagonal.primeShare classificationException) atTop (nhds 0) :=
  primeShare_zero_of_mark exception_unmarked

#print axioms few_classification_exceptions
#print axioms seven_classification_exceptions_density_zero

end ErdosStraus.PrimePositionCubicClassification
