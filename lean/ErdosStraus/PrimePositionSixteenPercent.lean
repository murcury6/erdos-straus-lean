import ErdosStraus.PrimePositionFiniteMarks
import ErdosStraus.PrimePositionElevenBridge
import ErdosStraus.PrimePositionElevenValuation
import ErdosStraus.FourPrimeBothTypes

namespace ErdosStraus.PrimePositionSixteenPercent

open PrimePositionFiniteMarks PrimePositionResidueDensity PrimePositionDoubleLaw Filter
open scoped Topology

/-- Each finite list of eligible primes supplies a lower bound through its exact product. -/
theorem finite_list_lower (qs : List ℕ) (valid : admissible qs = true)
    (hc44 : Nat.Coprime 44 (modulusSupport qs))
    (eligible : ∀ q ∈ qs, q.Prime ∧ q.Coprime 4 ∧ (q%11=3 ∨ q%11=4 ∨ q%11=5 ∨ q%11=9))
    {c : ℝ} (hc : c < 1/10 + 2/5*(1-(weight qs : ℝ))) :
    ∀ᶠ X : ℕ in atTop, c ≤ relative (fun p => p%4=1 ∧ doubles 3 p) (fun p => p%4=1) X := by
  apply PrimePositionElevenBridge.eventually_lower (fiber_of_admissible qs valid) hc44 _ hc
  intro p hp hlarge hp4 hpr hhit
  obtain ⟨q,hq,e,he,hd,hn⟩ := has_mark hhit
  obtain ⟨hprime,hcop,hqr⟩ := eligible q hq
  obtain ⟨hpos,hfive⟩ := allowed_levels he
  exact PrimePositionElevenValuation.doubles_of_valuation hp hlarge hp4 hpr hprime hcop hqr
    hpos hfive hd hn

theorem finite_witness_lower {c : ℝ}
    (hc : c < 1/10 + 2/5*(1-(weight primes : ℝ))) :
    ∀ᶠ X : ℕ in atTop, c ≤ relative (fun p => p%4=1 ∧ doubles 3 p) (fun p => p%4=1) X :=
  finite_list_lower primes primes_admissible primes_coprime primes_eligible hc

private theorem real_margin : (4/25 : ℝ) < 1/10+2/5*(1-(weight primes:ℝ)) := by
  have lift := (Rat.cast_lt (K:=ℝ)).mpr weight_bound
  push_cast at lift
  exact lift

/-- Of primes congruent to one modulo four below X, at least sixteen percent
have exactly twice as many type I as type II solutions at position three,
for every sufficiently large X. -/
theorem third_sixteen_percent :
    ∀ᶠ X : ℕ in atTop, (4/25 : ℝ) ≤ relative
      (fun p => p%4=1 ∧ doubles 3 p) (fun p => p%4=1) X := by
  apply finite_witness_lower
  exact real_margin

/-- The lower bound still holds when all three initial positions must have
at least a positive power of log p distinct strict completions of each type. -/
theorem many_third_sixteen_percent :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, (4/25 : ℝ) ≤ relative
      (fun p => (p%4=1 ∧ doubles 3 p) ∧ ∀ j, 0<j → j≤3 →
        FourPrimeBothTypes.BothTypes 4 p (p/4+j) ((Real.log p)^ε))
      (fun p => p%4=1) X := by
  classical
  obtain ⟨ε,hε,hd⟩ := FourPrimeBothTypes.fixed_window_both_types_density_one 4 3
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤4 ∧ 0<j ∧ j≤3 ∧
    ¬FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)
  let base (p : ℕ) := p%4=1
  let good (p : ℕ) := base p ∧ doubles 3 p
  let rich (p : ℕ) := ∀ j, 0<j → j≤3 →
    FourPrimeBothTypes.BothTypes 4 p (p/4+j) ((Real.log p)^ε)
  have low : Tendsto (PrimeDensityDiagonal.primeShare E) atTop (𝓝 0) := hd
  have baseMass : Tendsto (PrimeDensityDiagonal.primeShare base) atTop (𝓝 (1/2)) := by
    simpa [base,show Nat.totient 4=2 by decide] using
      classes (q:=4) (by decide) {1} (by simp)
  have sparse : Tendsto (relative E base) atTop (𝓝 0) := by
    simpa using relative_limit (by norm_num) low baseMass
  let L : ℝ := 1/10+2/5*(1-(weight primes:ℝ))
  have hL : (4/25 : ℝ)<L := real_margin
  let δ : ℝ := (L-4/25)/2
  have hdpos : 0<δ := by dsimp [δ]; linarith
  have enough := finite_witness_lower (c:=4/25+δ) (by change 4/25+δ<L; dsimp [δ]; linarith)
  refine ⟨ε,hε,?_⟩
  filter_upwards [enough,sparse.eventually (eventually_lt_nhds hdpos)] with X hx hs
  have memS {S : ℕ → Prop} {p : ℕ} : p ∈ sample S X ↔ p<X ∧ p.Prime ∧ S p := by simp [sample]
  have inc : sample good X ⊆ sample (fun p => good p ∧ rich p) X ∪ sample E X := by
    intro p hp
    obtain ⟨bound,prime,hit⟩ := memS.mp hp
    by_cases hr : rich p
    · exact Finset.mem_union_left _ (memS.mpr ⟨bound,prime,hit,hr⟩)
    · apply Finset.mem_union_right _
      apply memS.mpr
      dsimp only [rich] at hr
      push_neg at hr
      obtain ⟨j,hj,h3,hn⟩ := hr
      exact ⟨bound,prime,4,j,by decide,by decide,hj,h3,hn⟩
  have cnt := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
  have cmp : relative good base X ≤ relative (fun p => good p ∧ rich p) base X +
      relative E base X := by
    unfold relative
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast cnt
  change 4/25 + δ ≤ relative good base X at hx
  change 4/25 ≤ relative (fun p => good p ∧ rich p) base X
  linarith

#print axioms finite_list_lower
#print axioms finite_witness_lower
#print axioms third_sixteen_percent
#print axioms many_third_sixteen_percent

end ErdosStraus.PrimePositionSixteenPercent
