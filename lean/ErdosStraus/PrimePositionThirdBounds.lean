import ErdosStraus.PrimePositionElevenMirror
import ErdosStraus.PrimePositionNineHalf
import ErdosStraus.PrimePositionParity

namespace ErdosStraus.PrimePositionThirdBounds

open Filter Finset PrimePositionDoubleLaw PrimePositionElevenMirror
open PrimeDensityDiagonal PrimePositionResidueDensity
open scoped Topology Classical

def outcome (negative : Bool) (p : ℕ) : Prop :=
  if negative then ¬doubles 3 p else doubles 3 p

private theorem negative_witness {p : ℕ} (hp : p.Prime) (h : witness true p) :
    p%4=1 ∧ ¬doubles 3 p := by
  obtain ⟨hl,hbase|⟨hm,hr⟩⟩ := h
  · have hb : p%44=21 := hbase
    exact ⟨by omega,PrimePositionParity.third_not_doubles_of_negative hp hl (by omega) (by omega)⟩
  · simp [extra] at hr
    obtain ⟨q,hq,e,he,hd,hu⟩ := PrimePositionFiniteMarks.has_mark hm
    obtain ⟨hqP,h4q,hqr⟩ := PrimePositionFiniteMarks.primes_eligible q hq
    exact ⟨by omega,PrimePositionParity.third_not_doubles_of_valuation hp hl (by omega)
      (by omega) hqP h4q hqr (PrimePositionFiniteMarks.allowed_levels he).1
      (PrimePositionFiniteMarks.allowed_levels he).2 hd hu⟩

private theorem sign_rule {p : ℕ} (hp : p.Prime) {b : Bool} (h : witness b p) :
    p%4=1 ∧ outcome b p := by
  cases b
  · exact witness_positive hp h
  · exact negative_witness hp h

private theorem sign_class {b : Bool} {p : ℕ} (h : witness b p) : p%4=1 := by
  rcases h with ⟨_,hr|⟨_,hr⟩⟩ <;> cases b <;> simp [extra,base] at hr <;> omega

private theorem branch (b : Bool) :
    Tendsto (primeShare (fun p => p%4=3 ∧ outcome b p)) atTop (𝓝 (1/4)) := by
  cases b
  · exact PrimePositionNineHalf.third_branch_quarter
  · apply PrimePositionNineHalf.quarter_of_marked_class (r:=2) (Or.inr rfl)
    intro p hp hl h4 hm
    have hc := PrimePositionNineHalf.classified_of_mark hp hl h4 hm
    have hn : ¬3∣p := by
      intro hd
      have eqn := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      omega
    change (¬doubles 3 p) ↔ _
    rw [hc]
    omega

def selected (b : Bool) (p : ℕ) : Prop := witness b p ∨ (p%4=3 ∧ outcome b p)

/-- For each outcome, an explicit subset of all primes with the same limiting mass. -/
theorem selected_density (b : Bool) :
    Tendsto (primeShare (selected b)) atTop (𝓝 (witnessMass+1/4)) := by
  apply PrimePositionElevenBridge.add_disjoint (witness_density b) (branch b)
  intro p hw hb
  have h4 := sign_class hw
  omega

private theorem share_le {P Q : ℕ → Prop} (h : ∀ p, p.Prime → P p → Q p) (X : ℕ) :
    primeShare P X ≤ primeShare Q X := by
  unfold primeShare
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hx,hp,hs⟩
  exact ⟨hx,hp,h p hp hs⟩

private theorem margin : (330013/1000000:ℝ) < witnessMass+1/4 := by
  have hq : (330013/1000000:ℚ) < (1/20+(1-PrimePositionFiniteMarks.weight
    PrimePositionFiniteMarks.primes)/5)+1/4 := by decide +kernel
  have hr := (Rat.cast_lt (K:=ℝ)).mpr hq
  push_cast at hr
  exact hr

/-- Each outcome occupies at least 33.0013 percent of all primes for all large cutoffs. -/
theorem eventual_outcomes (b : Bool) :
    ∀ᶠ X : ℕ in atTop, (330013/1000000:ℝ) ≤ primeShare (outcome b) X := by
  filter_upwards [(selected_density b).eventually (eventually_gt_nhds margin)] with X hx
  exact hx.le.trans (share_le (fun p hp h => h.elim (fun hw => (sign_rule hp hw).2) And.right) X)

/-- The observed fraction itself is eventually in the closed interval,
without assuming existence of its limit. -/
theorem third_share_bounds : ∀ᶠ X : ℕ in atTop,
    (330013/1000000:ℝ) ≤ primeShare (doubles 3) X ∧
      primeShare (doubles 3) X ≤ 669987/1000000 := by
  filter_upwards [eventual_outcomes false,eventual_outcomes true,eventually_gt_atTop (2:ℕ)]
    with X hlo hhi hX
  change (330013/1000000:ℝ) ≤ primeShare (doubles 3) X at hlo
  change (330013/1000000:ℝ) ≤ primeShare (fun p => ¬doubles 3 p) X at hhi
  let U := (range X).filter Nat.Prime
  have conv (S : ℕ → Prop) [DecidablePred S] :
      primeShare S X = ((U.filter S).card:ℝ)/(U.card:ℝ) := by
    have setEq : {p : ℕ | p<X ∧ p.Prime ∧ S p}=↑(U.filter S) := by
      ext p
      simp [U,and_assoc]
    rw [primeShare,setEq,Set.ncard_coe_finset]
  have total : primeShare (doubles 3) X + primeShare (fun p => ¬doubles 3 p) X=1 := by
    have split : U.filter (doubles 3) ∪ U.filter (fun p => ¬doubles 3 p) = U := by
      ext p
      simp only [mem_union,mem_filter]
      tauto
    have apart : Disjoint (U.filter (doubles 3)) (U.filter (fun p => ¬doubles 3 p)) :=
      Finset.disjoint_left.mpr fun {_} h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
    rw [conv,conv,←add_div,←Nat.cast_add,←card_union_of_disjoint apart,split]
    apply div_self
    have nonempty : 0<U.card := Finset.card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr hX,Nat.prime_two⟩⟩
    exact_mod_cast nonempty.ne'
  exact ⟨hlo,by linarith⟩

/-- Both lower bounds persist when all three positions must contain many strict expansions. -/
theorem many_eventual_outcomes :
    ∃ ε : ℝ, 0<ε ∧ ∀ b : Bool, ∀ᶠ X : ℕ in atTop, (330013/1000000:ℝ) ≤
      primeShare (fun p => outcome b p ∧ ∀ j, 0<j → j≤3 →
        FourPrimeBothTypes.BothTypes 4 p (p/4+j) ((Real.log p)^ε)) X := by
  obtain ⟨ε,hε,hd⟩ := FourPrimeBothTypes.fixed_window_both_types_density_one 4 3
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤4 ∧ 0<j ∧ j≤3 ∧
    ¬FourPrimeBothTypes.BothTypes k p (p/k+j) ((Real.log p)^ε)
  let rich (p : ℕ) := ∀ j, 0<j → j≤3 → FourPrimeBothTypes.BothTypes 4 p (p/4+j) ((Real.log p)^ε)
  have hz : Tendsto (primeShare E) atTop (𝓝 0) := hd
  refine ⟨ε,hε,fun b => ?_⟩
  have limit := transfer (P:=fun p => selected b p ∧ rich p) (selected_density b) hz (by
    intro p _ h
    refine ⟨And.left,fun hs => ⟨hs,?_⟩⟩
    intro j hj hj3
    by_contra hn
    exact h ⟨4,j,by decide,by decide,hj,hj3,hn⟩)
  filter_upwards [limit.eventually (eventually_gt_nhds margin)] with X hx
  exact hx.le.trans (share_le (fun p hp ⟨hs,hr⟩ =>
    ⟨hs.elim (fun hw => (sign_rule hp hw).2) And.right,hr⟩) X)

#print axioms selected_density
#print axioms eventual_outcomes
#print axioms third_share_bounds
#print axioms many_eventual_outcomes

end ErdosStraus.PrimePositionThirdBounds
