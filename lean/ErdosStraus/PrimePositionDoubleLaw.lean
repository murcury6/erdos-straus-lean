import ErdosStraus.PrimePositionCubicClassification
import ErdosStraus.PrimePositionThreeExact
import ErdosStraus.PrimePositionFiveSieve

namespace ErdosStraus.PrimePositionDoubleLaw

open Filter Finset PrimePositionCounts PrimePositionResidueDensity PrimeDensityDiagonal
open PrimePositionCubicClassification PrimePositionCubicProgressions
open scoped Topology

def doubles (position p : ℕ) : Prop :=
  typeICount 4 p (p/4+position) = 2*typeIICount 4 p (p/4+position)

private def allows {α : Type} [BEq α] (selection : Option α) (value : α) : Bool :=
  selection.elim true (· == value)

private def asks (selection : Option Bool) (P : Prop) : Prop :=
  match selection with
  | none => True
  | some true => P
  | some false => ¬P

/-- A prime in the indicated class modulo four with the specified doubling outcomes
at the first and second possible smallest denominators. A missing selection imposes no condition. -/
def outcomes (mode : Option ℕ) (first second : Option Bool) (p : ℕ) : Prop :=
  allows mode (p%4) = true ∧ asks first (doubles 1 p) ∧ asks second (doubles 2 p)

private def firstBit (r : ℕ) : Bool := decide (r%4=1 ∧ r%3=1)
private def secondBit (r : ℕ) : Bool :=
  decide ((r%4=1 ∧ (r%7=1 ∨ r%7=2 ∨ r%7=4)) ∨ (r%4=3 ∧ r%5=1))

/-- The reduced classes predicting the two observable counts. -/
def residueRows (mode : Option ℕ) (first second : Option Bool) : Finset ℕ :=
  (range 420).filter fun r => r.Coprime 420 ∧ allows mode (r%4) = true ∧
    allows first (firstBit r) = true ∧ allows second (secondBit r) = true

private theorem ask_bit {P : Prop} {b : Bool} (selection : Option Bool) (h : P ↔ b=true) :
    asks selection P ↔ allows selection b=true := by
  cases selection with
  | none => simp [asks,allows]
  | some t => cases t <;> cases b <;> simp_all [asks,allows]

private theorem coprime_residue {p : ℕ} (hp : p.Prime) (hl : 420<p) :
    (p%420).Coprime 420 := by
  have h : p.Coprime 420 := hp.coprime_iff_not_dvd.mpr fun hd =>
    hl.not_ge (Nat.le_of_dvd (by decide) hd)
  change Nat.gcd (p%420) 420=1
  rw [←Nat.gcd_rec]
  exact h.symm

private theorem first_correct {p : ℕ} (hp : p.Prime) (hl : 7<p) :
    doubles 1 p ↔ firstBit p=true := by
  have odd := hp.odd_of_ne_two (by omega)
  rcases odd with ⟨n,hn⟩
  by_cases h : p%4=1
  · simpa [firstBit,h,doubles,PrimePositionThreeExact.balancedThree] using
      PrimePositionThreeExact.first_balanced_iff hp (by omega) h
  · have hr : p%4=3 := by omega
    have he : 4*(p/4+1)=p+1 := by omega
    have hi := exact_type_ratio_of_prime_residue_one hp (by decide : 2≤4)
      (by decide : 0<1) (by omega) he (Subsingleton.elim _ _)
    simp only [one_dvd,if_true] at hi
    simp [firstBit,h,doubles]
    omega

private def bad (p : ℕ) : Prop := p≤420 ∨ classificationException p ∨ ¬PrimePositionFiveSieve.hasFactor p

private theorem negligible : Tendsto (primeShare bad) atTop (𝓝 0) := by
  apply zero_of_eventually_imp (F:= fun p => classificationException p ∨ ¬PrimePositionFiveSieve.hasFactor p) _
    (union_zero seven_classification_exceptions_density_zero PrimePositionFiveSieve.missing_density_zero)
  filter_upwards [eventually_gt_atTop (420:ℕ)] with p hp hb
  exact hb.resolve_left (by omega)

/-- Residue-table transfer. The quartic input states what a factor congruent to −1
modulo five implies at the second position. -/
theorem density_from_quartic
    (quartic : ∀ p : ℕ, p.Prime → 5<p → p%4=3 →
      (∃ q∈(p/4+2).primeFactors, q%5=4) → (doubles 2 p ↔ p%5=1))
    (mode : Option ℕ) (first second : Option Bool) :
    Tendsto (primeShare (outcomes mode first second)) atTop
      (𝓝 (((residueRows mode first second).card:ℝ)/96)) := by
  let R := residueRows mode first second
  have lim := classes (q:=420) (by decide) R (fun a ha =>
    ⟨mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩)
  rw [show Nat.totient 420=96 by decide] at lim
  apply transfer (by simpa [R] using lim) negligible
  intro p hp hn
  have hl : 420<p := by by_contra! h; exact hn (Or.inl h)
  have mark : PrimePositionFiveSieve.hasFactor p := by
    by_contra h; exact hn (Or.inr (Or.inr h))
  have seven : p%4=1 → countsClassified p := by
    intro h
    by_contra hno
    exact hn (Or.inr (Or.inl ⟨by omega,h,hno⟩))
  have s : doubles 2 p ↔ secondBit p=true := by
    by_cases h : p%4=1
    · simpa [secondBit,h,squareSeven,show p%4≠3 by omega,doubles,balancedSeven] using (seven h).1
    · obtain ⟨n,hn'⟩ := hp.odd_of_ne_two (by omega)
      have h3 : p%4=3 := by omega
      simpa [secondBit,h,h3] using quartic p hp (by omega) h3
        (PrimePositionFiveSieve.factor_at_second h3 mark)
  have rem (q : ℕ) (hq : q∣420) : (p%420)%q=p%q := Nat.mod_mod_of_dvd p hq
  have fb : firstBit (p%420)=firstBit p := by
    simp only [firstBit,rem 4 (by decide),rem 3 (by decide)]
  have sb : secondBit (p%420)=secondBit p := by
    simp only [secondBit,rem 4 (by decide),rem 5 (by decide),rem 7 (by decide)]
  simp only [residueRows,mem_filter,mem_range,Nat.mod_lt p (by decide : 0<420),
    true_and,rem 4 (by decide),fb,sb,outcomes,
    ask_bit first (first_correct hp (by omega)),ask_bit second s]
  exact ⟨fun h => ⟨coprime_residue hp hl,h⟩,And.right⟩

#print axioms density_from_quartic
end ErdosStraus.PrimePositionDoubleLaw
