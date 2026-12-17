import ErdosStraus.PrimePositionCubicClassification
import ErdosStraus.PrimePositionAPCount

namespace ErdosStraus.PrimePositionHalfDensity

open Finset Filter PrimePositionCubicClassification PrimePositionCubicProgressions
open scoped Classical Topology

noncomputable section

private def primes (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (range X).filter fun p => p.Prime ∧ P p

private theorem mem_primes {P : ℕ → Prop} {X p : ℕ} :
    p∈primes P X ↔ p<X ∧ p.Prime ∧ P p := by simp [primes]

private def weight (X : ℕ) : ℝ := Real.log X / X

private def normalized (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ((primes P X).card : ℝ) * weight X

private def predicts (p : ℕ) : Prop := p%4=1 ∧ squareSeven p
private def actual (p : ℕ) : Prop := p%4=1 ∧ balancedSeven p
private def irregular (p : ℕ) : Prop := p≤7 ∨ classificationException p

/-- Among all primes below X congruent to one modulo four, the fraction at
which the actual gap-seven type-I count is twice the type-II count. -/
def balancedShare (X : ℕ) : ℝ :=
  ((primes (fun p => p%4=1 ∧ balancedSeven p) X).card : ℝ) /
    ((primes (fun p => p%4=1) X).card : ℝ)

private def classSt (q a X : ℕ) : ℝ := normalized (fun n => n%q=a) X

private def classLaw : Prop := ∀ (q a : ℕ), 0<q → a<q → a.Coprime q →
  Tendsto (classSt q a) atTop (𝓝 (q.totient:ℝ)⁻¹)

private theorem square_partition (X : ℕ) :
    normalized predicts X=classSt 28 1 X+classSt 28 9 X+classSt 28 25 X := by
  let A := primes (fun p => p%28=1) X
  let B := primes (fun p => p%28=9) X
  let C := primes (fun p => p%28=25) X
  have crt (p : ℕ) : predicts p ↔ p%28=1 ∨ p%28=9 ∨ p%28=25 := by
    unfold predicts squareSeven
    rw [← Nat.mod_mod_of_dvd p (show 4∣28 by decide),
      ← Nat.mod_mod_of_dvd p (show 7∣28 by decide)]
    have ht := Nat.mod_lt p (by decide : 0<28)
    generalize p%28=k at *
    interval_cases k <;> decide
  have union : primes predicts X=(A ∪ B) ∪ C := by
    ext p
    simp only [A,B,C,mem_primes,mem_union,crt]
    tauto
  have ab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hA hB
    have x := (mem_primes.mp hA).2.2
    have y := (mem_primes.mp hB).2.2
    omega
  have abc : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro p hAB hC
    have z := (mem_primes.mp hC).2.2
    rcases mem_union.mp hAB with h|h <;> have w := (mem_primes.mp h).2.2 <;> omega
  change ((primes predicts X).card:ℝ)*_=(A.card:ℝ)*_+(B.card:ℝ)*_+(C.card:ℝ)*_
  rw [union,card_union_of_disjoint abc,card_union_of_disjoint ab]
  push_cast
  ring

private theorem irregular_zero (counts : classLaw) :
    Tendsto (normalized irregular) atTop (𝓝 0) := by
  have small : Tendsto (PrimeDensityDiagonal.primeShare irregular) atTop (𝓝 0) := by
    apply PrimeDensityDiagonal.zero_of_eventually_imp (F:=classificationException) _
      seven_classification_exceptions_density_zero
    filter_upwards [eventually_ge_atTop (8:ℕ)] with p hp h
    exact h.resolve_left (by omega)
  have allPrimes : Tendsto (normalized (fun _ => True)) atTop (𝓝 1) := by
    have hh := counts 1 0 (by decide) (by decide) (by decide)
    change Tendsto (normalized (fun n => n%1=0)) atTop (𝓝 ((1:ℕ).totient:ℝ)⁻¹) at hh
    have trivialPred : (fun n : ℕ => n%1=0)=(fun _ : ℕ => True) := by
      funext n
      exact propext ⟨fun _ => trivial,fun _ => Nat.mod_one n⟩
    rw [trivialPred] at hh
    simpa using hh
  have hm := small.mul allPrimes
  rw [zero_mul] at hm
  apply hm.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with X hX
  have hmem : 2∈((range X).filter Nat.Prime) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨2,hmem⟩
  have hs : {p : ℕ | p<X ∧ p.Prime ∧ irregular p} = ↑(primes irregular X) := by
    ext p
    simp [primes]
  simp only [PrimeDensityDiagonal.primeShare,hs,Set.ncard_coe_finset,normalized]
  simp only [primes,and_true]
  field_simp

private theorem compare (X : ℕ) :
    (primes actual X).card ≤ (primes predicts X).card + (primes irregular X).card ∧
    (primes predicts X).card ≤ (primes actual X).card + (primes irregular X).card := by
  have flip (p : ℕ) (h : ¬irregular p) : actual p ↔ predicts p := by
    by_cases hr : p%4=1
    · have h7 : 7<p := by by_contra w; exact h (Or.inl (by omega))
      have hc : countsClassified p := by
        by_contra hn
        exact h (Or.inr ⟨h7,hr,hn⟩)
      exact and_congr_right fun _ => hc.1
    · simp [actual,predicts,hr]
  have bound {P Q : ℕ → Prop} (f : ∀ p, ¬irregular p → P p → Q p) :
      (primes P X).card≤(primes Q X).card+(primes irregular X).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    obtain ⟨hX,hprime,hP⟩ := mem_filter.mp hp
    by_cases h : irregular p
    · exact mem_union_right _ (mem_filter.mpr ⟨hX,hprime,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,hprime,f p h hP⟩)
  exact ⟨bound fun p h => (flip p h).mp,bound fun p h => (flip p h).mpr⟩

private theorem half_of_classes (counts : classLaw) :
    Tendsto balancedShare atTop (𝓝 (1/2)) := by
  have fixed (a : ℕ) (ha : a=1 ∨ a=9 ∨ a=25) :
      Tendsto (classSt 28 a) atTop (𝓝 (1/12)) := by
    have hh := counts 28 a (by decide) (by omega)
      (by rcases ha with rfl|rfl|rfl <;> decide)
    convert hh using 1
    norm_num [show Nat.totient 28=12 by decide]
  have squares : Tendsto (normalized predicts) atTop (𝓝 (1/4)) := by
    have h := ((fixed 1 (by decide)).add (fixed 9 (by decide))).add (fixed 25 (by decide))
    have he (X : ℕ) := square_partition X
    simpa only [show (1/12:ℝ)+1/12+1/12=1/4 by norm_num,funext he] using h
  have hzero := irregular_zero counts
  have result : Tendsto (normalized actual) atTop (𝓝 (1/4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using squares.sub hzero)
      (by simpa using squares.add hzero)
    all_goals
      filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
      have hweight : 0≤weight X := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))) (by positivity)
      obtain ⟨h₁,h₂⟩ := compare X
      have h1 : ((primes actual X).card:ℝ)≤(primes predicts X).card+(primes irregular X).card := by exact_mod_cast h₁
      have h2 : ((primes predicts X).card:ℝ)≤(primes actual X).card+(primes irregular X).card := by exact_mod_cast h₂
      simp only [normalized]
      nlinarith only [mul_le_mul_of_nonneg_right h1 hweight,mul_le_mul_of_nonneg_right h2 hweight]
  have denom : Tendsto (normalized (fun p => p%4=1)) atTop (𝓝 (1/2)) := by
    have h := counts 4 1 (by decide) (by decide) (by decide)
    convert h using 1
    norm_num [show Nat.totient 4=2 by decide]
  have quotient := result.div denom (by norm_num)
  rw [show (1/4:ℝ)/(1/2)=1/2 by norm_num] at quotient
  apply quotient.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have w : weight X ≠ 0 := by
    apply (div_pos (Real.log_pos (by exact_mod_cast (show 1<X by omega))) (by positivity)).ne'
  exact mul_div_mul_right _ _ w

private theorem law_of_AP : classLaw := by
  intro q a hq ha hc
  letI : NeZero q := ⟨hq.ne'⟩
  have check (n : ℕ) : ((n:ZMod q)=(a:ℕ)) ↔ n%q=a := by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
  apply (PrimePositionAPCount.count_in_class (a:ZMod q) ((ZMod.isUnit_iff_coprime ..).mpr hc)).congr'
  apply Eventually.of_forall
  intro X
  simp only [classSt,normalized,weight,←mul_div_assoc]
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ)*Real.log X/X)
  ext n
  simp only [mem_filter,mem_range,mem_primes,check]

/-- The exact 2:1 identity has natural relative density one half among
primes congruent to one modulo four at their second denominator. -/
theorem balancedShare_tendsto_half : Tendsto balancedShare atTop (𝓝 (1/2)) :=
  half_of_classes law_of_AP

#print axioms balancedShare_tendsto_half

end
end ErdosStraus.PrimePositionHalfDensity
