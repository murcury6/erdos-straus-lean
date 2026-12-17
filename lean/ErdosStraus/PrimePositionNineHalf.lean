import ErdosStraus.PrimePositionNineExact
import ErdosStraus.PrimePositionNineSieve
import ErdosStraus.PrimePositionFiveExact

namespace ErdosStraus.PrimePositionNineHalf

open Filter Finset PrimePositionDoubleLaw PrimePositionResidueDensity PrimeDensityDiagonal
open scoped Topology Classical

/-- Exceptions to the predicted ratio among primes 3 modulo 4, above the fixed gap. -/
def classificationException (p : ℕ) : Prop :=
  9<p ∧ p%4=3 ∧ ¬(doubles 3 p ↔ p%3=1)

theorem classified_of_mark {p : ℕ} (hp : p.Prime) (h9 : 9<p) (h4 : p%4=3)
    (hm : PrimePositionNineSieve.hasFactor p) : doubles 3 p ↔ p%3=1 := by
  obtain ⟨q,hq,hv,hr⟩ := PrimePositionNineSieve.factor_at_third h4 hm
  exact PrimePositionNineExact.third_doubles_iff hp h9 h4 hq hv hr

/-- A logarithmic saving for the errors in predicting third-position doubling by p modulo three. -/
theorem few_classification_exceptions (δ : ℝ) (hδ : 0<δ) (ht : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ classificationException p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) := by
  filter_upwards [PrimePositionNineSieve.few_missing δ hδ ht] with X bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p h => mem_range.mpr h.1)
  rintro p ⟨hl,hp,h9,h4,hbad⟩
  exact ⟨hl,hp,fun hm => hbad (classified_of_mark hp h9 h4 hm)⟩

private def failure (p : ℕ) : Prop :=
  p≤60 ∨ ¬PrimePositionNineSieve.hasFactor p ∨ ¬PrimePositionFiveSieve.hasFactor p

private theorem failure_zero : Tendsto (primeShare failure) atTop (𝓝 0) := by
  apply zero_of_eventually_imp (F:=fun p =>
    ¬PrimePositionNineSieve.hasFactor p ∨ ¬PrimePositionFiveSieve.hasFactor p) _
    (union_zero PrimePositionNineSieve.missing_density_zero PrimePositionFiveSieve.missing_density_zero)
  filter_upwards [eventually_gt_atTop (60:ℕ)] with p hl hf
  exact hf.resolve_left (by omega)

private theorem classification {p : ℕ} (hp : p.Prime) (h4 : p%4=3) (hf : ¬failure p) :
    (doubles 2 p ↔ p%5=1) ∧ (doubles 3 p ↔ p%3=1) := by
  have hl : 60<p := by by_contra! hn; exact hf (Or.inl hn)
  have nine : PrimePositionNineSieve.hasFactor p := by
    by_contra h; exact hf (Or.inr (Or.inl h))
  have five : PrimePositionFiveSieve.hasFactor p := by
    by_contra h; exact hf (Or.inr (Or.inr h))
  exact ⟨PrimePositionFiveExact.second_five_classified hp (by omega) h4
    (PrimePositionFiveSieve.factor_at_second h4 five),classified_of_mark hp (by omega) h4 nine⟩

private theorem branch_mass :
    Tendsto (primeShare (fun p => p%4=3)) atTop (𝓝 (1/2)) := by
  have h := classes (q:=4) (by decide) {3} (by decide)
  simpa [show Nat.totient 4=2 by decide] using h

/-- Either reduced class modulo three supplies a quarter of all primes
when restricted to primes 3 modulo 4, with the density unchanged by
exceptions lacking a simple class-four factor. -/
theorem quarter_of_marked_class {P : ℕ → Prop} {r : ℕ} (hr : r=1 ∨ r=2)
    (rule : ∀ p : ℕ, p.Prime → 9<p → p%4=3 → PrimePositionNineSieve.hasFactor p → (P p ↔ p%3=r)) :
    Tendsto (primeShare (fun p => p%4=3 ∧ P p)) atTop (𝓝 (1/4)) := by
  let a := if r=1 then 7 else 11
  have ha : a<12 ∧ a.Coprime 12 := by rcases hr with rfl|rfl <;> decide
  have h := classes (q:=12) (by decide) {a} (fun b hb => (mem_singleton.mp hb).symm ▸ ha)
  have residue : Tendsto (primeShare (fun p => p%12=a)) atTop (𝓝 (1/4)) := by
    simpa [show Nat.totient 12=4 by decide] using h
  apply transfer residue failure_zero
  intro p hp hf
  have hl : 60<p := by by_contra! hn; exact hf (Or.inl hn)
  have mark : PrimePositionNineSieve.hasFactor p := by by_contra hn; exact hf (Or.inr (Or.inl hn))
  by_cases h4 : p%4=3
  · simp only [h4,true_and,rule p hp (by omega) h4 mark]
    rcases hr with rfl|rfl <;> simp [a] <;> omega
  · simp only [h4,false_and,false_iff]
    rcases hr with rfl|rfl <;> simp [a] <;> omega

/-- The corresponding within-progression frequency. -/
theorem half_of_branch_quarter {P : ℕ → Prop}
    (h : Tendsto (primeShare (fun p => p%4=3 ∧ P p)) atTop (𝓝 (1/4))) :
    Tendsto (relative (fun p => p%4=3 ∧ P p) (fun p => p%4=3)) atTop (𝓝 (1/2)) := by
  convert relative_limit (by norm_num) h branch_mass using 1
  norm_num

/-- A quarter of all primes lie in the class 3 modulo 4 and double at the third position. -/
theorem third_branch_quarter :
    Tendsto (primeShare (fun p => p%4=3 ∧ doubles 3 p)) atTop (𝓝 (1/4)) :=
  quarter_of_marked_class (Or.inl rfl) (fun _ => classified_of_mark)

/-- Among primes 3 modulo 4, exactly half double at the third denominator in the limit. -/
theorem third_conditional_half :
    Tendsto (relative (fun p => p%4=3 ∧ doubles 3 p) (fun p => p%4=3)) atTop (𝓝 (1/2)) :=
  half_of_branch_quarter third_branch_quarter

/-- Request either the occurrence or the failure of the indicated doubling event. -/
def outcome (yes : Bool) (event : Prop) : Prop := if yes then event else ¬event

private def rows (s t : Bool) : Finset ℕ :=
  (range 60).filter fun r => r.Coprime 60 ∧ r%4=3 ∧
    (decide (r%5=1)=s ∧ decide (r%3=1)=t)

private theorem row_sizes : ∀ s t : Bool, (rows s t).card = if s then 1 else 3 := by
  decide +kernel

private theorem read_bit (b : Bool) {P : Prop} {n r : ℕ} (h : P ↔ n=r) :
    outcome b P ↔ decide (n=r)=b := by
  cases b <;> simp [outcome,h]

/-- The second and third positions are independent on primes 3 modulo 4.
The chance for a chosen outcome of the second position is 1/4 or 3/4,
and either outcome of the third has chance 1/2. -/
theorem second_third_independent (s t : Bool) :
    Tendsto (relative (fun p => p%4=3 ∧ outcome s (doubles 2 p) ∧ outcome t (doubles 3 p))
      (fun p => p%4=3)) atTop (𝓝 ((if s then (1/4:ℝ) else 3/4)*(1/2))) := by
  have table := classes (q:=60) (by decide) (rows s t) (fun a ha =>
    ⟨mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩)
  have density : Tendsto (primeShare (fun p =>
      p%4=3 ∧ outcome s (doubles 2 p) ∧ outcome t (doubles 3 p))) atTop
      (𝓝 (((rows s t).card:ℝ)/(Nat.totient 60:ℝ))) := by
    apply transfer table failure_zero
    intro p hp hf
    have hl : 60<p := by by_contra! hn; exact hf (Or.inl hn)
    have hcop : (p%60).Coprime 60 := by
      change Nat.gcd (p%60) 60 = 1
      rw [←Nat.gcd_rec]
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (Nat.le_of_dvd (by decide) h))).symm
    simp only [rows,mem_filter,mem_range,Nat.mod_lt p (by decide : 0<60),true_and,
      Nat.mod_mod_of_dvd p (by decide : 4∣60),Nat.mod_mod_of_dvd p (by decide : 5∣60),
      Nat.mod_mod_of_dvd p (by decide : 3∣60)]
    have rest := and_congr_right fun (h4 : p%4=3) =>
      and_congr (read_bit s (classification hp h4 hf).1) (read_bit t (classification hp h4 hf).2)
    exact ⟨fun h => ⟨hcop,rest.mp h⟩,fun h => rest.mpr h.2⟩
  have rel := relative_limit (by norm_num) density branch_mass
  rw [row_sizes,show Nat.totient 60=16 by decide] at rel
  cases s <;> norm_num at rel ⊢ <;> exact rel

#print axioms classified_of_mark
#print axioms few_classification_exceptions
#print axioms quarter_of_marked_class
#print axioms half_of_branch_quarter
#print axioms third_branch_quarter
#print axioms third_conditional_half
#print axioms second_third_independent

end ErdosStraus.PrimePositionNineHalf
