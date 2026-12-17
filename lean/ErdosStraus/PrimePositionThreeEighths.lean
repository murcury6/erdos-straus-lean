import ErdosStraus.PrimePositionDoubleLaw
import ErdosStraus.PrimePositionFiveExact
import ErdosStraus.FourPrimeBothTypes

namespace ErdosStraus.PrimePositionThreeEighths

open Filter Finset PrimeDensityDiagonal PrimePositionDoubleLaw PrimePositionResidueDensity
open FourPrimeBothTypes
open scoped Topology
noncomputable section

/-- Full joint law, including either branch modulo four, computed by a finite table. -/
theorem exact_table (mode : Option ℕ) (first second : Option Bool) :
    Tendsto (primeShare (outcomes mode first second)) atTop
      (𝓝 (((residueRows mode first second).card:ℝ)/96)) :=
  density_from_quartic (fun _ hp hl h4 mark =>
    PrimePositionFiveExact.second_five_classified hp hl h4 mark) mode first second

private theorem table_second : (residueRows none none (some true)).card=36 := by decide +kernel

/-- Among all primes, exactly three eighths in natural density exhibit exact doubling
of the actual strict counts at the second possible first denominator. -/
theorem second_doubles_three_eighths :
    Tendsto (primeShare (doubles 2)) atTop (𝓝 (3/8)) := by
  have lim := exact_table none none (some true)
  rw [table_second] at lim
  have same : outcomes none none (some true) = doubles 2 := by
    funext p
    exact propext ⟨fun h => h.2.2,fun h => ⟨rfl,trivial,h⟩⟩
  rw [same] at lim
  norm_num at lim
  exact lim

def jointMass (first second : Bool) : ℝ :=
  if first then 1/8 else if second then 1/4 else 1/2

private theorem joint_table : ∀ f s : Bool,
    (residueRows none (some f) (some s)).card = if f then 12 else if s then 24 else 48 := by
  decide +kernel

/-- The two events have marginal densities 1/4 and 3/8 and joint density 1/8. -/
theorem first_two_joint_law (first second : Bool) :
    Tendsto (primeShare (outcomes none (some first) (some second))) atTop
      (𝓝 (jointMass first second)) := by
  have h := exact_table none (some first) (some second)
  rw [joint_table] at h
  cases first <;> cases second <;> norm_num [jointMass] at h ⊢ <;> exact h

private theorem class_one_table :
    ∀ f s : Bool, (residueRows (some 1) (some f) (some s)).card=12 := by decide +kernel
private theorem class_one_total : (residueRows (some 1) none none).card=48 := by decide +kernel

/-- In the prime progression 1 modulo 4 the two events are independent fair binary outcomes. -/
theorem class_one_independent (first second : Bool) :
    Tendsto (relative (outcomes (some 1) (some first) (some second)) (outcomes (some 1) none none))
      atTop (𝓝 (1/4)) := by
  have h := exact_table (some 1) (some first) (some second)
  have base := exact_table (some 1) none none
  rw [class_one_table] at h
  rw [class_one_total] at base
  convert relative_limit (by norm_num) h base using 1
  norm_num

private theorem class_three_second : (residueRows (some 3) none (some true)).card=12 := by decide +kernel
private theorem class_three_total : (residueRows (some 3) none none).card=48 := by decide +kernel

/-- On primes congruent to three modulo four the second position doubles one quarter of the time. -/
theorem class_three_quarter :
    Tendsto (relative (outcomes (some 3) none (some true)) (outcomes (some 3) none none))
      atTop (𝓝 (1/4)) := by
  have h := exact_table (some 3) none (some true)
  have base := exact_table (some 3) none none
  rw [class_three_second] at h
  rw [class_three_total] at base
  convert relative_limit (by norm_num) h base using 1
  norm_num

def rich (ε : ℝ) (p : ℕ) : Prop :=
  ∀ j, 0<j → j≤2 → BothTypes 4 p (p/4+j) ((Real.log p)^ε)

/-- Requiring logarithmically many strict completions of both types at both positions
simultaneously leaves the whole joint distribution unchanged. -/
theorem many_first_two_joint :
    ∃ ε : ℝ, 0<ε ∧ ∀ f s : Bool,
      Tendsto (primeShare (fun p => outcomes none (some f) (some s) p ∧ rich ε p))
        atTop (𝓝 (jointMass f s)) := by
  obtain ⟨ε,hε,hd⟩ := fixed_window_both_types_density_one 4 2
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤4 ∧ 0<j ∧ j≤2 ∧
    ¬BothTypes k p (p/k+j) ((Real.log p)^ε)
  have hz : Tendsto (primeShare E) atTop (𝓝 0) := hd
  refine ⟨ε,hε,fun f s => transfer (first_two_joint_law f s) hz ?_⟩
  intro p _ he
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro j hj h2
  by_contra hn
  exact he ⟨4,j,by decide,by decide,hj,h2,hn⟩

#print axioms exact_table
#print axioms second_doubles_three_eighths
#print axioms first_two_joint_law
#print axioms class_one_independent
#print axioms class_three_quarter
#print axioms many_first_two_joint
end
end ErdosStraus.PrimePositionThreeEighths
