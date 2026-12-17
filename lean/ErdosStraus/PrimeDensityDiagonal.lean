import ErdosStraus.PrimeMinimumResults
import Mathlib.NumberTheory.PrimeCounting

namespace ErdosStraus.PrimeDensityDiagonal

open Filter Finset
open scoped Classical

/-- The proportion of primes below X satisfying E. -/
noncomputable def primeShare (E : ℕ → Prop) (X : ℕ) : ℝ :=
  (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ E p} : ℝ) /
    (((range X).filter Nat.Prime).card : ℝ)

/-- A fixed finite prefix has zero relative prime density. -/
theorem zero_of_eventually_imp {E F : ℕ → Prop}
    (h : ∀ᶠ p : ℕ in atTop, E p → F p)
    (hf : Tendsto (primeShare F) atTop (nhds 0)) :
    Tendsto (primeShare E) atTop (nhds 0) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let π (X : ℕ) : ℝ := ((range X).filter Nat.Prime).card
  have πtop : Tendsto π atTop atTop := by
    have hπ (X : ℕ) : π X = (Nat.primeCounting' X : ℝ) := by
      simp [π,Nat.primeCounting',Nat.count_eq_card_filter_range]
    simpa only [funext hπ] using tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
  have hn : Tendsto (fun X => (N:ℝ)/π X) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop πtop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hn.add hf)
  · exact Eventually.of_forall fun X => by unfold primeShare; positivity
  · apply Eventually.of_forall
    intro X
    let A := {p : ℕ | p<X ∧ p.Prime ∧ F p}
    have hfin : A.Finite := (range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1
    have hsub : {p : ℕ | p<X ∧ p.Prime ∧ E p} ⊆ (range N : Set ℕ) ∪ A := by
      rintro p ⟨hpX,hp,he⟩
      by_cases hn : p<N
      · exact Or.inl (mem_range.mpr hn)
      · exact Or.inr ⟨hpX,hp,hN p (by omega) he⟩
    have hcard := (Set.ncard_le_ncard hsub ((range N).finite_toSet.union hfin)).trans
      (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset,card_range] at hcard
    change _ / π X ≤ (N:ℝ)/π X + (A.ncard:ℝ)/π X
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by dsimp [π]; positivity)
    exact_mod_cast hcard

/-- In an increasing sequence of density-zero exceptional sets there is a
single nondecreasing unbounded choice of the index whose diagonal exceptional
set still has relative prime density zero. -/
theorem increasing_windows (E : ℕ → ℕ → Prop)
    (hmono : ∀ {i j p : ℕ}, i≤j → E i p → E j p)
    (hzero : ∀ m, Tendsto (primeShare (E m)) atTop (nhds 0)) :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
      Tendsto (primeShare (fun p => E (B p) p)) atTop (nhds 0) := by
  classical
  have bound (m : ℕ) : ∃ N, ∀ X≥N, primeShare (E m) X ≤ 1/((m:ℝ)+1) := by
    apply eventually_atTop.mp
    exact (hzero m).eventually_le_const (by positivity)
  choose N hN using bound
  let B (n : ℕ) := Nat.findGreatest (fun i => N i≤n) n
  have Bmono : Monotone B := fun _ _ h => Nat.findGreatest_mono (fun _ hi => hi.trans h) h
  have Btop : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact Nat.le_findGreatest ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)
  refine ⟨B,Bmono,Btop,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp Btop) ?_ ?_⟩
  · exact Eventually.of_forall fun X => by unfold primeShare; positivity
  · filter_upwards [eventually_ge_atTop (N 0)] with X hX
    have hcut : N (B X) ≤ X :=
      Nat.findGreatest_spec (P:=fun i => N i≤X) (Nat.zero_le X) hX
    apply le_trans _ (hN _ _ hcut)
    unfold primeShare
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    rintro p ⟨hpX,hp,he⟩
    exact ⟨hpX,hp,hmono (Bmono hpX.le) he⟩

end ErdosStraus.PrimeDensityDiagonal
