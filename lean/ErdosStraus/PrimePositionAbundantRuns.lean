import ErdosStraus.PrimePositionRunProgression
import ErdosStraus.PrimePositionDyadicAP

namespace ErdosStraus.PrimePositionAbundantRuns

open Filter Finset PrimePositionCounts
open scoped Classical Topology

/-- At least n Type II completions, and twice as many Type I, at every
admissible numerator-position pair with product at most n+1. -/
def rich (n p : ℕ) : Prop :=
  ∀ k j : ℕ, 2≤k → 0<j → 4≤k*j → k*j≤n+1 →
    typeICount k p (p/k+j)=2*typeIICount k p (p/k+j) ∧ n≤typeIICount k p (p/k+j)

private noncomputable def pool (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter (fun p => p.Prime ∧ P p)

noncomputable def dyadic (P : ℕ → Prop) (X : ℕ) : ℕ := (pool P X).card

private theorem in_pool {P : ℕ → Prop} {X p : ℕ} :
    p ∈ pool P X ↔ p ∈ Ico X (2*X) ∧ p.Prime ∧ P p := by simp only [pool,mem_filter]

private theorem enough (n : ℕ) : 4*(n:ℤ) ≤ (3:ℤ)^(2*(n+1)) - (-1:ℤ)^(2*(n+1)) := by
  rw [pow_mul,pow_mul]
  norm_num
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.cast_succ,pow_succ] at ih ⊢
    nlinarith [show (0:ℤ) ≤ 9^n by positivity]

private theorem smaller {n m p : ℕ} (hn : n≤m) (h : rich m p) : rich n p := by
  intro k j hk hj h4 hb
  obtain ⟨eqn,hm⟩ := h k j hk hj h4 (by omega)
  exact ⟨eqn,hn.trans hm⟩

theorem every_fixed_window (M n : ℕ) (hM : 0<M) {s : ℝ} (hs : s<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^s ≤ (dyadic (fun p => p ≡ 1 [MOD M] ∧ rich n p) X:ℝ) := by
  obtain ⟨D,a,hD,ha,hp⟩ := PrimePositionRunProgression.uniform_positive_runs n (2*(n+1)) M hM
  filter_upwards [PrimePositionDyadicAP.abundant hD ha hs] with X HX
  apply HX.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hw
  obtain ⟨hX,prime,cong⟩ := mem_filter.mp hw
  obtain ⟨h1,density⟩ := hp p prime cong
  refine in_pool.mpr ⟨hX,prime,h1,?_⟩
  intro k j hk hj h4 hb
  obtain ⟨he,hi⟩ := density k j hk hj h4 hb
  exact ⟨he,by have bound := (enough n).trans hi; omega⟩

/-- A single unbounded window and multiplicity work for at least X^s primes
in each sufficiently large dyadic interval, simultaneously for every fixed s<1.
The window at a counted prime is measured at that prime, independently of X. -/
theorem abundant_growing_runs (M : ℕ) (hM : 0<M) :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧ ∀ s : ℝ, s<1 →
      ∀ᶠ X : ℕ in atTop, (X:ℝ)^s ≤
        (dyadic (fun p => p ≡ 1 [MOD M] ∧ rich (B p) p) X:ℝ) := by
  let exponent (n : ℕ) : ℝ := 1 - 1/((n:ℝ)+1)
  have exlt (n : ℕ) : exponent n<1 := by dsimp [exponent]; linarith [show (0:ℝ)<1/((n:ℝ)+1) by positivity]
  have bound (n : ℕ) : ∃ N : ℕ, ∀ X : ℕ, X≥N → (X:ℝ)^(exponent n) ≤
      (dyadic (fun p => p ≡ 1 [MOD M] ∧ rich n p) X:ℝ) :=
    eventually_atTop.mp (every_fixed_window M n hM (exlt n))
  choose N hN using bound
  let index (n : ℕ) := Nat.findGreatest (fun i => N i≤n) n
  have monoIndex : Monotone index := fun _ _ h => Nat.findGreatest_mono (fun _ hi => hi.trans h) h
  have topIndex : Tendsto index atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact Nat.le_findGreatest ((le_max_left ..).trans hn) ((le_max_right ..).trans hn)
  let B (n : ℕ) := index (n/2)
  have monoB : Monotone B := fun _ _ h => monoIndex (Nat.div_le_div_right h)
  have topB : Tendsto B atTop atTop := by
    apply topIndex.comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  refine ⟨B,monoB,topB,fun s hs => ?_⟩
  have grow : Tendsto (fun X => exponent (index X)) atTop (𝓝 1) := by
    have ht := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp topIndex)
    simpa [exponent] using ht
  filter_upwards [grow.eventually (eventually_gt_nhds hs),eventually_ge_atTop (N 0),
    eventually_ge_atTop (1:ℕ)] with X hEx hX h1
  have cut : N (index X) ≤ X := Nat.findGreatest_spec (P:=fun i => N i≤X) (Nat.zero_le X) hX
  apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) hEx.le).trans
  apply (hN (index X) X cut).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p h
  obtain ⟨hr,hp,hm,good⟩ := in_pool.mp h
  refine in_pool.mpr ⟨hr,hp,hm,smaller (monoIndex ?_) good⟩
  have := (mem_Ico.mp hr).2
  omega

#print axioms every_fixed_window
#print axioms abundant_growing_runs

end ErdosStraus.PrimePositionAbundantRuns
