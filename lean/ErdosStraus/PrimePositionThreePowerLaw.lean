import ErdosStraus.PrimePositionThreePowerDensity

namespace ErdosStraus.PrimePositionThreePowerLaw

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity FourPrimeBothTypes
open PrimePositionCounts PrimePositionThreePowerTower PrimePositionThreePowerDensity
open scoped Topology Classical

/-- On primes 1 modulo 4 choose the odd powers of three. On primes 3
modulo 4 choose the even powers. Both choices give integral denominators. -/
def level (side : Bool) (i : ℕ) : ℕ := 2*i + (if side then 1 else 0)

def position (side : Bool) (i : ℕ) : ℕ := gap (level side i)/4+1

private def branch (side : Bool) : ℕ := if side then 3 else 1

private theorem gap_mod_four (side : Bool) (i : ℕ) :
    gap (level side i)%4 = if side then 1 else 3 := by
  have even (j : ℕ) : 3^(2*j)%4=1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2*(j+1)=2*j+2 by omega,pow_add,Nat.mul_mod,ih]
      decide
  cases side <;> simp only [level,gap,Bool.false_eq_true,if_false,if_true,add_zero]
  · rw [pow_succ,Nat.mul_mod,even]
  · rw [show 2*i+1+1=2*i+2 by omega,pow_add,Nat.mul_mod,even]
    decide

private theorem at_gap {p : ℕ} {side : Bool} (cls : p%4=branch side) (i : ℕ) :
    4*(p/4+position side i) = p + gap (level side i) := by
  have g := gap_mod_four side i
  have a := Nat.mod_add_div p 4
  have b := Nat.mod_add_div (gap (level side i)) 4
  cases side <;> simp only [branch] at cls <;> dsimp only [position] <;>
    simp at g cls <;> omega

/-- Every chosen position has the same requested doubling outcome and
supports at least the stated polylogarithmic multiplicity in both types. -/
def joint (side yes : Bool) (N : ℕ) (e : ℝ) (p : ℕ) : Prop :=
  p%4=branch side ∧ ∀ i≤N,
    let x := p/4+position side i
    (typeICount 4 p x = 2*typeIICount 4 p x ↔ yes=true) ∧ BothTypes 4 p x ((Real.log p)^e)

private def residual (side yes : Bool) : ℕ :=
  if side then (if yes then 7 else 11) else (if yes then 1 else 5)

private theorem row_iff (p : ℕ) (hp : p.Prime) (hl : 3<p) (side yes : Bool) :
    p%12=residual side yes ↔ p%4=branch side ∧ (p%3=1 ↔ yes=true) := by
  have hn : p%3≠0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  cases side <;> cases yes <;> simp [branch,residual] <;> omega

/-- For either branch and every finite depth, all the prescribed
denominators double together on one quarter of all primes and all fail
to double together on another quarter, with polylogarithmic multiplicity. -/
theorem synchronized_quarters (N : ℕ) : ∃ e : ℝ, 0<e ∧ ∀ side yes : Bool,
    Tendsto (primeShare (joint side yes N e)) atTop (𝓝 (1/4)) := by
  let T := 2*N+1
  let J := gap T+1
  obtain ⟨e,ep,rich⟩ := fixed_window_both_types_density_one 4 J
  let E (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤4 ∧ 0<j ∧ j≤J ∧
    ¬BothTypes k p (p/k+j) ((Real.log p)^e)
  have thin : Tendsto (primeShare E) atTop (𝓝 0) := rich
  have all := union_zero (synchronized_primes T 4 (by decide)) thin
  let bad (p : ℕ) := p≤3 ∨ (p.Prime ∧ ¬synchronized T 4 p) ∨ E p
  have zero : Tendsto (primeShare bad) atTop (𝓝 0) := by
    apply zero_of_eventually_imp _ all
    filter_upwards [eventually_gt_atTop (3:ℕ)] with p hp h
    exact h.resolve_left (by omega)
  refine ⟨e,ep,?_⟩
  intro side yes
  let r := residual side yes
  have hr : r<12 ∧ r.Coprime 12 := by cases side <;> cases yes <;> decide
  have row := classes (q:=12) (by decide) {r} (fun a ha => (mem_singleton.mp ha).symm ▸ hr)
  have row' : Tendsto (primeShare (fun p => p%12=r)) atTop (𝓝 (1/4)) := by
    simpa [show Nat.totient 12=4 by decide] using row
  apply transfer row' zero
  intro p hp good
  have hl : 3<p := by by_contra! h; exact good (Or.inl h)
  have sync : synchronized T 4 p := by by_contra hs; exact good (Or.inr (Or.inl ⟨hp,hs⟩))
  have full : ¬ E p := fun h => good (Or.inr (Or.inr h))
  rw [show (p%12=r) ↔ _ from row_iff p hp hl side yes]
  have lev {i : ℕ} (hi : i≤N) : level side i≤T := by
    cases side <;> dsimp [T,level] <;> omega
  have agrees (h4 : p%4=branch side) {i : ℕ} (hi : i≤N) :=
    sync (level side i) (lev hi) _ (at_gap h4 i)
  constructor
  · rintro ⟨h4,each⟩
    exact ⟨h4,(agrees h4 (Nat.zero_le N)).symm.trans (each 0 (Nat.zero_le N)).1⟩
  · rintro ⟨h4,bit⟩
    refine ⟨h4,?_⟩
    intro i hi
    refine ⟨(agrees h4 hi).trans bit,?_⟩
    have g : gap (level side i) ≤ gap T := Nat.pow_le_pow_right (by decide : 0<3)
      (Nat.succ_le_succ (lev hi))
    have pos : 0<position side i := by unfold position; omega
    have lb : position side i≤J := by dsimp [position,J]; omega
    by_contra h
    exact full ⟨4,position side i,by decide,le_rfl,pos,lb,h⟩

/-- A single growing depth works away from a zero-density set of primes. -/
theorem growing_synchronization (k : ℕ) (hk : 2≤k) : ∃ B : ℕ→ℕ,
    Monotone B ∧ Tendsto B atTop atTop ∧
      Tendsto (primeShare (fun p => p.Prime ∧ ¬synchronized (B p) k p)) atTop (𝓝 0) := by
  apply increasing_windows (fun i p => p.Prime ∧ ¬synchronized i k p) _ (fun m => synchronized_primes m k hk)
  rintro i j p hij ⟨hp,h⟩
  exact ⟨hp,fun good => h (fun r hr => good r (hr.trans hij))⟩

#print axioms synchronized_quarters
#print axioms growing_synchronization

end ErdosStraus.PrimePositionThreePowerLaw
