import ErdosStraus.PrimePositionParity
import ErdosStraus.PrimePositionCRTProduct
import ErdosStraus.ReciprocalSieve

namespace ErdosStraus.PrimePositionRunSparsity

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCRTProduct
open PrimePositionDoubleLaw PrimePositionCounts
open scoped Classical Topology

private def avoids (S : Finset ℕ) (p : ℕ) : Prop := ∀ q∈S, ¬Exact q 1 1 p

private theorem avoidance (S : Finset ℕ) (hp : ∀ q∈S, q.Prime) :
    Fiber (∏ q∈S,q) (avoids S) (∏ q∈S,(1-1/(q:ℝ))) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact fiber_congr unrestricted (fun p => by simp [avoids])
  | @insert q S hq ih =>
    have prime := hp q (mem_insert_self ..)
    have others (r : ℕ) (hr : r∈S) := hp r (mem_insert_of_mem hr)
    have cop : q.Coprime (∏ r∈S,r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply prime.coprime_iff_not_dvd.mpr
      intro hd
      exact hq ((Nat.prime_dvd_prime_iff_eq prime (others r hr)).mp hd ▸ hr)
    have H := avoid_exact (h:=1) (ih others) prime cop (Nat.coprime_one_left q)
      ({1}:Finset ℕ) (by simp)
    rw [prod_insert hq,prod_insert hq,mul_comm q,mul_comm (1-1/(q:ℝ))]
    apply fiber_congr (by simpa using H)
    intro n
    simp [avoids,and_comm]

private theorem upper_density {E P : ℕ → Prop} {d : ℝ}
    (hd : Tendsto (primeShare P) atTop (𝓝 d))
    (sub : ∀ᶠ p : ℕ in atTop, p.Prime → E p → P p) {b : ℝ} (hb : d<b) :
    ∀ᶠ X : ℕ in atTop, primeShare E X<b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp sub
  have small : Tendsto (primeShare (fun p => p<N)) atTop (𝓝 0) := by
    have empty : primeShare (fun _ => False) = fun _ => (0:ℝ) := by funext X; simp [primeShare]
    apply zero_of_eventually_imp (F:=fun _ => False) _ (by rw [empty]; exact tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with p h hn
    omega
  have lim := transfer (P:=fun p => P p ∨ p<N) hd small (fun p _ h => by simp [h])
  filter_upwards [lim.eventually (eventually_lt_nhds hb)] with X hx
  apply lt_of_le_of_lt _ hx
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hX,pr,good⟩
  exact ⟨hX,pr,or_iff_not_imp_right.mpr fun hn => hN p (by omega) pr good⟩

private theorem prime_class {p : ℕ} (hp : p.Prime) (large : 3<p) (hfirst : doubles 1 p) :
    p%4=1 := by
  obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
  by_contra h
  have h3 : p%4=3 := by omega
  have hl := PrimePositionParity.typeI_odd_of_neg_one hp (by decide : 2≤4) (by decide : 0<1)
    (by omega : 1<p) (show 4*(p/4+1)=p+1 by omega) (Subsingleton.elim ..)
  obtain ⟨t,ht⟩ := hl
  unfold doubles at hfirst
  omega

/-- Requiring exact doubling at *every* position of an arbitrary initial
window whose length tends to infinity gives ordinary relative prime density zero. -/
theorem growing_run_density_zero (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) :
    Tendsto (primeShare (fun p => ∀ j : ℕ, 0<j → j≤B p → doubles j p)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun X => lt_of_lt_of_le ha (by unfold primeShare; positivity)
  intro b hb
  obtain ⟨S,hs,small⟩ := exists_small_prime_avoidance_product 4 3 5
    (by decide) (by decide) (by decide) hb
  apply upper_density (total (avoidance S (fun q hq => (hs q hq).1))) _ small
  let N := max 4 (S.sup id)
  filter_upwards [hB.eventually_ge_atTop N,eventually_gt_atTop N] with p hBp hl hp hrun
  have size : 4≤N := le_max_left .. 
  have hp4 := prime_class hp (by omega) (hrun 1 (by decide) (by omega))
  intro q hq hmark
  obtain ⟨_,hq4,hql⟩ := hs q hq
  have qle : q≤N := (show q≤S.sup id from Finset.le_sup (f:=id) hq).trans (le_max_right ..)
  have hd : q∣p+1 := by simpa using hmark.1
  have hr : (p:ZMod q)=-1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (p+1) q).mpr hd
  let j := (q+1)/4
  have edge : 4*(p/4+j)=p+q := by dsimp [j]; omega
  obtain ⟨n,hn⟩ := PrimePositionParity.typeI_odd_of_neg_one hp (by decide : 2≤4)
    (by omega : 0<q) (by omega : q<p) edge hr
  have eqn := hrun j (by dsimp [j]; omega) (by dsimp [j]; omega)
  unfold doubles at eqn
  omega

#print axioms growing_run_density_zero

end ErdosStraus.PrimePositionRunSparsity
