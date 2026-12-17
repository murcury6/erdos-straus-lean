import ErdosStraus.PrimePositionDoubleLaw
import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimePositionElevenBridge

open Finset Filter PrimePositionResidueDensity PrimePositionCRTProduct PrimeDensityDiagonal
open PrimePositionDoubleLaw PrimePositionCounts
open scoped Classical Topology

private def row (P : ℕ → Prop) (a p : ℕ) : Prop := p%44=a ∧ ¬P p

private def witnesses (P : ℕ → Prop) (p : ℕ) : Prop :=
  p%44=1 ∨ row P 5 p ∨ row P 9 p ∨ row P 25 p ∨ row P 37 p

/-- The gap-eleven baseline and the four nonidentity square input classes
at which the exceptional predicate fails. -/
def certified (P : ℕ → Prop) (p : ℕ) : Prop :=
  11<p ∧ (p%44=1 ∨ ((p%44=5 ∨ p%44=9 ∨ p%44=25 ∨ p%44=37) ∧ ¬P p))

private theorem mem_sample {P : ℕ → Prop} {p X : ℕ} :
    p∈sample P X ↔ p<X ∧ p.Prime ∧ P p := by simp [sample]

theorem add_disjoint {A B : ℕ → Prop} {a b : ℝ}
    (ha : Tendsto (primeShare A) atTop (𝓝 a)) (hb : Tendsto (primeShare B) atTop (𝓝 b))
    (disj : ∀ n, A n → B n → False) :
    Tendsto (primeShare (fun n => A n ∨ B n)) atTop (𝓝 (a+b)) := by
  apply (ha.add hb).congr
  intro X
  have mass (S : ℕ → Prop) : primeShare S X = ((sample S X).card:ℝ)/(((range X).filter Nat.Prime).card:ℝ) := by
    have h : {p : ℕ | p<X ∧ p.Prime ∧ S p} = ↑(sample S X) := by ext p; simp [sample]
    simp [primeShare,h]
  have unionEq : sample (fun n => A n ∨ B n) X = sample A X ∪ sample B X := by
    ext n
    simp only [sample,mem_filter,mem_range,mem_union]
    tauto
  have sep : Disjoint (sample A X) (sample B X) := disjoint_left.mpr (fun {n} hA hB =>
    disj n (mem_filter.mp hA).2.2 (mem_filter.mp hB).2.2)
  change primeShare A X+primeShare B X=primeShare _ X
  simp only [mass,unionEq,card_union_of_disjoint sep,Nat.cast_add,add_div]

/-- Exact conditional density of the sufficient set in the gap-eleven progression. -/
theorem certified_density {t : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (ht : Nat.Coprime 44 t) :
    Tendsto (relative (certified P) (fun p => p%4=1)) atTop
      (𝓝 (1/10+(2/5)*(1-d))) := by
  have full : Fiber t (fun _ => True) 1 := support unrestricted (fun Q _ => Nat.coprime_one_right Q)
  have comp := diff full H (fun _ _ => trivial)
  have lim (a : ℕ) (ha : a<44) (hcop : a.Coprime 44) :
      Tendsto (primeShare (row P a)) atTop (𝓝 ((1-d)/20)) := by
    change Tendsto (primeShare (fun p => p%44=a ∧ ¬P p)) atTop _
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ha,show Nat.totient 44=20 by decide,
      Nat.cast_ofNat,true_and,and_comm] using comp 44 a (by decide) ht hcop
  have base : Tendsto (primeShare (fun p => p%44=1)) atTop (𝓝 (1/20)) := by
    simpa only [true_and,Nat.ModEq,Nat.mod_eq_of_lt (by decide : 1<44),
      show Nat.totient 44=20 by decide,Nat.cast_ofNat] using full 44 1 (by decide) ht (by decide)
  have tail₂ := add_disjoint (lim 25 (by decide) (by decide)) (lim 37 (by decide) (by decide))
    (fun n ha hb => by unfold row at *; omega)
  have tail₃ := add_disjoint (lim 9 (by decide) (by decide)) tail₂
    (fun n ha hb => by rcases hb with hb|hb <;> unfold row at * <;> omega)
  have tail₄ := add_disjoint (lim 5 (by decide) (by decide)) tail₃
    (fun n ha hb => by rcases hb with hb|hb|hb <;> unfold row at * <;> omega)
  have all := add_disjoint base tail₄
    (fun n ha hb => by rcases hb with hb|hb|hb|hb <;> unfold row at * <;> omega)
  have small : Tendsto (primeShare (fun p => p≤11)) atTop (𝓝 0) := by
    have nil : primeShare (fun _ => False) = (fun _ => (0:ℝ)) := by
      funext X
      simp [primeShare]
    apply zero_of_eventually_imp (F:=fun _ => False) _ (by rw [nil]; exact tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (11:ℕ)] with p hp h
    omega
  have cleaned := transfer (P:=certified P) all small
    (fun p _ h => by change certified P p ↔ witnesses P p
                     simp only [certified,witnesses,row,show 11<p by omega,true_and]
                     tauto)
  have denominator : Tendsto (primeShare (fun p => p%4=1)) atTop (𝓝 (1/2)) := by
    simpa only [true_and,Nat.ModEq,Nat.mod_eq_of_lt (by decide : 1<4),
      show Nat.totient 4=2 by decide,Nat.cast_ofNat] using
      unrestricted 4 1 (by decide) (by decide) (by decide)
  convert relative_limit (by norm_num : (1/2:ℝ)≠0) cleaned denominator using 2
  ring

/-- Every certified prime satisfies the actual two-to-one count identity. -/
theorem certified_implies_doubles {P : ℕ → Prop} {p : ℕ}
    (cert : ∀ p : ℕ, p.Prime → 11<p → p%4=1 →
      (p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9) → ¬P p → doubles 3 p)
    (pr : p.Prime) (h : certified P p) : p%4=1 ∧ doubles 3 p := by
  obtain ⟨hl,b|hv⟩ := h
  · have hp4 : p%4=1 := by omega
    have hp11 : p%11=1 := by omega
    have hpr : (p:ZMod 11)=1 := by rw [←ZMod.natCast_mod p 11,hp11]; rfl
    have e := exact_type_ratio_of_prime_residue_one pr (by decide : 2≤4) (by decide : 0<11)
      hl (show 4*(p/4+3)=p+11 by omega) hpr
    exact ⟨hp4,by simpa [doubles] using e⟩
  · have h4 : p%4=1 := by omega
    exact ⟨h4,cert p pr hl h4 (by omega) hv.2⟩

/-- Every real number below the conditional density of the certified set
eventually bounds the observed relative proportion of actual doublings. -/
theorem eventually_lower {t : ℕ} {P : ℕ → Prop} {d c : ℝ}
    (H : Fiber t P d) (ht : Nat.Coprime 44 t)
    (cert : ∀ p : ℕ, p.Prime → 11<p → p%4=1 →
      (p%11=3 ∨ p%11=4 ∨ p%11=5 ∨ p%11=9) → ¬P p → doubles 3 p)
    (hc : c<1/10+(2/5)*(1-d)) :
    ∀ᶠ X : ℕ in atTop, c ≤ relative (fun p => p%4=1 ∧ doubles 3 p) (fun p => p%4=1) X := by
  filter_upwards [(certified_density H ht).eventually (eventually_gt_nhds hc)] with X hw
  apply hw.le.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hX,pr,h⟩ := mem_sample.mp hp
  exact mem_sample.mpr ⟨hX,pr,certified_implies_doubles cert pr h⟩

#print axioms certified_density
#print axioms add_disjoint
#print axioms certified_implies_doubles
#print axioms eventually_lower

end ErdosStraus.PrimePositionElevenBridge
