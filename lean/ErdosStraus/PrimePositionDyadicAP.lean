import ErdosStraus.PrimePositionAPCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.PrimePositionDyadicAP

open Finset Filter Real
open scoped Topology

private theorem split_interval (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    ((Ico X (2*X)).filter P).card + ((range X).filter P).card =
      ((range (2*X)).filter P).card := by
  have hu : (Ico X (2*X)).filter P ∪ (range X).filter P = (range (2*X)).filter P := by
    ext n
    simp only [mem_union,mem_filter,mem_Ico,mem_range]
    constructor
    · rintro (⟨⟨_,ht⟩,hn⟩|⟨hl,hn⟩)
      · exact ⟨ht,hn⟩
      · exact ⟨by omega,hn⟩
    · rintro ⟨ht,hn⟩
      by_cases hl : n<X
      · exact Or.inr ⟨hl,hn⟩
      · exact Or.inl ⟨⟨by omega,ht⟩,hn⟩
  have hd : Disjoint ((Ico X (2*X)).filter P) ((range X).filter P) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact (mem_Ico.mp (mem_filter.mp h₁).1).1.not_gt (mem_range.mp (mem_filter.mp h₂).1)
  rw [←card_union_of_disjoint hd,hu]

/-- The prime number theorem in reduced progressions in the interval [X,2X). -/
theorem dyadic_count {D a : ℕ} (hD : 0<D) (ha : a.Coprime D) :
    Tendsto (fun X : ℕ => ((((Ico X (2*X)).filter (fun p => p.Prime ∧ p≡a [MOD D])).card:ℝ) *
      Real.log X / X)) atTop (𝓝 ((D.totient:ℝ)⁻¹)) := by
  letI : NeZero D := ⟨hD.ne'⟩
  let S (p : ℕ) := p.Prime ∧ p≡a [MOD D]
  letI decS : DecidablePred S := fun p => instDecidableAnd
  let C (X : ℕ) : ℝ := ((range X).filter S).card
  let c : ℝ := (D.totient:ℝ)⁻¹
  have h : Tendsto (fun X : ℕ => C X * log X / X) atTop (𝓝 c) := by
    simpa only [C,c,S,ZMod.natCast_eq_natCast_iff] using
      PrimePositionAPCount.count_in_class (a:ZMod D) ((ZMod.isUnit_iff_coprime ..).mpr ha)
  have hg : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with X hx
    omega
  have hl : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun X : ℕ => log (2*X:ℝ)/log X) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun X : ℕ => log 2 / log (X:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
    apply (show Tendsto (fun X : ℕ => log 2 / log (X:ℝ) + 1) atTop (𝓝 1) by simpa using hsmall.add_const 1).congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
    have hx : (1:ℝ)<X := by exact_mod_cast hX
    rw [log_mul (by norm_num) (by linarith : (X:ℝ)≠0),add_div,div_self (log_pos hx).ne']
  have hd := (((h.comp hg).mul_const 2).div hr (by norm_num : (1:ℝ)≠0)).sub h
  rw [show c*2/1-c=c by ring] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have h2 : 1 < 2*(X:ℝ) := by linarith
  have cnt := split_interval S X
  have cnt' : (((Ico X (2*X)).filter S).card:ℝ) + C X = C (2*X) := by
    dsimp [C]
    exact_mod_cast cnt
  change C (2*X)*log (2*X:ℕ)/(2*X:ℕ)*2/(log (2*X:ℝ)/log X) - C X*log X/X =
    (((Ico X (2*X)).filter S).card:ℝ)*log X/X
  push_cast
  rw [←cnt']
  field_simp [ne_of_gt (lt_trans zero_lt_one hx),(log_pos hx).ne',(log_pos h2).ne']
  ring

theorem abundant {D a : ℕ} (hD : 0<D) (ha : a.Coprime D) {s : ℝ} (hs : s<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^s ≤
      (((Ico X (2*X)).filter (fun p => p.Prime ∧ p≡a [MOD D])).card:ℝ) := by
  have cpos : 0<(D.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hD))
  have small : Tendsto (fun X : ℕ => (X:ℝ)^s*log X/X) atTop (𝓝 0) := by
    apply (((isLittleO_log_rpow_atTop (sub_pos.mpr hs)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
    have hx : (0:ℝ)<X := by exact_mod_cast hX
    change log (X:ℝ)/(X:ℝ)^(1-s)=(X:ℝ)^s*log X/X
    rw [rpow_sub hx,rpow_one,div_div_eq_mul_div]
    ring
  filter_upwards [small.eventually (eventually_lt_nhds (half_pos cpos)),
    (dyadic_count hD ha).eventually (eventually_gt_nhds (half_lt_self cpos)),
    eventually_gt_atTop (1:ℕ)] with X h₁ h₂ hX
  have hx : 1<(X:ℝ) := by exact_mod_cast hX
  have pos : 0<log (X:ℝ)/X := div_pos (log_pos hx) (lt_trans zero_lt_one hx)
  apply le_of_mul_le_mul_right (a:=log (X:ℝ)/X) _ pos
  simpa only [←mul_div_assoc] using (h₁.trans h₂).le

#print axioms dyadic_count
#print axioms abundant

end ErdosStraus.PrimePositionDyadicAP
