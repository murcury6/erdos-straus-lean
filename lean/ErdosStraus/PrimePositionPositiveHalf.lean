import ErdosStraus.PrimePositionHalfDensity
import ErdosStraus.FourPrimeFixedWindow

namespace ErdosStraus.PrimePositionPositiveHalf

open Filter Finset PrimePositionCubicProgressions PrimePositionCounts FourPrimeFixedWindow
open PrimeDensityDiagonal PrimePositionHalfDensity
open scoped Classical Topology
noncomputable section

private def selected (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (range X).filter fun p => p.Prime ∧ P p

private theorem mem_selected {P : ℕ → Prop} {p X : ℕ} :
    p∈selected P X ↔ p<X ∧ p.Prime ∧ P p := by simp [selected]

/-- Only primes with the required multiplicity count in the numerator. -/
def richBalancedShare (t : ℕ → ℝ) (X : ℕ) : ℝ :=
  ((selected (fun p => p%4=1 ∧ balancedSeven p ∧ t p≤typeIICount 4 p (p/4+2)) X).card : ℝ) /
    (selected (fun p => p%4=1) X).card

private def low (t : ℕ → ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ p%4=1 ∧ (typeIICount 4 p (p/4+2):ℝ)<t p

/-- A finite witness set injects into the full finite set counted by the
actual Type II statistic at gap seven. -/
private theorem count_from_many {p : ℕ} (hp : p.Prime) (h7 : 7<p) (h4 : p%4=1)
    {t : ℝ} (many : ManyTypeII 4 p (p/4+2) t) : t≤typeIICount 4 p (p/4+2) := by
  classical
  let x := p/4+2
  have he : 4*x=p+7 := by dsimp [x]; omega
  have hx : 0<x := by dsimp [x]; omega
  have pn := hp.pos
  have hpc : p.Coprime 7 := hp.coprime_iff_not_dvd.mpr (fun h => h7.not_ge (Nat.le_of_dvd (by decide) h))
  have hxc := (Nat.coprime_add_self_left.mpr hpc).coprime_dvd_left (show x∣p+7 by rw [←he]; exact dvd_mul_left ..)
  have hN : 0<p*x := Nat.mul_pos pn hx
  have hc := Nat.coprime_mul_iff_left.mpr ⟨hpc,hxc⟩
  let S := {r : ℕ × ℕ // x<r.1 ∧ r.1<r.2 ∧ p∣r.1 ∧ p∣r.2 ∧
    (4:ℚ)/p=1/x+1/r.1+1/r.2}
  have split : (4:ℚ)/p=1/x+7/(p*x:ℕ) := by
    have e : (4:ℚ)*x=p+7 := by exact_mod_cast he
    have nn : (p:ℚ)≠0 := by positivity
    have xx : (x:ℚ)≠0 := by positivity
    push_cast
    field_simp
    linarith
  let f (r : S) : BinaryCompletions 7 (p*x) := ⟨r.val,hx.trans r.property.1,
    (hx.trans r.property.1).trans r.property.2.1,by linarith only [split,r.property.2.2.2.2]⟩
  letI := Fintype.ofEquiv (binaryCompletionDivisors 7 (p*x))
    (binaryCompletionEquiv (by decide) hN hc).symm
  letI : Finite S := Finite.of_injective f (fun a b eqn =>
    Subtype.ext (congrArg (fun v : BinaryCompletions 7 (p*x) => v.val) eqn))
  obtain ⟨W,ht,hW⟩ := many
  let g (r : W) : S := ⟨r.val,(hW r r.property).1.2.1,(hW r r.property).1.2.2.1,
    (hW r r.property).2.1,(hW r r.property).2.2,by
      simpa only [unitSum_cons,unitSum_nil,add_zero,add_assoc] using (hW r r.property).1.2.2.2⟩
  have hcW := Nat.card_le_card_of_injective g (fun a b eqn =>
    Subtype.ext (congrArg (fun v : S => v.val) eqn))
  exact ht.trans (Nat.cast_le.mpr (by simpa [S,typeIICount,x] using hcW))

private theorem all_but_many : ∃ ε : ℝ, 0<ε ∧
    Tendsto (primeShare (low (fun p => (Real.log p)^ε))) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hdensity⟩ := fixed_window_typeII_density_one 4 2
  let F (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤4 ∧ 0<j ∧ j≤2 ∧
    ¬ManyTypeII k p (p/k+j) ((Real.log p)^ε)
  have hd : Tendsto (primeShare F) atTop (𝓝 0) := hdensity
  refine ⟨ε,hε,zero_of_eventually_imp ?_ hd⟩
  filter_upwards [eventually_ge_atTop (8:ℕ)] with p hp h
  exact ⟨4,2,by decide,by decide,by decide,by decide,fun many =>
    h.2.2.not_ge (count_from_many h.1 (by omega) h.2.1 many)⟩

private theorem class_four_share :
    Tendsto (fun X : ℕ => ((selected (fun p => p%4=1) X).card:ℝ) /
      (((range X).filter Nat.Prime).card:ℝ)) atTop (𝓝 (1/2)) := by
  let w (X : ℕ) := Real.log X / X
  have h1 : Tendsto (fun X : ℕ => (((range X).filter Nat.Prime).card:ℝ)*w X) atTop (𝓝 1) := by
    simpa [w,←mul_div_assoc,Subsingleton.elim (α:=ZMod 1) _ (1:ZMod 1)] using
      PrimePositionAPCount.count_in_class (1:ZMod 1) isUnit_one
  have he (p : ℕ) : (p:ZMod 4)=1 ↔ p%4=1 := by
    change (p:ZMod 4)=((1:ℕ):ZMod 4) ↔ _
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by decide : 1<4)]
  have h4 : Tendsto (fun X : ℕ => ((selected (fun p => p%4=1) X).card:ℝ)*w X)
      atTop (𝓝 (1/2)) := by
    have h4' := PrimePositionAPCount.count_in_class (1:ZMod 4) isUnit_one
    rw [show Nat.totient 4=2 by decide,Nat.cast_ofNat,←one_div] at h4'
    apply h4'.congr'
    apply Eventually.of_forall
    intro X
    simp only [w,←mul_div_assoc]
    apply congrArg (fun s : Finset ℕ => (s.card:ℝ)*Real.log X/X)
    ext p
    simp only [mem_filter,mem_range,mem_selected,he]
  have h := h4.div h1 (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have wpos : w X ≠ 0 := (div_pos
    (Real.log_pos (by exact_mod_cast (show 1<X by omega))) (by positivity)).ne'
  exact mul_div_mul_right _ _ wpos

private theorem low_relative {t : ℕ → ℝ} (h : Tendsto (primeShare (low t)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((selected (low t) X).card:ℝ)/(selected (fun p => p%4=1) X).card)
      atTop (𝓝 0) := by
  have hh := h.div class_four_share (by norm_num)
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (3:ℕ)] with X hX
  have hn : 0<(((range X).filter Nat.Prime).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩⟩
  have hs : {p : ℕ | p<X ∧ p.Prime ∧ low t p}=↑(selected (low t) X) := by ext; simp [selected]
  change primeShare (low t) X / (((selected (fun p => p%4=1) X).card:ℝ) /
    (((range X).filter Nat.Prime).card:ℝ)) = _
  rw [primeShare,hs,Set.ncard_coe_finset]
  exact div_div_div_cancel_right₀ hn.ne' _ _

private theorem half_when_low_sparse {t : ℕ → ℝ} (h : Tendsto (primeShare (low t)) atTop (𝓝 0)) :
    Tendsto (richBalancedShare t) atTop (𝓝 (1/2)) := by
  have hlow := low_relative h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using balancedShare_tendsto_half.sub hlow)
    balancedShare_tendsto_half
  all_goals apply Eventually.of_forall; intro X
  all_goals
    let B := selected (fun p => p%4=1 ∧ balancedSeven p) X
    let R := selected (fun p => p%4=1 ∧ balancedSeven p ∧ t p≤typeIICount 4 p (p/4+2)) X
    let C := (selected (fun p => p%4=1) X).card
  · have sub : B⊆R ∪ selected (low t) X := by
      intro p hp
      obtain ⟨xp,pr,cls,bal⟩ := mem_selected.mp hp
      by_cases ht : t p≤typeIICount 4 p (p/4+2)
      · exact mem_union_left _ (mem_selected.mpr ⟨xp,pr,cls,bal,ht⟩)
      · exact mem_union_right _ (mem_selected.mpr ⟨xp,pr,pr,cls,lt_of_not_ge ht⟩)
    have count := (card_le_card sub).trans (card_union_le ..)
    change (B.card:ℝ)/C - ((selected (low t) X).card:ℝ)/C ≤ (R.card:ℝ)/C
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sub_le_iff_le_add.mpr (by exact_mod_cast count)
  · change (R.card:ℝ)/C≤(B.card:ℝ)/C
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨xp,pr,cls,bal,_⟩ := mem_selected.mp hp
    exact mem_selected.mpr ⟨xp,pr,cls,bal⟩

/-- Half the primes congruent to one modulo four satisfy the exact identity
with at least a positive power of log p strict Type II expansions. -/
theorem log_rich_balanced_half : ∃ ε : ℝ, 0<ε ∧
    Tendsto (richBalancedShare (fun p => (Real.log p)^ε)) atTop (𝓝 (1/2)) := by
  obtain ⟨ε,hε,h⟩ := all_but_many
  exact ⟨ε,hε,half_when_low_sparse h⟩

/-- Every fixed positive multiplicity requirement has the same half-density. -/
theorem fixed_rich_balanced_half (L : ℕ) :
    Tendsto (richBalancedShare (fun _ => L)) atTop (𝓝 (1/2)) := by
  obtain ⟨ε,hε,h⟩ := all_but_many
  apply half_when_low_sparse (zero_of_eventually_imp ?_ h)
  have hgrow := (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hgrow.eventually_ge_atTop (L:ℝ)] with p hp hl
  exact ⟨hl.1,hl.2.1,hl.2.2.trans_le hp⟩

#print axioms log_rich_balanced_half
#print axioms fixed_rich_balanced_half

end
end ErdosStraus.PrimePositionPositiveHalf
