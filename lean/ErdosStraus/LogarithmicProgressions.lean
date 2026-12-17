import ErdosStraus.DistinctShiftWitnesses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ErdosStraus.BinomialShift

open Filter Finset

/-- A power of log X many distinct increasingly ordered triples, with
logarithmic exceptional-set saving H in the number of input parameters. -/
def LogRich (k : ℕ) (f : ℕ → ℕ) (H : ℝ) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
    (Set.ncard {j | j<X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
      (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (f j) r} : ℝ)
      ≤ C*X*(Real.log X)^(-H)

/-- A quantitative multiplicity bound for any threshold-dependent property of an index. -/
def LogAbundance (good : ℕ → ℝ → Prop) (H : ℝ) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
    (Set.ncard {j | j<X ∧ ¬ good j ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-H)

private noncomputable def bad (good : ℕ → ℝ → Prop) (X : ℕ) (t : ℝ) : Finset ℕ := by
  classical exact (range X).filter fun j => ¬good j t

private theorem mem_bad (good : ℕ → ℝ → Prop) (X : ℕ) (t : ℝ) (j : ℕ) :
    j ∈ bad good X t ↔ j<X ∧ ¬good j t := by classical simp [bad]

private theorem bad_card (good : ℕ → ℝ → Prop) (X : ℕ) (t : ℝ) :
    Set.ncard {j | j<X ∧ ¬good j t} = (bad good X t).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext j; exact (mem_bad ..).symm

/-- A fixed logarithmic saving still leaves enough room for any finite prefix. -/
theorem eventually_interval_scale (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ (X:ℝ)*(Real.log X)^(-H) := by
  have hh := (isLittleO_log_rpow_rpow_atTop H (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,eventually_gt_atTop (1:ℕ)]
    with X h h1
  have hx : 1<(X:ℝ) := by exact_mod_cast h1
  have hl := Real.log_pos hx
  rw [Real.rpow_neg hl.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hl _),one_mul]
  simpa only [Real.norm_eq_abs,Real.rpow_one,
    abs_of_nonneg (Real.rpow_nonneg hl.le _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),one_mul] using h

/-- Removing a finite initial segment preserves the exponents of a
logarithmic multiplicity estimate. -/
theorem logAbundance_of_tail {J : ℕ} {f : ℕ → ℝ → Prop} {H : ℝ}
    (h : LogAbundance (fun j => f (J+j)) H) : LogAbundance f H := by
  classical
  obtain ⟨ε,hε,C,hC,h⟩ := h
  refine ⟨ε,hε,C+J,by positivity,?_⟩
  filter_upwards [h,eventually_interval_scale H] with X htail hscale
  let t := (Real.log X)^ε
  let b := bad (fun j => f (J+j)) X t
  have hsub : bad f X t ⊆ range J ∪ b.image (fun j => J+j) := by
    intro j hj
    obtain ⟨hlt,hfail⟩ := (mem_bad ..).mp hj
    by_cases hjJ : j<J
    · exact mem_union_left _ (mem_range.mpr hjJ)
    · apply mem_union_right
      have hrep : J+(j-J)=j := by omega
      refine mem_image.mpr ⟨j-J,(mem_bad ..).mpr ⟨by omega,?_⟩,hrep⟩
      simpa [hrep] using hfail
  have hcard : (bad f X t).card ≤ J + b.card := by
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le .. 
      _ ≤ _ := by simpa using Nat.add_le_add_left (card_image_le (s:=b) (f:=fun j => J+j)) J
  rw [bad_card] at htail ⊢
  change (b.card:ℝ) ≤ _ at htail
  have hc : ((bad f X t).card:ℝ) ≤ J+b.card := by exact_mod_cast hcard
  have hp := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) J)
  dsimp only [t] at hc
  nlinarith only [hc,hp,htail]

/-- Reassemble a finite partition of the parameters into congruence
classes. The resulting multiplicity exponent is the least class exponent. -/
theorem logAbundance_of_residue_classes {f : ℕ → ℝ → Prop} {H : ℝ} (m : ℕ) (hm : 0<m)
    (down : ∀ j, Antitone (f j))
    (h : ∀ i : Fin m, LogAbundance (fun j => f (i.val+m*j)) H) : LogAbundance f H := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  choose e he C hC hb using h
  obtain ⟨i₀,_,hmin⟩ := univ.exists_min_image e univ_nonempty
  refine ⟨e i₀,he i₀,∑ i,C i,Finset.sum_pos (fun i _ => hC i) univ_nonempty,?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr hb,hlog.eventually_ge_atTop 1] with X hbound hlogX
  let t := (Real.log X)^(e i₀)
  let b (i : Fin m) := bad (fun j => f (i.val+m*j)) X ((Real.log X)^(e i))
  let cover (i : Fin m) := (b i).image fun j => i.val+m*j
  have hsub : bad f X t ⊆ univ.biUnion cover := by
    intro j hj
    obtain ⟨hlt,hfail⟩ := (mem_bad ..).mp hj
    let i : Fin m := ⟨j%m,Nat.mod_lt j hm⟩
    have heq : i.val+m*(j/m)=j := Nat.mod_add_div j m
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j/m,(mem_bad ..).mpr
      ⟨(Nat.div_le_self ..).trans_lt hlt,?_⟩,heq⟩⟩
    rw [heq]
    exact fun hw => hfail (down j (Real.rpow_le_rpow_of_exponent_le hlogX (hmin i (mem_univ i))) hw)
  have hcard : (bad f X t).card ≤ ∑ i : Fin m,(b i).card := by
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ _ := sum_le_sum fun i _ => card_image_le
  rw [bad_card]
  calc
    _ ≤ ((∑ i : Fin m,(b i).card:ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ i : Fin m, C i*X*(Real.log X)^(-H) := by
      push_cast
      apply sum_le_sum
      intro i _
      simpa only [bad_card,b] using hbound i
    _ = _ := by rw [sum_mul,sum_mul]

/-- The same saving holds for a larger good set. -/
theorem LogAbundance.mono {f g : ℕ → ℝ → Prop} {H : ℝ} (h : LogAbundance f H)
    (imp : ∀ j t, f j t → g j t) : LogAbundance g H := by
  obtain ⟨e,he,C,hC,hb⟩ := h
  refine ⟨e,he,C,hC,?_⟩
  filter_upwards [hb] with X hx
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  exact Set.ncard_le_ncard (fun j hj => ⟨hj.1,fun h => hj.2 (imp j _ h)⟩)
    ((range X).finite_toSet.subset fun _ hj => mem_range.mpr hj.1)

theorem logRich_of_tail {k J : ℕ} {f : ℕ → ℕ} {H : ℝ}
    (h : LogRich k (fun j => f (J+j)) H) : LogRich k f H := by
  exact logAbundance_of_tail (f:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) h

theorem logRich_of_residue_classes {k : ℕ} {f : ℕ → ℕ} {H : ℝ} (m : ℕ) (hm : 0<m)
    (h : ∀ i : Fin m, LogRich k (fun j => f (i.val+m*j)) H) : LogRich k f H := by
  apply logAbundance_of_residue_classes (f:=fun j t => ∃ W : Finset (ℕ × ℕ × ℕ),
    t≤(W.card:ℝ) ∧ ∀ r∈W, StrictRepresentation k (f j) r) m hm _ h
  rintro _ _ _ ht ⟨W,hw,hs⟩
  exact ⟨W,ht.trans hw,hs⟩

#print axioms logRich_of_tail
#print axioms logRich_of_residue_classes

end ErdosStraus.BinomialShift
