import ErdosStraus.FourPrimeTypeIDensity
import ErdosStraus.FourPrimeFixedWindow

namespace ErdosStraus.FourPrimeBothTypes

open Filter Finset BinomialShift FourPrimeTypeIDensity FourPrimeFixedWindow
open scoped Classical

/-- The same first denominator has the given multiplicity separately
among strict completions of each of the two prime divisibility types. -/
def BothTypes (k p x : ℕ) (t : ℝ) : Prop :=
  ManyTypeI k p x t ∧ ManyTypeII k p x t

private theorem monoI {k p x : ℕ} {s t : ℝ} (hst : s≤t)
    (h : ManyTypeI k p x t) : ManyTypeI k p x s :=
  let ⟨W,hW,hs⟩ := h
  ⟨W,hst.trans hW,hs⟩

private theorem monoII {k p x : ℕ} {s t : ℝ} (hst : s≤t)
    (h : ManyTypeII k p x t) : ManyTypeII k p x s :=
  let ⟨W,hW,hs⟩ := h
  ⟨W,hst.trans hW,hs⟩

theorem BothTypes.mono {k p x : ℕ} {s t : ℝ} (h : BothTypes k p x t)
    (hst : s≤t) : BothTypes k p x s := ⟨monoI hst h.1,monoII hst h.2⟩

private def positionFails (P : ℕ → ℕ → ℕ → ℝ → Prop)
    (K J p : ℕ) (t : ℝ) : Prop :=
  ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧ ¬P k p (p/k+j) t

private noncomputable def shiftExceptions (k h X : ℕ) (t : ℝ) : Finset ℕ :=
  (range X).filter fun p => 2≤k ∧ 0<h ∧ k.Coprime h ∧ p.Prime ∧
    h<p ∧ k∣p+h ∧ ¬ManyTypeI k p ((p+h)/k) t

private theorem window_coprime {k p h x : ℕ} (hp : p.Prime) (hk : 0<k)
    (hkp : k<p) (he : k*x=p+h) : k.Coprime h := by
  have hd := Nat.gcd_dvd_left k h
  have hg := Nat.gcd_dvd_right k h
  have hs : k.gcd h ∣ p+h := he ▸ hd.trans (dvd_mul_right ..)
  have hdp : k.gcd h ∣ p := (Nat.dvd_add_left hg).mp hs
  change k.gcd h=1
  exact (Nat.dvd_prime hp).mp hdp |>.resolve_right (fun eq =>
    hkp.not_ge (Nat.le_of_dvd hk (eq ▸ hd)))

private theorem simultaneous_typeI_of_shifts (K J : ℕ)
    (single : ∀ k h : ℕ, 2≤k → 0<h → k.Coprime h → h≤K*J+K →
      ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
        (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ h<p ∧ k∣p+h ∧
          ¬ManyTypeI k p ((p+h)/k) ((Real.log X)^ε)} : ℝ) ≤
          3*X*(Real.log X)^(-(1+minimumExceptionExponent (K*J+K)))) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        positionFails ManyTypeI K J p ((Real.log X)^ε)} : ℝ) ≤
        C*X*(Real.log X)^(-(1+minimumExceptionExponent (K*J+K))) := by
  classical
  let H := K*J+K
  let I := Fin (K+1) × Fin (H+1)
  let δ := minimumExceptionExponent H
  let W (X : ℕ) := (X:ℝ)*(Real.log X)^(-(1+δ))
  have shifts (i : I) : ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      ((shiftExceptions i.1 i.2 X ((Real.log X)^ε)).card : ℝ) ≤ 3*W X := by
    by_cases good : 2 ≤ i.1.val ∧ 0 < i.2.val ∧ i.1.val.Coprime i.2.val
    · obtain ⟨e,he,hs⟩ := single _ _ good.1 good.2.1 good.2.2 (by
        have := i.2.isLt; omega)
      refine ⟨e,he,?_⟩
      filter_upwards [hs] with X hX
      have eq : {p : ℕ | p<X ∧ p.Prime ∧ i.2.val<p ∧ i.1.val∣p+i.2.val ∧
          ¬ManyTypeI i.1.val p ((p+i.2.val)/i.1.val) ((Real.log X)^e)} =
          (shiftExceptions i.1 i.2 X ((Real.log X)^e) : Set ℕ) := by
        ext p
        simp only [Set.mem_setOf_eq,shiftExceptions,Finset.mem_coe,mem_filter,mem_range]
        constructor
        · rintro ⟨hlt,hs⟩
          exact ⟨hlt,good.1,good.2.1,good.2.2,hs⟩
        · rintro ⟨hlt,_,_,_,hs⟩
          exact ⟨hlt,hs⟩
      rw [eq,Set.ncard_coe_finset] at hX
      simpa only [W,δ,H,mul_assoc] using hX
    · refine ⟨1,by norm_num,?_⟩
      filter_upwards [eventually_interval_scale (1+δ)] with X hscale
      have he (t : ℝ) : shiftExceptions i.1 i.2 X t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_,hk,hh,hu,_⟩ := mem_filter.mp hp
        exact good ⟨hk,hh,hu⟩
      rw [he,card_empty,Nat.cast_zero]
      change 1 ≤ W X at hscale
      linarith
  choose e he hb using shifts
  obtain ⟨i₀,_,hmin⟩ := univ.exists_min_image e univ_nonempty
  let count := Fintype.card I
  refine ⟨e i₀,(H+1:ℕ)+3*(count:ℝ),he _,by positivity,?_⟩
  have logGrow : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr hb,logGrow.eventually_ge_atTop 1,
    eventually_interval_scale (1+δ)] with X hbs hlog hscale
  let B (i : I) := shiftExceptions i.1 i.2 X ((Real.log X)^(e i))
  let A := {p : ℕ | p<X ∧ p.Prime ∧
    positionFails ManyTypeI K J p ((Real.log X)^(e i₀))}
  have sub : A ⊆ ((range (H+1) ∪ univ.biUnion B : Finset ℕ) : Set ℕ) := by
    rintro p ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,hbad⟩
    by_cases hsmall : p≤H
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hmod := Nat.mod_lt p (by omega : 0<k)
      let h := k*j-p%k
      have hkj := Nat.le_mul_of_pos_right k hj
      have hpos : 0<h := by dsimp [h]; omega
      have hkH : k≤H := by dsimp [H]; omega
      have hhH : h≤H := by have := Nat.mul_le_mul hkK hjJ; dsimp [h,H]; omega
      have eqx : k*(p/k+j)=p+h := by
        rw [Nat.mul_add]; dsimp [h]; have := Nat.mod_add_div p k; omega
      have divx : (p+h)/k=p/k+j := by rw [←eqx,Nat.mul_div_cancel_left _ (by omega : 0<k)]
      let i : I := (⟨k,by omega⟩,⟨h,by omega⟩)
      have hlarge : H<p := Nat.lt_of_not_ge hsmall
      have hcop := window_coprime (k:=k) hp (by omega) (hkH.trans_lt hlarge) eqx
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_range.mpr hpX,hk,hpos,
        hcop,hp,hhH.trans_lt hlarge,
        (eqx ▸ dvd_mul_right ..),?_⟩⟩
      change ¬ManyTypeI k p ((p+h)/k) ((Real.log X)^(e i))
      rw [divx]
      exact fun hs => hbad (monoI (Real.rpow_le_rpow_of_exponent_le hlog
        (hmin i (mem_univ _))) hs)
  have hcard : A.ncard≤H+1+∑ i, (B i).card := calc
    _ ≤ _ := (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ ≤ _ := card_union_le ..
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_biUnion_le _
  have hsum : (∑ i,((B i).card:ℝ)) ≤ (count:ℝ)*(3*W X) := by
    simpa [count] using Finset.sum_le_sum (s:=univ) (fun i _ => hbs i)
  have hcast : (A.ncard:ℝ)≤((H+1:ℕ):ℝ)+(∑ i,((B i).card:ℝ)) := by exact_mod_cast hcard
  change 1 ≤ W X at hscale
  change (A.ncard:ℝ)≤_
  calc
    _ ≤ ((H+1:ℕ):ℝ) + (count:ℝ)*(3*W X) := hcast.trans (add_le_add_left hsum _)
    _ ≤ (((H+1:ℕ):ℝ) + 3*(count:ℝ))*W X := by
      have := mul_le_mul_of_nonneg_left hscale (show (0:ℝ)≤((H+1:ℕ):ℝ) by positivity)
      linarith only [this]
    _ = _ := by dsimp [W,δ,H]; ring

/-- Both divisibility types occur with a common logarithmic multiplicity
at all of the specified pairs of numerator and first denominator. -/
theorem simultaneous_fixed_window_both_types (K J : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
        ¬BothTypes k p (p/k+j) ((Real.log X)^ε)} : ℝ) ≤
        C*X*(Real.log X)^(-(1+minimumExceptionExponent (K*J+K))) := by
  classical
  let H := K*J+K
  let δ := minimumExceptionExponent H
  obtain ⟨a,A,ha,hA,hba⟩ := simultaneous_typeI_of_shifts K J (by
    intro k h hk hh hu hhH
    apply typeI_shifted_primes_power k h hk hh hu (minimumExceptionExponent H)
      (by dsimp [minimumExceptionExponent]; positivity)
    have hφ : (0:ℝ)<h.totient := by exact_mod_cast Nat.totient_pos.mpr hh
    have hle : (h.totient:ℝ)≤(H:ℝ) := by exact_mod_cast (Nat.totient_le h).trans hhH
    apply one_div_lt_one_div_of_lt (by positivity)
    dsimp [minimumExceptionExponent]
    linarith)
  obtain ⟨b,B,hb,hB,hbb⟩ := simultaneous_fixed_window_typeII K J
  refine ⟨min a b,A+B,lt_min ha hb,add_pos hA hB,?_⟩
  have logGrow : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hba,hbb,logGrow.eventually_ge_atTop 1] with X hI hII hlog
  let bad (P : ℕ → ℕ → ℕ → ℝ → Prop) (e : ℝ) :=
    {p : ℕ | p<X ∧ p.Prime ∧ positionFails P K J p ((Real.log X)^e)}
  have fin (P : ℕ → ℕ → ℕ → ℝ → Prop) (e : ℝ) : (bad P e).Finite :=
    (range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1
  have sub : bad BothTypes (min a b) ⊆ bad ManyTypeI a ∪ bad ManyTypeII b := by
    rintro p ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,hn⟩
    by_cases h1 : ManyTypeI k p (p/k+j) ((Real.log X)^a)
    · refine Or.inr ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,fun h2 => hn ⟨?_,?_⟩⟩
      · exact monoI (Real.rpow_le_rpow_of_exponent_le hlog (min_le_left _ _)) h1
      · exact monoII (Real.rpow_le_rpow_of_exponent_le hlog (min_le_right _ _)) h2
    · exact Or.inl ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,h1⟩
  have cardLe : (bad BothTypes (min a b)).ncard ≤
      (bad ManyTypeI a).ncard + (bad ManyTypeII b).ncard :=
    (Set.ncard_le_ncard sub ((fin _ _).union (fin _ _))).trans (Set.ncard_union_le ..)
  change ((bad ManyTypeI a).ncard:ℝ) ≤ _ at hI
  change ((bad ManyTypeII b).ncard:ℝ) ≤ _ at hII
  change ((bad BothTypes (min a b)).ncard:ℝ) ≤ _
  calc
    _ ≤ ((bad ManyTypeI a).ncard:ℝ)+((bad ManyTypeII b).ncard:ℝ) := by exact_mod_cast cardLe
    _ ≤ _ := (add_le_add hI hII).trans_eq (by ring)

/-- The exceptional proportion uses each prime's own multiplicity threshold. -/
noncomputable def fixedWindowBothTypesExceptionShare (K J : ℕ) (ε : ℝ) (X : ℕ) : ℝ :=
  (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
    ¬BothTypes k p (p/k+j) ((Real.log p)^ε)} : ℝ) /
    (((range X).filter Nat.Prime).card : ℝ)

theorem fixed_window_both_types_density_one (K J : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (fixedWindowBothTypesExceptionShare K J ε) atTop (nhds 0) := by
  classical
  obtain ⟨ε,C,hε,hC,hE⟩ := simultaneous_fixed_window_both_types K J
  let δ := minimumExceptionExponent (K*J+K)
  have hδ : 0<δ := by dsimp [δ,minimumExceptionExponent]; positivity
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨ε,hε,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h:=(fun X : ℕ => (4*C/Real.log 2)*(Real.log X)^(-δ))) ?_ ?_ ?_⟩
  · simpa using (tendsto_const_nhds (x:=4*C/Real.log 2)).mul ((tendsto_rpow_neg_atTop hδ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun X => by unfold fixedWindowBothTypesExceptionShare; positivity
  filter_upwards [hE,eventually_ge_atTop (10:ℕ)] with X hcount hX
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have hlower := prime_count_interval_lower hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) :=
    (div_pos (mul_pos (by positivity) hXpos) hlog).trans_le hlower
  unfold fixedWindowBothTypesExceptionShare
  apply (div_le_iff₀ hpos).mpr
  apply le_trans _ (hcount.trans ?_)
  · apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    rintro p ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,hbad⟩
    refine ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,fun hs => hbad ?_⟩
    have hp' : (1:ℝ)≤p := by exact_mod_cast hp.pos
    have hpx : (p:ℝ)≤X := by exact_mod_cast hpX.le
    have le := Real.rpow_le_rpow (Real.log_nonneg hp') (Real.log_le_log (by positivity) hpx) hε.le
    exact ⟨monoI le hs.1,monoII le hs.2⟩
  · have hw : 0≤(4*C/Real.log 2)*(Real.log X)^(-δ) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left hlower hw)
    change C*X*(Real.log X)^(-(1+δ))≤_
    rw [show -(1+δ)=(-1:ℝ)+(-δ) by ring,Real.rpow_add hlog,Real.rpow_neg_one]
    apply le_of_eq
    field_simp

#print axioms simultaneous_fixed_window_both_types
#print axioms fixed_window_both_types_density_one

end ErdosStraus.FourPrimeBothTypes
