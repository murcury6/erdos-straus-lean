import ErdosStraus.PrimeMinimumResults

namespace ErdosStraus.FourPrimeFixedWindow

open Filter Finset BinomialShift
open scoped Classical

/-- The pairs have their actual order and their prescribed first denominator. -/
def ManyTypeII (k p x : ℕ) (t : ℝ) : Prop :=
  ∃ W : Finset (ℕ × ℕ), t ≤ (W.card : ℝ) ∧
    ∀ w ∈ W, StrictRepresentation k p (x,w.1,w.2) ∧ p ∣ w.1 ∧ p ∣ w.2

private theorem prime_dvd_ratio_pair {k p x y d : ℕ} (hp : p.Prime)
    (hk : 0<k) (hkp : k<p) (hx : x<p) (hd : d∣x)
    (hr : StrictRepresentation k p (x,y,d*y)) : p∣y := by
  obtain ⟨hx0,hxy,hyz,he⟩ := hr
  have hy : 0<y := hx0.trans hxy
  have hz : 0<d*y := hy.trans hyz
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have xn : (x:ℚ) ≠ 0 := by positivity
  have yn : (y:ℚ) ≠ 0 := by positivity
  have zn : ((d*y:ℕ):ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  simp only [unitSum_cons,unitSum_nil,add_zero] at he
  have cross : k*x*y*(d*y)=p*(y*(d*y)+x*(d*y)+x*y) := by
    have hr : (k:ℚ)*x*y*(d*y:ℕ)=(p:ℚ)*(y*(d*y:ℕ)+x*(d*y:ℕ)+x*y) := by
      field_simp [pn,xn,yn,zn] at he
      push_cast at he ⊢
      linarith only [he]
    exact_mod_cast hr
  have hprod : p ∣ k*x*y*(d*y) := cross ▸ dvd_mul_right .. 
  have hpK : ¬p∣k := fun h => hkp.not_ge (Nat.le_of_dvd hk h)
  have hpX : ¬p∣x := fun h => hx.not_ge (Nat.le_of_dvd hx0 h)
  rcases hp.dvd_mul.mp hprod with a|b
  · exact (hp.dvd_mul.mp a).resolve_left (fun h => (hp.dvd_mul.mp h).elim hpK hpX)
  · exact (hp.dvd_mul.mp b).resolve_left (fun h => hpX (h.trans hd))

private theorem many_of_ratio_cluster {k p h x : ℕ} {t : ℝ}
    (hp : p.Prime) (hk : 2≤k) (hkp : k<p) (hh : h<p) (he : k*x=p+h)
    (hc : HasExactRatioCluster k p h t) : ManyTypeII k p x t := by
  classical
  obtain ⟨T,_,hT,D,hD,hd⟩ := hc
  have eqT : T=x := Nat.eq_of_mul_eq_mul_left (by omega) (hT.trans he.symm)
  subst T
  have hxp : x<p := by have := Nat.mul_le_mul_right x hk; omega
  choose y hy using fun d : D => (hd d d.property).2.2.2
  let F (d : D) : ℕ × ℕ := (y d,d.val*y d)
  have hinj : Function.Injective F := by
    intro d e heq
    obtain ⟨h1,h2⟩ : y d=y e ∧ d.val*y d=e.val*y e := by simpa [F] using heq
    rw [h1] at h2
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right ((hy e).1.trans (hy e).2.1) h2)
  refine ⟨univ.map ⟨F,hinj⟩,by simpa using hD,?_⟩
  intro w hw
  obtain ⟨d,_,rfl⟩ := mem_map.mp hw
  have hpY := prime_dvd_ratio_pair hp (by omega) hkp hxp (hd d d.property).2.2.1 (hy d)
  exact ⟨hy d,hpY,dvd_mul_of_dvd_right hpY _⟩

private theorem many_of_hits {k p x H h X : ℕ} {c : ℝ}
    (hp : p.Prime) (hk : 2≤k) (hkH : k≤H) (hpH : H<p) (hh : h<p)
    (he : k*x=p+h) (hX : 0<Real.log X)
    (hsize : 2*((H:ℝ)+2)≤c*SieveCutoff.logLog X)
    (hmass : c*SieveCutoff.logLog X <
      (((p+h).primeFactors.filter fun q => h∣q+1).card:ℝ)) :
    ManyTypeII k p x ((Real.log X)^(c*Real.log 2/2)) := by
  let m := ((p+h).primeFactors.filter fun q => h∣q+1).card
  change c*SieveCutoff.logLog X < (m:ℝ) at hmass
  have hkcard : k.primeFactors.card≤H+1 := by
    have hsub : k.primeFactors ⊆ range (H+1) := fun q hq =>
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hq).trans hkH))
    exact (card_le_card hsub).trans_eq (card_range _)
  have hHm : H+2≤m := by
    apply Nat.cast_le (α:=ℝ).mp
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) H]
  let L := m-(H+2)
  have hL : (L:ℝ)=(m:ℝ)-((H:ℝ)+2) := by
    dsimp [L]; rw [Nat.cast_sub hHm]; push_cast; rfl
  have cluster := exact_cluster_after_removing_numerator (k:=k) (L:=L) hh (by omega)
    (by rw [←he]; exact dvd_mul_right ..)
    (by change m-(H+2)+k.primeFactors.card<m; omega)
  apply many_of_ratio_cluster hp hk (hkH.trans_lt hpH) hh he (cluster.mono ?_)
  rw [← Real.rpow_natCast (2:ℝ) L,Real.rpow_def_of_pos hX,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp,hL]
  change SieveCutoff.logLog X*(c*Real.log 2/2)≤_
  have hh' : c*SieveCutoff.logLog X/2≤(m:ℝ)-((H:ℝ)+2) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh' (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

/-- For all fixed numerators and window lengths, all positions simultaneously
have a positive power of log X distinct strict Type II completions away from
a power-saving exceptional set of primes. Both exponents are unconditional. -/
theorem simultaneous_fixed_window_typeII (K J : ℕ) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
        ¬ManyTypeII k p (p/k+j) ((Real.log X)^ε)} : ℝ) ≤
        C*X*(Real.log X)^(-(1+minimumExceptionExponent (K*J+K))) := by
  classical
  let H := K*J+K
  let δ := minimumExceptionExponent H
  let gap (i : Fin (H+1)) := i.val+1
  have params (i : Fin (H+1)) : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        (((p+gap i).primeFactors.filter fun q => gap i∣q+1).card:ℝ)≤c*SieveCutoff.logLog X} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+δ)) := by
    have hg : 0<gap i := Nat.succ_pos _
    apply PrimeGapSieve.few_shifted_factors_for_gap (gap i) hg δ
      (by dsimp [δ,minimumExceptionExponent]; positivity)
    have hφ : (0:ℝ)<(gap i).totient := by exact_mod_cast Nat.totient_pos.mpr hg
    have hle : ((gap i).totient:ℝ) ≤ (H:ℝ)+1 := by
      exact_mod_cast (Nat.totient_le (gap i)).trans (Nat.succ_le_of_lt i.isLt)
    apply one_div_lt_one_div_of_lt (by positivity)
    dsimp [minimumExceptionExponent]
    linarith only [hle,hφ]
  choose c hc hbounds using params
  obtain ⟨i₀,_,hminc⟩ := univ.exists_min_image c univ_nonempty
  let ε := c i₀*Real.log 2/2
  have hε : 0<ε := div_pos (mul_pos (hc _) (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨ε,4*((H:ℝ)+1),hε,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr hbounds,hlog.eventually_ge_atTop 1,
    (SieveCutoff.logLog_tendsto.const_mul_atTop (hc i₀)).eventually_ge_atTop (2*((H:ℝ)+2)),
    SieveCutoff.logLog_tendsto.eventually_ge_atTop 0,eventually_interval_scale (1+δ)]
    with X hbs hlogX hsize hll hscale
  let B (i : Fin (H+1)) := (range X).filter fun p => p.Prime ∧
    ((((p+gap i).primeFactors.filter fun q => gap i∣q+1).card):ℝ) ≤ c i*SieveCutoff.logLog X
  let A := {p : ℕ | p<X ∧ p.Prime ∧ ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
    ¬ManyTypeII k p (p/k+j) ((Real.log X)^ε)}
  have hsub : A ⊆ ((range (H+1) ∪ univ.biUnion B : Finset ℕ) : Set ℕ) := by
    rintro p ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,hbad⟩
    by_cases hsmall : p≤H
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hmod := Nat.mod_lt p (by omega : 0<k)
      let h := k*j-p%k
      have hkj := Nat.le_mul_of_pos_right k hj
      have hh : 0<h := by dsimp [h]; omega
      have hkH : k≤H := by dsimp [H]; omega
      have hhH : h≤H := by have := Nat.mul_le_mul hkK hjJ; dsimp [h,H]; omega
      have he : k*(p/k+j)=p+h := by
        rw [Nat.mul_add]; dsimp [h]; have := Nat.mod_add_div p k; omega
      let i : Fin (H+1) := ⟨h-1,by omega⟩
      have hi : gap i=h := by dsimp [gap,i]; omega
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_range.mpr hpX,hp,?_⟩⟩
      by_contra! hs
      rw [hi] at hs
      apply hbad (many_of_hits hp hk hkH (by omega) (by omega) he (by linarith) hsize ?_)
      exact (mul_le_mul_of_nonneg_right (hminc i (mem_univ _)) hll).trans_lt hs
  let W := (X:ℝ)*(Real.log X)^(-(1+δ))
  have hcard (i : Fin (H+1)) : ((B i).card:ℝ)≤3*W := by
    have he : {p : ℕ | p<X ∧ p.Prime ∧
      ((((p+gap i).primeFactors.filter fun q => gap i∣q+1).card):ℝ) ≤ c i*SieveCutoff.logLog X}
        = ((B i : Finset ℕ) : Set ℕ) := by ext; simp [B]
    have hb := hbs i
    rw [he,Set.ncard_coe_finset] at hb
    simpa only [W,mul_assoc] using hb
  have hcardA : A.ncard≤H+1+∑ i, (B i).card := calc
    _ ≤ _ := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ ≤ _ := card_union_le ..
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_biUnion_le _
  have hsum : (∑ i,((B i).card:ℝ)) ≤ ((H:ℝ)+1)*(3*W) := by
    simpa using Finset.sum_le_sum (s:=univ) (fun i _ => hcard i)
  change (A.ncard:ℝ)≤_
  have hcast : (A.ncard:ℝ)≤((H:ℝ)+1)+(∑ i,((B i).card:ℝ)) := by exact_mod_cast hcardA
  have hW : 1≤W := hscale
  calc
    _ ≤ ((H:ℝ)+1) + ((H:ℝ)+1)*(3*W) := hcast.trans (add_le_add_left hsum _)
    _ ≤ 4*((H:ℝ)+1)*W := by
      have hpos := mul_nonneg (show (0:ℝ)≤H+1 by positivity) (sub_nonneg.mpr hW)
      nlinarith only [hpos]
    _ = _ := by dsimp [W,δ,H]; ring

#print axioms simultaneous_fixed_window_typeII

/-- The exceptional proportion uses the multiplicity demanded at the
individual prime and is taken relative to the actual prime count. -/
noncomputable def fixedWindowTypeIIExceptionShare (K J : ℕ) (ε : ℝ) (X : ℕ) : ℝ :=
  (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k j : ℕ, 2≤k ∧ k≤K ∧ 0<j ∧ j≤J ∧
    ¬ManyTypeII k p (p/k+j) ((Real.log p)^ε)} : ℝ) /
    (((range X).filter Nat.Prime).card : ℝ)

theorem fixed_window_typeII_density_one (K J : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (fixedWindowTypeIIExceptionShare K J ε) atTop (nhds 0) := by
  classical
  obtain ⟨ε,C,hε,hC,hE⟩ := simultaneous_fixed_window_typeII K J
  let δ := minimumExceptionExponent (K*J+K)
  have hδ : 0<δ := by dsimp [δ,minimumExceptionExponent]; positivity
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨ε,hε,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h:=(fun X : ℕ => (4*C/Real.log 2)*(Real.log X)^(-δ))) ?_ ?_ ?_⟩
  · simpa using (tendsto_const_nhds (x:=4*C/Real.log 2)).mul ((tendsto_rpow_neg_atTop hδ).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun X => by unfold fixedWindowTypeIIExceptionShare; positivity
  filter_upwards [hE,eventually_ge_atTop (10:ℕ)] with X hcount hX
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have hlower := prime_count_interval_lower hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) :=
    (div_pos (mul_pos (by positivity) hXpos) hlog).trans_le hlower
  unfold fixedWindowTypeIIExceptionShare
  apply (div_le_iff₀ hpos).mpr
  apply le_trans _ (hcount.trans ?_)
  · apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    rintro p ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,hbad⟩
    refine ⟨hpX,hp,k,j,hk,hkK,hj,hjJ,?_⟩
    rintro ⟨W,hW,hrep⟩
    apply hbad ⟨W,le_trans ?_ hW,hrep⟩
    have hp' : (1:ℝ)≤p := by exact_mod_cast hp.pos
    have hpx : (p:ℝ)≤X := by exact_mod_cast hpX.le
    exact Real.rpow_le_rpow (Real.log_nonneg hp') (Real.log_le_log (by positivity) hpx) hε.le
  · have hw : 0≤(4*C/Real.log 2)*(Real.log X)^(-δ) := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left hlower hw)
    change C*X*(Real.log X)^(-(1+δ))≤_
    rw [show -(1+δ)=(-1:ℝ)+(-δ) by ring,Real.rpow_add hlog,Real.rpow_neg_one]
    apply le_of_eq
    field_simp

#print axioms fixed_window_typeII_density_one

end ErdosStraus.FourPrimeFixedWindow
