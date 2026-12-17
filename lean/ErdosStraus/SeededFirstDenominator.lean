import ErdosStraus.SeedRatioBlocks

namespace ErdosStraus.BinomialShift

open Finset Filter Polynomial

/-- The positive gap s has a squarefree seed with at most R prime factors.
The seed and first denominator may both vary with the input. -/
def HasExactRatioSeed (k n s R : ℕ) : Prop :=
  ∃ T D : ℕ, k*T=n+s ∧ 1<D ∧ Squarefree D ∧ D∣T ∧ s∣D+1 ∧ D.primeFactors.card≤R

private theorem squarefree_family_card (N : ℕ) (hN : 0<N) (W : Finset ℕ)
    (hf : ∀ u∈W, Squarefree u ∧ u∣N) : W.card ≤ 2^N.primeFactors.card := by
  classical
  have hi : (W.image Nat.primeFactors).card=W.card := card_image_of_injOn (by
    intro u hu v hv he
    exact (Nat.prod_primeFactors_of_squarefree (hf u hu).1).symm.trans
      ((congrArg (fun U : Finset ℕ => ∏ p∈U,p) he).trans (Nat.prod_primeFactors_of_squarefree (hf v hv).1)))
  rw [←hi,←card_powerset]
  apply card_le_card
  intro _ h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (Nat.primeFactors_mono (hf u hu).2 hN.ne')

private theorem seed_power_bound (k n s R : ℕ) (hk : 0<k) (hs : 0<s) (hn : s<n)
    {t : ℝ} (hraw : HasExactRatioCluster 1 (n+s-1) 1 t)
    (hseed : HasExactRatioSeed k n s R) :
    ∃ L : ℕ, HasExactRatioCluster k n s ((2:ℝ)^L) ∧
      t ≤ (2:ℝ)^(k.primeFactors.card+s.primeFactors.card+R+s*s.totient) *
        ((2:ℝ)^L)^(s*s.totient) := by
  classical
  obtain ⟨T,D,heq,hD,hsq,hd,hminus,hR⟩ := hseed
  have hT : 0<T := Nat.pos_of_ne_zero (by intro h; simp [h] at heq; omega)
  obtain ⟨N,_,hN,W,hW,hr⟩ := hraw
  have hNT : N=n+s := by omega
  have hcard := squarefree_family_card N (by omega) W (fun u hu => ⟨(hr u hu).2.1,(hr u hu).2.2.1⟩)
  let S := T.primeFactors \ (s.primeFactors ∪ D.primeFactors)
  let m := s*s.totient
  have hm : 0<m := Nat.mul_pos hs (Nat.totient_pos.mpr hs)
  let L := S.card/m
  have hLm : m*L≤S.card := Nat.mul_div_le .. 
  have hrest : S.card < L*m+m := by
    have h := Nat.mod_add_div S.card m
    have h' := Nat.mod_lt S.card hm
    dsimp [L]
    rw [Nat.mul_comm (S.card/m) m]
    omega
  have countT : T.primeFactors.card≤S.card+s.primeFactors.card+D.primeFactors.card := by
    have h : T.primeFactors.card ≤ S.card+(s.primeFactors∪D.primeFactors).card := card_le_card_sdiff_add_card
    have := card_union_le s.primeFactors D.primeFactors
    omega
  have countN : N.primeFactors.card≤k.primeFactors.card+T.primeFactors.card := by
    rw [hNT,←heq,Nat.primeFactors_mul hk.ne' hT.ne']
    exact card_union_le .. 
  refine ⟨L,seed_cluster_from_primes hs hn hT heq hD hsq hd hminus hLm,?_⟩
  calc
    t ≤ (W.card:ℝ) := hW
    _ ≤ (2:ℝ)^N.primeFactors.card := by exact_mod_cast hcard
    _ ≤ (2:ℝ)^(k.primeFactors.card+s.primeFactors.card+R+m+L*m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_add,pow_mul]

private theorem seed_abundance_of_raw (k s R : ℕ) (f : ℕ → ℕ) (hk : 0<k) (hs : 0<s)
    (hf : ∀ j, s<f j) {H : ℝ}
    (raw : LogAbundance (fun j => HasExactRatioCluster 1 (f j+s-1) 1) H) :
    LogAbundance (fun j t => HasExactRatioSeed k (f j) s R → HasExactRatioCluster k (f j) s t) H := by
  obtain ⟨e,he,C,hC,hex⟩ := raw
  let m := s*s.totient
  let K : ℝ := (2:ℝ)^(k.primeFactors.card+s.primeFactors.card+R+m)
  have hm : 0<m := Nat.mul_pos hs (Nat.totient_pos.mpr hs)
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  let e' := e/(2*(m:ℝ))
  have hhalf : 0<e/2 := half_pos he
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨e',by dsimp [e']; positivity,C,hC,?_⟩
  filter_upwards [hex,ht.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hhalf).comp ht).eventually_ge_atTop K] with X hx hpos hK
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun j hj => mem_range.mpr hj.1)
  intro j hj
  refine ⟨hj.1,fun hc => hj.2 (fun hseed => ?_)⟩
  obtain ⟨L,hL,hbound⟩ := seed_power_bound k (f j) s R hk hs (hf j) hc hseed
  apply hL.mono
  let x := Real.log (X:ℝ)
  change 0<x at hpos
  change K≤x^(e/2) at hK
  change x^e≤K*((2:ℝ)^L)^m at hbound
  have hprod : x^(e/2)*x^(e/2) ≤ x^(e/2)*((2:ℝ)^L)^m := by
    rw [←Real.rpow_add hpos]
    rw [show e/2+e/2=e by ring]
    exact hbound.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  have hp := le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos hpos _)
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hpos.le _) (by positivity) hm.ne').mp
  rw [← Real.rpow_natCast,←Real.rpow_mul hpos.le]
  simpa [e',show e/(2*(m:ℝ))*m=e/2 by field_simp] using hp

/-- On every polynomial progression, all but O(X/(log X)^(1/(64 deg P)))
indices either lack a seed of the indicated complexity or have a power of
log X many distinct squarefree completion ratios at this exact gap. -/
theorem polynomial_seed_amplification (P : Polynomial ℤ) (k A M s R : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M) (hs : 0<s) :
    LogAbundance (fun j t =>
      let n := (P.eval ((A+M*j:ℕ):ℤ)).toNat
      HasExactRatioSeed k n s R → HasExactRatioCluster k n s t) (1/(64*(P.natDegree:ℝ))) := by
  let Q := P+C ((s:ℤ)-1)
  have hpos := P.natDegree_pos_iff_degree_pos.mp hdeg
  have hconst (c : ℤ) : (C c).degree < P.degree := degree_C_le.trans_lt hpos
  have hQ : Q.natDegree=P.natDegree := natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt (hconst _))
  have lQ : 0<Q.leadingCoeff := by
    dsimp only [Q]
    rwa [add_comm,leadingCoeff_add_of_degree_lt (hconst _)]
  have hbig : 0<(P-C (s:ℤ)).leadingCoeff := by rwa [leadingCoeff_sub_of_degree_lt (hconst _)]
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_pos_polynomial _ hbig)
  let x (j : ℕ) := A+M*(J+j)
  let f (j : ℕ) := (P.eval (x j:ℤ)).toNat
  have habove (j : ℕ) : (s:ℤ)<P.eval (x j:ℤ) := by
    have hj := hJ (x j) ((Nat.le_add_right J j).trans
      ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left ..)))
    simpa using hj
  have hf (j : ℕ) : s<f j := by
    have := habove j
    dsimp [f]; omega
  have raw := all_degrees_exact_first_denominator Q 1 (A+M*J) M 1 (hQ ▸ hdeg) lQ
    (by decide) hM (one_dvd _) (fun _ => one_dvd _)
  have eval (j : ℕ) : (Q.eval (((A+M*J)+M*j:ℕ):ℤ)).toNat=f j+s-1 := by
    rw [show A+M*J+M*j=x j by dsimp [x]; ring]
    have := habove j
    simp only [Q,eval_add,eval_C,f]
    omega
  simp_rw [eval,hQ] at raw
  exact logAbundance_of_tail (J:=J) (seed_abundance_of_raw k s R f hk hs hf raw)

/-- A seed of arbitrary size and factorization suffices at each index.
For every polynomial progression the possible failures of amplification
have cardinality O(X/(log X)^(1/(64 deg P))). -/
theorem polynomial_amplifies_any_seed (P : Polynomial ℤ) (k A M s : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M) (hs : 0<s) :
    LogAbundance (fun j t =>
      let n := (P.eval ((A+M*j:ℕ):ℤ)).toNat
      (∃ T D : ℕ, k*T=n+s ∧ 1<D ∧ Squarefree D ∧ D∣T ∧ s∣D+1) →
        HasExactRatioCluster k n s t) (1/(64*(P.natDegree:ℝ))) := by
  apply (polynomial_seed_amplification P k A M s (s*s.totient) hdeg hl hk hM hs).mono
  intro j t hw
  dsimp only
  rintro ⟨T,D,hT,hD,hsq,hd,hminus⟩
  obtain ⟨E,hE,hlarge,hsquare,hcon,hcard⟩ := small_squarefree_seed hs hD hsq hminus
  exact hw ⟨T,E,hT,hlarge,hsquare,hE.trans hd,hcon,hcard⟩

/-- A single residue check gives a seed on the entire progression, so that
the premise in polynomial_seed_amplification can be discharged uniformly. -/
theorem polynomial_exact_gap_of_fixed_seed (P : Polynomial ℤ) (k A M s D : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M) (hs : 0<s)
    (hD : 1<D) (hsq : Squarefree D) (hminus : s∣D+1)
    (hstep : k*D∣M) (hbase : ((k*D:ℕ):ℤ)∣P.eval (A:ℤ)+(s:ℤ)) :
    LogAbundance (fun j => HasExactRatioCluster k (P.eval ((A+M*j:ℕ):ℤ)).toNat s) (1/(64*(P.natDegree:ℝ))) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_pos_polynomial P hl)
  let x (j : ℕ) := A+M*(J+j)
  have hpos (j : ℕ) : 0<P.eval (x j:ℤ) := hJ (x j) ((Nat.le_add_right J j).trans
    ((Nat.le_mul_of_pos_left _ hM).trans (Nat.le_add_left ..)))
  have raw := polynomial_seed_amplification P k (A+M*J) M s D.primeFactors.card hdeg hl hk hM hs
  have hx (j : ℕ) : A+M*J+M*j=x j := by dsimp [x]; ring
  simp_rw [hx] at raw
  apply logAbundance_of_tail (J:=J)
  apply raw.mono
  intro j _ hw
  apply hw
  let v : ℤ := (x j:ℕ)
  have hdiff : ((k*D:ℕ):ℤ) ∣ v-A := by
    simpa [v,x] using dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hstep) ((J+j:ℕ):ℤ)
  have hbase' := dvd_add (hdiff.trans (Polynomial.sub_dvd_eval_sub v (A:ℤ) P)) hbase
  have hdiv : k*D∣(P.eval v).toNat+s := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add,Int.toNat_of_nonneg (hpos j).le]
    convert hbase' using 1
    ring
  obtain ⟨z,hz⟩ := hdiv
  exact ⟨D*z,D,by rw [←Nat.mul_assoc]; exact hz.symm,hD,hsq,dvd_mul_right ..,hminus,le_rfl⟩

#print axioms polynomial_seed_amplification
#print axioms polynomial_amplifies_any_seed
#print axioms polynomial_exact_gap_of_fixed_seed

end ErdosStraus.BinomialShift
