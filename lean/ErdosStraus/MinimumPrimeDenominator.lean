import ErdosStraus.ResidualGapFourUniform

namespace ErdosStraus.BinomialShift

open Filter Finset
open scoped Classical

/-- At least t distinct squarefree integral ratios complete the smallest
possible first denominator, the first integer strictly exceeding n/k. -/
def HasMinimalRatioCluster (k n : ℕ) (t : ℝ) : Prop :=
  ∃ D : Finset ℕ, t≤(D.card:ℝ) ∧ ∀ d∈D, 1<d ∧ Squarefree d ∧ d∣n/k+1 ∧
    ∃ y : ℕ, StrictRepresentation k n (n/k+1,y,d*y)

theorem minimal_ratio_cluster_iff {k n : ℕ} (hk : 0<k) (t : ℝ) :
    HasMinimalRatioCluster k n t ↔ HasExactRatioCluster k n (k-n%k) t := by
  have hmod := Nat.mod_lt n hk
  have he : k*(n/k+1)=n+(k-n%k) := by rw [Nat.mul_add,Nat.mul_one]; have := Nat.mod_add_div n k; omega
  constructor
  · exact fun h => ⟨n/k+1,by omega,he,h⟩
  · rintro ⟨T,_,hT,D,hs,hD⟩
    obtain rfl : T=n/k+1 := Nat.eq_of_mul_eq_mul_left hk (hT.trans he.symm)
    exact ⟨D,hs,hD⟩

/-- Sieve statement used to treat finitely many different minimal gaps. -/
def HasPrimeShiftFactorBounds : Prop :=
  ∀ h : ℕ, 0<h → ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ ∀ᶠ X : ℕ in atTop,
    (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
      ((((p+h).primeFactors.filter fun q => h∣q+1).card):ℝ) ≤ c*SieveCutoff.logLog X} : ℝ)
      ≤ 3*X*(Real.log X)^(-(1+δ))

private theorem minimal_clusters_of_many_hits {p k K X : ℕ} {c : ℝ}
    (hk : 0<k) (hkK : k≤K) (hp : K<p) (hX : 0<Real.log X)
    (hsize : 2*((K:ℝ)+2)≤c*SieveCutoff.logLog X)
    (hmass : c*SieveCutoff.logLog X<
      (((p+(k-p%k)).primeFactors.filter fun q => (k-p%k)∣q+1).card:ℝ)) :
    HasMinimalRatioCluster k p ((Real.log X)^(c*Real.log 2/2)) := by
  let s := k-p%k
  let m := ((p+s).primeFactors.filter fun q => s∣q+1).card
  change c*SieveCutoff.logLog X<(m:ℝ) at hmass
  have hmod := Nat.mod_lt p hk
  have he : p+s=k*(p/k+1) := by rw [Nat.mul_add,Nat.mul_one]; dsimp [s]; have := Nat.mod_add_div p k; omega
  have hs : s<p := (Nat.sub_le ..).trans_lt (hkK.trans_lt hp)
  have hkcard : k.primeFactors.card≤K+1 := by
    have hsub : k.primeFactors ⊆ range (K+1) := fun q hq =>
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hq).trans hkK))
    exact (card_le_card hsub).trans_eq (card_range _)
  have hKM : K+2≤m := by
    apply Nat.cast_le (α:=ℝ).mp
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) K]
  let L := m-(K+2)
  have hL : (L:ℝ)=(m:ℝ)-((K:ℝ)+2) := by dsimp [L]; rw [Nat.cast_sub hKM]; push_cast; rfl
  have h := exact_cluster_after_removing_numerator (L:=L) hs hk (by rw [he]; exact dvd_mul_right ..)
    (by change m-(K+2)+k.primeFactors.card<m; omega)
  apply (minimal_ratio_cluster_iff hk _).mpr (h.mono ?_)
  rw [← Real.rpow_natCast (2:ℝ) L,Real.rpow_def_of_pos hX,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp,hL]
  change SieveCutoff.logLog X*(c*Real.log 2/2)≤_
  have hh : c*SieveCutoff.logLog X/2≤(m:ℝ)-((K:ℝ)+2) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

/-- For every fixed K a single exceptional set of primes accounts for all
numerators through K, each at its own exact arithmetic minimum. -/
theorem simultaneous_minimal_first_at_uniform_exponent (K : ℕ) {δ : ℝ} (_hδ : 0<δ)
    (hf : ∀ h : ℕ, 0<h → h≤K+1 → ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        ((((p+h).primeFactors.filter fun q => h∣q+1).card):ℝ) ≤ c*SieveCutoff.logLog X} : ℝ)
        ≤ 3*X*(Real.log X)^(-(1+δ))) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
        ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-(1+δ)) := by
  classical
  let gap (i : Fin (K+1)) := i.val+1
  have params (i : Fin (K+1)) := hf (gap i) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
  choose c hc hbounds using params
  obtain ⟨i₀,_,hminc⟩ := univ.exists_min_image c univ_nonempty
  let ε := c i₀*Real.log 2/2
  have hε : 0<ε := div_pos (mul_pos (hc _) (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨ε,4*((K:ℝ)+1),hε,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_all.mpr hbounds,hlog.eventually_ge_atTop 1,
    (SieveCutoff.logLog_tendsto.const_mul_atTop (hc i₀)).eventually_ge_atTop (2*((K:ℝ)+2)),
    SieveCutoff.logLog_tendsto.eventually_ge_atTop 0,eventually_interval_scale (1+δ)]
    with X hbs hlogX hsize hll hsc
  let B (i : Fin (K+1)) := (range X).filter fun p => p.Prime ∧
    ((((p+gap i).primeFactors.filter fun q => gap i∣q+1).card):ℝ) ≤ c i*SieveCutoff.logLog X
  let A := {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
    ¬HasMinimalRatioCluster k p ((Real.log X)^ε)}
  have hsub : A ⊆ ((range (K+1) ∪ univ.biUnion B : Finset ℕ) : Set ℕ) := by
    rintro p ⟨hpX,hp,k,hk,hkK,hbad⟩
    by_cases hsmall : p≤K
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hmod := Nat.mod_lt p hk
      let i : Fin (K+1) := ⟨k-p%k-1,by omega⟩
      have hi : gap i=k-p%k := by dsimp [gap,i]; omega
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨i,mem_univ _,mem_filter.mpr ⟨mem_range.mpr hpX,hp,?_⟩⟩
      by_contra! hh
      rw [hi] at hh
      apply hbad (minimal_clusters_of_many_hits hk hkK (by omega) (by linarith) hsize ?_)
      exact (mul_le_mul_of_nonneg_right (hminc i (mem_univ _)) hll).trans_lt hh
  let W := (X:ℝ)*(Real.log X)^(-(1+δ))
  have hcard (i : Fin (K+1)) : ((B i).card:ℝ)≤3*W := by
    have he : {p : ℕ | p<X ∧ p.Prime ∧
      ((((p+gap i).primeFactors.filter fun q => gap i∣q+1).card):ℝ) ≤ c i*SieveCutoff.logLog X}
        = ((B i : Finset ℕ) : Set ℕ) := by ext; simp [B]
    have hi := hbs i
    rw [he,Set.ncard_coe_finset] at hi
    simpa only [W,mul_assoc] using hi
  have hcardA : A.ncard≤K+1+∑ i, (B i).card := calc
    _ ≤ _ := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
    _ ≤ _ := card_union_le ..
    _ ≤ _ := by rw [card_range]; exact Nat.add_le_add_left card_biUnion_le _
  have hsum : (∑ i,((B i).card:ℝ)) ≤ ((K:ℝ)+1)*(3*W) := by
    simpa using Finset.sum_le_sum (s:=univ) (fun i _ => hcard i)
  change (A.ncard:ℝ)≤_
  have hcast : (A.ncard:ℝ)≤((K:ℝ)+1)+(∑ i,((B i).card:ℝ)) := by exact_mod_cast hcardA
  have hs : 1≤W := hsc
  calc
    _ ≤ ((K:ℝ)+1) + ((K:ℝ)+1)*(3*W) := hcast.trans (add_le_add_left hsum _)
    _ ≤ 4*((K:ℝ)+1)*W := by
      have hpos := mul_nonneg (show (0:ℝ)≤K+1 by positivity) (sub_nonneg.mpr hs)
      nlinarith only [hpos]
    _ = _ := by dsimp [W]; ring

/-- The per-gap exponents can always be unified by taking the least of
the finitely many applicable positive exponents. -/
theorem simultaneous_minimal_first_of_prime_factor_sieve (K : ℕ) (hf : HasPrimeShiftFactorBounds) :
    ∃ ε δ C : ℝ, 0<ε ∧ 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
        ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-(1+δ)) := by
  classical
  have params (i : Fin (K+1)) := hf (i.val+1) (Nat.succ_pos _)
  choose c δ hc hδ hb using params
  obtain ⟨i₀,_,hmin⟩ := univ.exists_min_image δ univ_nonempty
  obtain ⟨ε,C,he,hC,hh⟩ := simultaneous_minimal_first_at_uniform_exponent K (hδ i₀) (by
    intro h hh hle
    let i : Fin (K+1) := ⟨h-1,by omega⟩
    have hi : i.val+1=h := by dsimp [i]; omega
    refine ⟨c i,hc i,?_⟩
    have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hb i,hlog.eventually_ge_atTop 1] with X hx hX
    rw [hi] at hx
    apply hx.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hmin i (mem_univ i)]))
  exact ⟨ε,δ i₀,C,he,hδ i₀,hC,hh⟩

#print axioms minimal_ratio_cluster_iff
#print axioms simultaneous_minimal_first_at_uniform_exponent
#print axioms simultaneous_minimal_first_of_prime_factor_sieve

end ErdosStraus.BinomialShift
