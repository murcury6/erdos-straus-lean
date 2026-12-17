import ErdosStraus.ResidualGapFour

namespace ErdosStraus.BinomialShift

open Finset Filter
open scoped Classical

/-- Removing the prime factors of the numerator loses at most omega(k)
possible independent squarefree-ratio factors. -/
theorem exact_cluster_after_removing_numerator {n k h L : ℕ} (hn : h<n)
    (hk : 0<k) (hd : k∣n+h)
    (hL : L+k.primeFactors.card<((n+h).primeFactors.filter fun q => h∣q+1).card) :
    HasExactRatioCluster k n h ((2:ℝ)^L) := by
  let S := (n+h).primeFactors.filter fun q => h∣q+1
  have hs : S ⊆ shiftPrimeHits k n h (n+h) ∪ k.primeFactors := by
    intro q hq
    obtain ⟨hm,hr⟩ := mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hm
    by_cases hqk : q∣k
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hqk,hk.ne'⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_mem_primeFactors hm)),hp,hqk,hr,Nat.dvd_of_mem_primeFactors hm⟩)
  have hcard := (card_le_card hs).trans (card_union_le ..)
  change L+k.primeFactors.card<S.card at hL
  simpa using exact_ratio_cluster_of_shift_hits {h} k n (n+h) L hk (by omega)
    (by simpa using And.intro hn hd) (by simpa using (show L<(shiftPrimeHits k n h (n+h)).card by omega))

theorem gap_four_cluster_after_removing_numerator {n k L : ℕ} (hn : 4<n)
    (hk : 0<k) (hd : k∣n+4)
    (hL : L+k.primeFactors.card<((n+4).primeFactors.filter fun q => q%4=3).card) :
    HasExactRatioCluster k n 4 ((2:ℝ)^L) := by
  apply exact_cluster_after_removing_numerator hn hk hd
  simpa only [show (fun q : ℕ => 4∣q+1) = (fun q : ℕ => q%4=3) by funext q; apply propext; omega]
    using hL

private theorem two_pow_prime_factor_count {k : ℕ} (hk : 0<k) : 2^k.primeFactors.card ≤ k := by
  calc
    _ = ∏ _q∈k.primeFactors, 2 := by simp
    _ ≤ ∏ q∈k.primeFactors, q := Finset.prod_le_prod' fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
    _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)

/-- One exceptional set suffices for all numerators k up to a power of log X.
Whenever k divides p+4, the fraction k/p has many completions at (p+4)/k. -/
theorem growing_numerators_exact_gap_of_few_shifted_factors
    (hf : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        ((((p+4).primeFactors.filter fun q => q%4=3).card):ℝ) ≤ c*SieveCutoff.logLog X} : ℝ)
          ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ))) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ 4<p ∧ ∃ k : ℕ, 0<k ∧ k∣p+4 ∧
        (k:ℝ)≤(Real.log X)^ε ∧ ¬HasExactRatioCluster k p 4 ((Real.log X)^ε)} : ℝ)
          ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ)) := by
  obtain ⟨c,hc,hf⟩ := hf
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 2/4,by positivity,?_⟩
  filter_upwards [hf,(SieveCutoff.logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop 4,
    eventually_gt_atTop (1:ℕ)] with X hbound hlarge hX
  apply le_trans _ hbound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((Finset.range X).finite_toSet.subset fun p hp =>
    Finset.mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hp4,k,hk,hd,hks,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! h
  let m := ((p+4).primeFactors.filter fun q => q%4=3).card
  let t := k.primeFactors.card
  change c*SieveCutoff.logLog X<(m:ℝ) at h
  have hlogX := Real.log_pos (by exact_mod_cast hX : (1:ℝ)<X)
  have hpow : (2:ℝ)^t≤(k:ℝ) := by exact_mod_cast two_pow_prime_factor_count hk
  have hlog := Real.log_le_log (by positivity) (hpow.trans hks)
  rw [Real.log_pow,Real.log_rpow hlogX] at hlog
  change (t:ℝ)*Real.log 2≤(c*Real.log 2/4)*SieveCutoff.logLog X at hlog
  have ht : (t:ℝ)≤c*SieveCutoff.logLog X/4 :=
    (mul_le_mul_iff_left₀ htwo).mp (by linarith only [hlog])
  have htm : t+1≤m := by
    apply Nat.cast_le (α:=ℝ).mp
    push_cast
    linarith
  let L := m-(t+1)
  have hL : (L:ℝ)=(m:ℝ)-((t:ℝ)+1) := by dsimp [L]; rw [Nat.cast_sub htm]; push_cast; rfl
  have hcL := gap_four_cluster_after_removing_numerator (n:=p) (k:=k) (L:=L) hp4 hk hd
    (by change m-(t+1)+t<m; omega)
  apply hbad (hcL.mono ?_)
  rw [← Real.rpow_natCast (2:ℝ) L,Real.rpow_def_of_pos hlogX,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp,hL]
  change SieveCutoff.logLog X*(c*Real.log 2/4)≤_
  have hscale : c*SieveCutoff.logLog X/4≤(m:ℝ)-((t:ℝ)+1) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hscale htwo.le]

#print axioms growing_numerators_exact_gap_of_few_shifted_factors

end ErdosStraus.BinomialShift
