import ErdosStraus.RatioClusters
import ErdosStraus.Five997
import ErdosStraus.LogarithmicPrimeProgressions
import ErdosStraus.QuadraticWitness

namespace ErdosStraus.BinomialShift

open Finset Filter
open scoped Classical

/-- For the least possible first term on the residual prime class, every prime
factor of n+4 congruent to three modulo four is an independent hit. -/
theorem gap_four_cluster_of_prime_factors {n L : ℕ} (hn : 4<n) (hd : 5∣n+4)
    (hL : L<((n+4).primeFactors.filter (fun q => q%4=3)).card) :
    HasExactRatioCluster 5 n 4 ((2:ℝ)^L) := by
  have hs : ((n+4).primeFactors.filter fun q => q%4=3) ⊆ shiftPrimeHits 5 n 4 (n+4) := by
    intro q hq
    obtain ⟨hm,hr⟩ := mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hm)),
      hp,?_,by omega,Nat.dvd_of_mem_primeFactors hm⟩
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
    omega
  have h := exact_ratio_cluster_of_shift_hits {4} 5 n (n+4) L (by decide) (by omega)
    (by simpa using And.intro hn hd)
    (by simpa using hL.trans_le (card_le_card hs))
  simpa using h

/-- Transfer a relative-prime sieve estimate at gap four to an exceptional
count for the exact least first denominator at the actual residual primes. -/
theorem five_residual_exact_gap_of_few_shifted_factors
    (hf : ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        ((((p+4).primeFactors.filter fun q => q%4=3).card):ℝ) ≤ c*SieveCutoff.logLog X} : ℝ)
          ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ))) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ p ≡ 1 [MOD B5] ∧
        ¬HasExactRatioCluster 5 p 4 ((Real.log X)^ε)} : ℝ)
          ≤ 3*X*(Real.log X)^(-(1+1/256:ℝ)) := by
  obtain ⟨c,hc,hf⟩ := hf
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 2/2,by positivity,?_⟩
  filter_upwards [hf,(SieveCutoff.logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℕ)] with X hbound hlarge hX
  apply le_trans _ hbound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((Finset.range X).finite_toSet.subset fun p hp =>
    Finset.mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hmod,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! h
  have h5 : p ≡ 1 [MOD 5] := hmod.of_dvd (by decide +kernel : 5∣B5)
  have hr : p%5=1 := h5
  have hp2 := hp.two_le
  let m := ((p+4).primeFactors.filter fun q => q%4=3).card
  change c*SieveCutoff.logLog X<(m:ℝ) at h
  have hm : 1<m := by
    by_contra! he
    have hh : (m:ℝ)≤1 := by exact_mod_cast he
    linarith
  have hL : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤m)]; simp
  have hh := gap_four_cluster_of_prime_factors (n:=p) (L:=m-1) (by omega) (by omega)
    (by change m-1<m; omega)
  apply hbad (hh.mono ?_)
  rw [← Real.rpow_natCast (2:ℝ) (m-1),Real.rpow_def_of_pos (Real.log_pos (by exact_mod_cast hX)),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp,hL]
  change SieveCutoff.logLog X * (c*Real.log 2/2) ≤ _
  have hscale : c*SieveCutoff.logLog X/2≤(m:ℝ)-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hscale htwo.le]

/-- Refine a reduced progression by adjoining any prescribed number of
independent hit primes for a fixed positive gap. -/
private theorem many_hit_subprogression (Q a k h J : ℕ) (hQ : 0<Q) (ha : a<Q)
    (hunit : a.Coprime Q) (hk : 0<k) (hh : 0<h) :
    ∃ M b : ℕ, 0<M ∧ b<M ∧ b.Coprime M ∧ Q∣M ∧ b ≡ a [MOD Q] ∧
      ∃ Z : ℕ, ∀ n : ℕ, n ≡ b [MOD M] → J≤(shiftPrimeHits k n h Z).card := by
  induction J with
  | zero => exact ⟨Q,a,hQ,ha,hunit,dvd_refl _,Nat.ModEq.refl _,0,by simp⟩
  | succ J ih =>
    obtain ⟨M,b,hM,hb,hbu,hQM,hba,Z,hZ⟩ := ih
    letI : NeZero h := ⟨hh.ne'⟩
    obtain ⟨q,hqbig,hq,hqmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      (show IsUnit (-1:ZMod h) by simp) (max (max M k) (max Z h))
    have hMq : M<q := ((le_max_left ..).trans (le_max_left ..)).trans_lt hqbig
    have hkq : k<q := ((le_max_right ..).trans (le_max_left ..)).trans_lt hqbig
    have hZq : Z<q := ((le_max_left ..).trans (le_max_right ..)).trans_lt hqbig
    have hhq : h<q := ((le_max_right ..).trans (le_max_right ..)).trans_lt hqbig
    have hco : M.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun h => hMq.not_ge (Nat.le_of_dvd hM h))).symm
    let u := Nat.chineseRemainder hco b (q-h)
    have huq : (q-h).Coprime q := (hq.coprime_iff_not_dvd.mpr (fun hd =>
      (show q-h<q by omega).not_ge (Nat.le_of_dvd (by omega) hd))).symm
    have hu : u.val.Coprime (M*q) := Nat.coprime_mul_iff_right.mpr
      ⟨coprime_congr_left u.property.1 hbu,coprime_congr_left u.property.2 huq⟩
    refine ⟨M*q,u.val,Nat.mul_pos hM hq.pos,Nat.chineseRemainder_lt_mul hco _ _ hM.ne' hq.ne_zero,
      hu,hQM.trans (dvd_mul_right ..),(u.property.1.of_dvd hQM).trans hba,q,?_⟩
    intro n hnu
    have hn := (hnu.of_mul_right q).trans u.property.1
    have hqn := ((hnu.of_mul_left M).trans u.property.2).add_right h
    have hqh : h∣q+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [hqmod]; ring)
    have hqn' : q∣n+h := Nat.modEq_zero_iff_dvd.mp
      ((show q-h+h=q by omega) ▸ hqn |>.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
    let V := shiftPrimeHits k n h Z
    have hsub : insert q V ⊆ shiftPrimeHits k n h q := by
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),hq,
          fun hd => hkq.not_ge (Nat.le_of_dvd hk hd),hqh,hqn'⟩
      · obtain ⟨hl,hr⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hl; omega),hr⟩
    have hnot : q∉V := fun hq' => hZq.not_ge (Nat.lt_succ_iff.mp
      (mem_range.mp (mem_filter.mp hq').1))
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hcard
    exact (Nat.succ_le_succ (hZ n hn)).trans hcard

/-- Every admissible reduced progression contains a reduced subprogression
on which every sufficiently large member admits 2^L strict squarefree-ratio
completions at exactly T=(n+h)/k. -/
theorem prescribed_gap_subprogression (Q a k h L : ℕ) (hQ : 0<Q) (ha : a<Q)
    (hunit : a.Coprime Q) (hk : 0<k) (hh : 0<h) (hkQ : k∣Q) (hbase : k∣a+h) :
    ∃ M b : ℕ, 0<M ∧ b<M ∧ b.Coprime M ∧ Q∣M ∧ b ≡ a [MOD Q] ∧
      ∀ n : ℕ, h<n → n ≡ b [MOD M] → HasExactRatioCluster k n h ((2:ℝ)^L) := by
  obtain ⟨M,b,hM,hb,hbu,hQM,hba,Z,hZ⟩ := many_hit_subprogression Q a k h (L+1) hQ ha hunit hk hh
  refine ⟨M,b,hM,hb,hbu,hQM,hba,?_⟩
  intro n hn hnb
  have hna := ((hnb.of_dvd hQM).trans hba).of_dvd hkQ
  have hd : k∣n+h := Nat.modEq_zero_iff_dvd.mp ((hna.add_right h).trans
    (Nat.modEq_zero_iff_dvd.mpr hbase))
  simpa using exact_ratio_cluster_of_shift_hits {h} k n Z L hk (by omega)
    (by simpa using And.intro hn hd) (by simpa using hZ n hnb)

/-- With any fixed multiplicity threshold, the actual residual primes for
5/p realizing that threshold at the smallest first denominator have
reciprocal mass of order at least log log X. -/
theorem residual_gap_four_prime_mass (L : ℕ) : ∃ δ : ℝ, 0<δ ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
    δ*SieveCutoff.logLog X ≤ ∑ p∈range (X+1), reciprocalOn
      (fun n => n.Prime ∧ B<n ∧ n ≡ 1 [MOD B5] ∧ HasExactRatioCluster 5 n 4 ((2:ℝ)^L)) p := by
  obtain ⟨M,b,hM,hb,hbu,hQM,hba,hr⟩ := prescribed_gap_subprogression B5 1 5 4 L
    (by decide +kernel) (by decide +kernel) (by simp) (by decide) (by decide)
    (by decide +kernel) (by decide)
  refine ⟨(32*(M:ℝ))⁻¹,by positivity,?_⟩
  intro B
  filter_upwards [PrimeHarmonic.eventually_classReciprocal M b (max B 4) hM hb hbu] with X h
  rw [←div_eq_inv_mul]
  apply h.trans
  unfold PrimeHarmonic.classReciprocal
  apply sum_le_sum
  intro p _
  unfold reciprocalOn
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨hp,hlarge,hpb⟩ := h1
    have hc : p ≡ b [MOD M] := hpb.trans (Nat.mod_eq_of_lt hb).symm
    exact False.elim (h2 ⟨hp,(le_max_left ..).trans_lt hlarge,(hc.of_dvd hQM).trans hba,
      hr p ((le_max_right ..).trans_lt hlarge) hc⟩)
  · positivity
  · rfl

#print axioms five_residual_exact_gap_of_few_shifted_factors
#print axioms prescribed_gap_subprogression
#print axioms residual_gap_four_prime_mass

end ErdosStraus.BinomialShift
