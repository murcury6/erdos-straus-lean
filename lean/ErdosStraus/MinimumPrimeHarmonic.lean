import ErdosStraus.MinimumPrimeProportion
import ErdosStraus.LogarithmicPrimeProgressions

namespace ErdosStraus.BinomialShift

open Filter Finset
open scoped Classical

/-- The threshold is given by the individual prime, and applies to every
numerator through K. -/
def MinimalClustersAt (K : ℕ) (ε : ℝ) (p : ℕ) : Prop :=
  ∀ k, 0<k → k≤K → HasMinimalRatioCluster k p ((Real.log p)^ε)

private theorem reciprocal_nonneg (P : ℕ → Prop) (p : ℕ) : 0≤reciprocalOn P p := by
  unfold reciprocalOn
  split <;> positivity

private theorem summable_dyadic_blocks {v : ℕ → ℝ} (hv : ∀ n, 0≤v n)
    (hs : Summable fun d : ℕ => ∑ n∈Ico (2^d) (2^(d+1)), v n) : Summable v := by
  let b (d : ℕ) := ∑ n∈Ico (2^d) (2^(d+1)), v n
  have he (d : ℕ) : ∑ n∈range (2^d),v n = v 0 + ∑ i∈range d,b i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [←sum_range_add_sum_Ico v (show 2^d≤2^(d+1) by rw [pow_succ]; omega),
        ih,sum_range_succ,add_assoc]
  apply summable_of_sum_range_le (c:=v 0+∑' d,b d) hv
  intro n
  apply (sum_le_sum_of_subset_of_nonneg (range_mono n.lt_two_pow_self.le) (fun i _ _ => hv i)).trans
  rw [he]
  exact add_le_add_left (hs.sum_le_tsum _ (fun i _ => sum_nonneg fun n _ => hv n)) _

/-- Only a finite total reciprocal weight of primes fails the local
polylogarithmic threshold at one or more of the least first denominators. -/
theorem summable_minimal_prime_exceptions_of_factor_sieve (K : ℕ) (hf : HasPrimeShiftFactorBounds) :
    ∃ ε : ℝ, 0<ε ∧ Summable (reciprocalOn fun p => p.Prime ∧ ¬MinimalClustersAt K ε p) := by
  classical
  obtain ⟨ε,δ,C,he,hd,_,hh⟩ := simultaneous_minimal_first_of_prime_factor_sieve K hf
  obtain ⟨D,hD⟩ := eventually_atTop.mp hh
  let bad (p : ℕ) := p.Prime ∧ ¬MinimalClustersAt K ε p
  let v := reciprocalOn bad
  have hv : ∀ n,0≤v n := reciprocal_nonneg _
  refine ⟨ε,he,summable_dyadic_blocks hv ?_⟩
  let a := 1+δ
  have ha : -a < -1 := by dsimp [a]; linarith
  have hser := (summable_nat_add_iff (f:=fun d : ℕ => (d:ℝ)^(-a)) 1).mpr
    (Real.summable_nat_rpow.mpr ha)
  apply (hser.mul_left (2*C*(Real.log 2)^(-a))).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop D] with d hd
  let X := 2^(d+1)
  let S := (Ico (2^d) X).filter bad
  have hDX : D≤X := hd.trans (d.lt_succ_self.le.trans (d+1).lt_two_pow_self.le)
  have hcard : (S.card:ℝ)≤C*X*(Real.log X)^(-a) := by
    apply le_trans _ (hD X hDX)
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    intro p hp
    obtain ⟨hI,hpPrime,hfail⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hI
    by_contra! hexc
    apply hfail
    intro k hk hkK
    have hx : HasMinimalRatioCluster k p ((Real.log X)^ε) := by
      by_contra hno
      exact hexc ⟨hhi,hpPrime,k,hk,hkK,hno⟩
    have hp1 : 1≤p := (Nat.one_le_two_pow (n:=d)).trans hlo
    have ht : (Real.log p)^ε≤(Real.log X)^ε := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hp1))
      (Real.log_le_log (by exact_mod_cast (show 0<p by omega)) (by exact_mod_cast hhi.le)) he.le
    exact (minimal_ratio_cluster_iff hk _).mpr (((minimal_ratio_cluster_iff hk _).mp hx).mono ht)
  have hs : (∑ p∈Ico (2^d) X,v p) = ∑ p∈S,1/(p:ℝ) := by simp [S,v,reciprocalOn,sum_filter]
  have hmass : (∑ p∈S,1/(p:ℝ)) ≤ (S.card:ℝ)/(2:ℝ)^d := calc
    _ ≤ ∑ _p∈S,1/(2:ℝ)^d := sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1)
    _ = _ := by simp; ring
  rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun p _ => hv p)]
  change (∑ p∈Ico (2^d) X,v p)≤_
  rw [hs]
  apply hmass.trans ((div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  dsimp only [X]
  push_cast
  rw [Real.log_pow,Real.mul_rpow (by positivity) h2.le,pow_succ]
  field_simp
  push_cast
  ring

/-- Fraction of the reciprocal weight in a reduced prime progression carried
by primes whose own local threshold holds for all numerators through K. -/
noncomputable def minimalPrimeHarmonicShare (K : ℕ) (ε : ℝ) (Q a B X : ℕ) : ℝ :=
  (∑ p∈range (X+1),reciprocalOn (fun p => p.Prime ∧ B<p ∧ p%Q=a ∧ MinimalClustersAt K ε p) p) /
    PrimeHarmonic.classReciprocal Q a B X

/-- Relative reciprocal density one in every reduced prime progression, for
one positive exponent independent of the modulus, class, and finite cutoff. -/
theorem minimal_prime_harmonic_density_of_factor_sieve (K : ℕ) (hf : HasPrimeShiftFactorBounds) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Q a B : ℕ, 0<Q → a<Q → a.Coprime Q →
      Tendsto (minimalPrimeHarmonicShare K ε Q a B) atTop (nhds 1) := by
  classical
  obtain ⟨ε,he,hs⟩ := summable_minimal_prime_exceptions_of_factor_sieve K hf
  refine ⟨ε,he,?_⟩
  intro Q a B hQ ha hco
  let D := PrimeHarmonic.classReciprocal Q a B
  let good (p : ℕ) := p.Prime ∧ B<p ∧ p%Q=a ∧ MinimalClustersAt K ε p
  let N (X : ℕ) := ∑ p∈range (X+1),reciprocalOn good p
  let v := reciprocalOn fun p => p.Prime ∧ ¬MinimalClustersAt K ε p
  let V := ∑' p,v p
  have hlim : Tendsto D atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [PrimeHarmonic.eventually_classReciprocal Q a B hQ ha hco,
      SieveCutoff.logLog_tendsto.eventually_ge_atTop (t*(32*(Q:ℝ)))] with X h1 h2
    exact ((le_div_iff₀ (by positivity : (0:ℝ)<32*Q)).mpr h2).trans h1
  have hdensity (X : ℕ) : N X ≤ D X ∧ D X ≤ N X+V := by
    have step (p : ℕ) :
        let t := if p.Prime ∧ B<p ∧ p%Q=a then (1:ℝ)/p else 0
        reciprocalOn good p ≤ t ∧ t ≤ reciprocalOn good p+v p := by
      dsimp only
      by_cases hg : good p
      · obtain ⟨hp,hB,hr,hw⟩ := hg
        simp [good,reciprocalOn,v,hp,hB,hr,hw]
      · have hz : reciprocalOn good p=0 := if_neg hg
        rw [hz,zero_add]
        by_cases hbase : p.Prime ∧ B<p ∧ p%Q=a
        · have hw : ¬MinimalClustersAt K ε p := fun h => hg ⟨hbase.1,hbase.2.1,hbase.2.2,h⟩
          rw [if_pos hbase]
          simp [v,reciprocalOn,hbase.1,hw]
        · rw [if_neg hbase]
          exact ⟨le_rfl,reciprocal_nonneg ..⟩
    refine ⟨sum_le_sum (fun p _ => (step p).1),?_⟩
    calc
      _ ≤ ∑ p∈range (X+1),(reciprocalOn good p+v p) := sum_le_sum fun p _ => (step p).2
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add_left (hs.sum_le_tsum _ (fun p _ => reciprocal_nonneg _ p)) _
  have hz : Tendsto (fun X => V/D X) atTop (nhds 0) := tendsto_const_nhds.div_atTop hlim
  have hl : Tendsto (fun X => 1-V/D X) atTop (nhds 1) := by simpa using hz.const_sub 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hlim.eventually_gt_atTop 0] with X hX
    change 1-V/D X≤N X/D X
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hX,one_mul]
    exact (hdensity X).2
  · filter_upwards [hlim.eventually_gt_atTop 0] with X hX
    exact (div_le_one hX).mpr (hdensity X).1

#print axioms summable_minimal_prime_exceptions_of_factor_sieve
#print axioms minimal_prime_harmonic_density_of_factor_sieve

end ErdosStraus.BinomialShift
