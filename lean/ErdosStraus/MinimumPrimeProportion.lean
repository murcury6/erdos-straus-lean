import ErdosStraus.MinimumPrimeDenominator
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central

namespace ErdosStraus.BinomialShift

open Filter Finset
open scoped Classical

/-- An elementary Chebyshev lower bound suffices to compare the additive
exception estimate with the number of primes being sampled. -/
theorem prime_count_interval_lower {X : ℕ} (hX : 10≤X) :
    (Real.log 2/4)*(X:ℝ)/Real.log X ≤ (((range X).filter Nat.Prime).card:ℝ) := by
  let m := (X-1)/2
  have hm : 4≤m := by dsimp [m]; omega
  have hmX : 2*m<X := by dsimp [m]; omega
  let S := (range (2*m+1)).filter Nat.Prime
  let P := (range X).filter Nat.Prime
  have h4 := Nat.four_pow_lt_mul_centralBinom m hm
  have hpow : 2^m≤m.centralBinom := by
    have h4' : 2^m*2^m<m*m.centralBinom := by
      simpa only [show 4=2*2 by decide,Nat.mul_pow] using h4
    exact (Nat.lt_of_mul_lt_mul_left (h4'.trans_le (Nat.mul_le_mul_right _ m.lt_two_pow_self.le))).le
  have hprod : m.centralBinom = ∏ p∈S, p^(m.centralBinom.factorization p) := by
    apply (Nat.prod_pow_factorization_centralBinom m).symm.trans
    symm
    apply Finset.prod_subset (filter_subset ..)
    intro p hp hn
    have hnp : ¬p.Prime := fun hh => hn (mem_filter.mpr ⟨hp,hh⟩)
    simp [Nat.factorization_eq_zero_of_non_prime _ hnp]
  have hsub : S⊆P := fun p hp => mem_filter.mpr ⟨mem_range.mpr
    (by have hh := mem_range.mp (mem_filter.mp hp).1; omega),(mem_filter.mp hp).2⟩
  have hu : m.centralBinom≤X^P.card := calc
    _ = _ := hprod
    _ ≤ ∏ _p∈S, X := Finset.prod_le_prod' fun p _ =>
      (Nat.pow_factorization_choose_le (k:=m) (p:=p) (by omega : 0<2*m)).trans hmX.le
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by omega) (card_le_card hsub)
  have hr : (2:ℝ)^m≤(X:ℝ)^P.card := by exact_mod_cast hpow.trans hu
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_pow] at hlog
  have hx : (X:ℝ)≤4*(m:ℝ) := by exact_mod_cast (show X≤4*m by dsimp [m]; omega)
  change _≤(P.card:ℝ)
  apply (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1<X by omega)))).mpr
  have hh := mul_le_mul_of_nonneg_left hx (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [hlog,hh]

/-- The proportion of prime inputs at which at least one numerator through
K has too few completions at its prescribed minimal denominator. -/
noncomputable def minimalClusterPrimeExceptionFraction (K : ℕ) (ε : ℝ) (X : ℕ) : ℝ :=
  (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
    ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) / (((range X).filter Nat.Prime).card:ℝ)

theorem relative_minimal_first_of_exception_count {K : ℕ} {ε δ C : ℝ} (hC : 0<C)
    (h : ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ k : ℕ, 0<k ∧ k≤K ∧
        ¬HasMinimalRatioCluster k p ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-(1+δ))) :
    ∀ᶠ X : ℕ in atTop,
      minimalClusterPrimeExceptionFraction K ε X≤(4*C/Real.log 2)*(Real.log X)^(-δ) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [h,eventually_ge_atTop (10:ℕ)] with X hx hX
  have hlog := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
  have hp := prime_count_interval_lower hX
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hpos : 0<(((range X).filter Nat.Prime).card:ℝ) :=
    (div_pos (mul_pos (by positivity) hXpos) hlog).trans_le hp
  unfold minimalClusterPrimeExceptionFraction
  apply (div_le_iff₀ hpos).mpr
  apply hx.trans
  have hw : 0≤(4*C/Real.log 2)*(Real.log X)^(-δ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hp hw)
  rw [show -(1+δ)=(-1:ℝ)+(-δ) by ring,Real.rpow_add hlog,Real.rpow_neg_one]
  apply le_of_eq
  field_simp

theorem relative_minimal_first_of_prime_factor_sieve (K : ℕ) (hf : HasPrimeShiftFactorBounds) :
    ∃ ε δ C : ℝ, 0<ε ∧ 0<δ ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      minimalClusterPrimeExceptionFraction K ε X≤C*(Real.log X)^(-δ) := by
  obtain ⟨ε,δ,C,he,hd,hC,h⟩ := simultaneous_minimal_first_of_prime_factor_sieve K hf
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  exact ⟨ε,δ,4*C/Real.log 2,he,hd,by positivity,relative_minimal_first_of_exception_count hC h⟩

/-- For some fixed positive multiplicity exponent the relative proportion
of prime exceptions tends to zero. -/
theorem tendsto_minimal_prime_exceptions_of_factor_sieve (K : ℕ) (hf : HasPrimeShiftFactorBounds) :
    ∃ ε : ℝ, 0<ε ∧ Tendsto (minimalClusterPrimeExceptionFraction K ε) atTop (nhds 0) := by
  obtain ⟨ε,δ,C,he,hd,_,h⟩ := relative_minimal_first_of_prime_factor_sieve K hf
  refine ⟨ε,he,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ h⟩
  · simpa using (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop hd).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  · exact Eventually.of_forall fun X => by unfold minimalClusterPrimeExceptionFraction; positivity

#print axioms prime_count_interval_lower
#print axioms relative_minimal_first_of_exception_count
#print axioms relative_minimal_first_of_prime_factor_sieve
#print axioms tendsto_minimal_prime_exceptions_of_factor_sieve

end ErdosStraus.BinomialShift
