import ErdosStraus.GapFourStrictCount
import ErdosStraus.ShiftedPrimeFactors

namespace ErdosStraus.GapFour

open Finset Filter SieveCutoff

private theorem inert_factors_survive {p T : ℕ} (ht : 5*T=p+4) :
    ((p+4).primeFactors.filter fun q => 4∣q+1)⊆
      T.primeFactors.filter fun q => q%4=3 := by
  intro q hq
  obtain ⟨hf,hr⟩ := mem_filter.mp hq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hf
  have h3 : q%4=3 := by omega
  have hq5 : ¬q∣5 := by
    intro he
    have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp he
    rcases this with he | he
    · exact hprime.ne_one he
    · omega
  rw [←ht] at hd
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,(hprime.dvd_mul.mp hd).resolve_left hq5,
    by omega⟩,h3⟩

/-- For prime inputs congruent to one modulo twenty, the number of strict
completions at the minimum is asymptotic to three quarters of the divisor
count of T², with a logarithmic relative error outside a power-saving set. -/
theorem quantitative_minimum_count (δ : ℝ) (hδ : 0<δ) (hsmall : δ<1/64) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ p%20=1 ∧
        (let T := (p+4)/5
         (Real.log X)^(-η) <
           |4*(strictFirstCount p T:ℝ)/(3*((T^2).divisors.card:ℝ))-1|)} : ℝ) ≤
        3*X*(Real.log X)^(-(1+δ)) := by
  obtain ⟨c,hc,hall⟩ := PrimeGapSieve.few_shifted_factors_for_gap 4 (by decide) δ hδ (by
    rw [show Nat.totient 4=2 by decide]; norm_num; exact hsmall)
  have hthree : 0<Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 3,mul_pos hc hthree,?_⟩
  filter_upwards [hall,eventually_gt_atTop (1:ℕ)] with X hh hX
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,h20,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! hmany
  let T := (p+4)/5
  have ht : 5*T=p+4 := by dsimp [T]; omega
  let m := (T.primeFactors.filter fun q => q%4=3).card
  have hm : c*logLog X<(m:ℝ) := hmany.trans_le (by exact_mod_cast card_le_card (inert_factors_survive ht))
  have hdecay : ((3:ℝ)^m)⁻¹ ≤ (Real.log X)^(-(c*Real.log 3)) := by
    rw [←Real.rpow_natCast (3:ℝ) m,← Real.rpow_neg (by norm_num : (0:ℝ)≤3),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),
      Real.rpow_def_of_pos (Real.log_pos (by exact_mod_cast hX)),Real.exp_le_exp]
    change _ ≤ logLog X * -(c*Real.log 3)
    nlinarith only [mul_le_mul_of_nonneg_right hm.le hthree.le]
  exact hbad.not_ge ((strictFirstCount_relative_error hp h20 ht).trans hdecay)

#print axioms quantitative_minimum_count

end ErdosStraus.GapFour
