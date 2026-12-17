import ErdosStraus.PrimeMultiplierAtoms
import ErdosStraus.PrimeMultiplierTail

namespace ErdosStraus.PrimeMultiplierDistribution

open Finset Filter PrimeMultiplierLaw PrimeMultiplierAtoms PrimeDensityDiagonal
open PrimeMultiplierTail
open scoped Topology Classical

/-- The masses of all finite first successful products sum to the
entire density of the input progression. -/
theorem total_mass {M a : ℕ} (K : ℕ) (hm : 0<M) (ha : a.Coprime M) :
    HasSum (fun B : ℕ => tail K B M a-tail K (B+1) M a) (1/(M.totient:ℝ)) := by
  have zero : tail K 0 M a = 1/(M.totient:ℝ) := by
    have h := fixed_tail K 0 M a hm
    have c := PrimePositionCRTProduct.unrestricted M a hm (Nat.coprime_one_right _) ha
    simp only [true_and] at c
    have impossible (p : ℕ) : ¬Hit K 0 p := by
      rintro ⟨t,ht,_⟩
      obtain ⟨_,_⟩ := mem_Icc.mp ht
      omega
    simp only [impossible,not_false_eq_true,and_true] at h
    exact tendsto_nhds_unique h c
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun B => ?_) _).mpr
  · have telescope (n : ℕ) :
        ∑ B∈range n, (tail K B M a-tail K (B+1) M a)=tail K 0 M a-tail K n M a := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; ring
    simpa only [telescope,zero,sub_zero] using
      (tendsto_const_nhds (x:=tail K 0 M a)).sub (tail_tendsto_zero K M a hm)
  · apply le_of_tendsto_of_tendsto' tendsto_const_nhds (first_law K B M a hm)
    intro X
    unfold primeShare
    positivity

/-- Any search cutoff tending to infinity, however slowly, succeeds
for all numerators in the fixed range on a density-one set of primes. -/
theorem diverging_cutoff (K : ℕ) (f : ℕ→ℕ) (grows : Tendsto f atTop atTop) :
    Tendsto (primeShare (fun p => ¬Hit K (f p) p)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun X => hl.trans_le (by unfold primeShare; positivity)
  · intro ε pos
    obtain ⟨B,hB⟩ := ((tail_tendsto_zero K 1 0 (by decide)).eventually_lt_const pos).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp (grows.eventually_ge_atTop B)
    let E := fun p : ℕ => p ≡ 0 [MOD 1] ∧ ¬Hit K B p
    have upper := PrimePositionResidueDensity.transfer (P:=fun p : ℕ => E p ∨ p≤N)
      (fixed_tail K B 1 0 (by decide)) (prefix_zero N) (fun p _ big => by simp [E,big])
    filter_upwards [upper.eventually_lt_const hB] with X h
    apply lt_of_le_of_lt _ h
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
    rintro p ⟨hx,hp,bad⟩
    refine ⟨hx,hp,?_⟩
    by_cases small : p≤N
    · exact Or.inr small
    · refine Or.inl ⟨Nat.modEq_one,?_⟩
      rintro ⟨t,ht,hall⟩
      exact bad ⟨t,mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans
        (hN p (by omega))⟩,hall⟩

#print axioms total_mass
#print axioms diverging_cutoff

end ErdosStraus.PrimeMultiplierDistribution
