import ErdosStraus.ResidualGapFour

namespace ErdosStraus.BinomialShift

open Filter Finset
open scoped Classical

/-- A single reduced subprogression can prescribe any finite list of
compatible first denominators, with simultaneous strict multiplicity. -/
theorem simultaneous_prescribed_gap_subprogression {ι : Type*} (I : Finset ι)
    (k h : ι → ℕ) (Q a L : ℕ) (hQ : 0<Q) (ha : a<Q) (hunit : a.Coprime Q)
    (hadm : ∀ i∈I, 0<k i ∧ 0<h i ∧ k i ∣ Q ∧ k i ∣ a+h i) :
    ∃ M b : ℕ, 0<M ∧ b<M ∧ b.Coprime M ∧ Q∣M ∧ b ≡ a [MOD Q] ∧
      ∀ n : ℕ, n ≡ b [MOD M] → ∀ i∈I, h i<n →
        HasExactRatioCluster (k i) n (h i) ((2:ℝ)^L) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨Q,a,hQ,ha,hunit,dvd_refl _,Nat.ModEq.refl _,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,b,hM,hb,hbu,hQM,hba,hS⟩ := ih (fun j hj => hadm j (mem_insert_of_mem hj))
    obtain ⟨hk,hh,hkQ,hdiv⟩ := hadm i (mem_insert_self ..)
    have hbdiv : k i ∣ b+h i := Nat.modEq_zero_iff_dvd.mp
      (((hba.of_dvd hkQ).add_right (h i)).trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    obtain ⟨U,v,hU,hv,hvu,hMU,hvb,hnew⟩ := prescribed_gap_subprogression M b (k i) (h i) L
      hM hb hbu hk hh (hkQ.trans hQM) hbdiv
    refine ⟨U,v,hU,hv,hvu,hQM.trans hMU,(hvb.of_dvd hQM).trans hba,?_⟩
    intro n hnv j hj hlarge
    rcases mem_insert.mp hj with rfl|hj
    · exact hnew n hlarge hnv
    · exact hS n ((hnv.of_dvd hMU).trans hvb) j hj hlarge

/-- In a reduced subprogression of the original residual class, every
sufficiently large integer gives 2^L completions at the arithmetically least
first denominator simultaneously for every numerator from 2 through K. -/
theorem residual_simultaneous_minimal_first_progression (K L : ℕ) :
    ∃ M b : ℕ, 0<M ∧ b<M ∧ b.Coprime M ∧ B5∣M ∧ b ≡ 1 [MOD B5] ∧
      ∀ n : ℕ, K<n → n ≡ b [MOD M] → ∀ k, 2≤k → k≤K →
        n ≡ 1 [MOD k] ∧ HasExactRatioCluster k n (k-1) ((2:ℝ)^L) := by
  let Q := B5*K.factorial
  have hB : 1<B5 := by decide +kernel
  have hQB : B5∣Q := dvd_mul_right ..
  have hQ : 1<Q := hB.trans_le (Nat.le_mul_of_pos_right _ (Nat.factorial_pos K))
  let I := Ico 2 (K+1)
  have hadm : ∀ k∈I, 0<k ∧ 0<k-1 ∧ k∣Q ∧ k∣1+(k-1) := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact ⟨by omega,by omega,(Nat.dvd_factorial (by omega) (by omega)).trans (dvd_mul_left ..),
      by rw [show 1+(k-1)=k by omega]⟩
  obtain ⟨M,b,hM,hb,hbu,hQM,hba,h⟩ := simultaneous_prescribed_gap_subprogression I id
    (fun k => k-1) Q 1 L (by omega) hQ (by simp) hadm
  refine ⟨M,b,hM,hb,hbu,hQB.trans hQM,hba.of_dvd hQB,?_⟩
  intro n hn hnb k hk hkK
  have hi : k∈I := mem_Ico.mpr ⟨hk,by omega⟩
  exact ⟨((hnb.of_dvd hQM).trans hba).of_dvd (hadm k hi).2.2.1,h n hnb k hi (by omega)⟩

/-- In the original residual prime class, the reciprocal mass of primes
realizing these simultaneous minimal denominators is at least a positive
multiple of log log X for every fixed K and L. -/
theorem residual_simultaneous_minimal_first_prime_mass (K L : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
      δ*SieveCutoff.logLog X ≤ ∑ p∈range (X+1), reciprocalOn
        (fun n => n.Prime ∧ B<n ∧ n ≡ 1 [MOD B5] ∧ ∀ k, 2≤k → k≤K →
          n ≡ 1 [MOD k] ∧ HasExactRatioCluster k n (k-1) ((2:ℝ)^L)) p := by
  obtain ⟨M,b,hM,hb,hbu,hBM,hba,h⟩ := residual_simultaneous_minimal_first_progression K L
  refine ⟨(32*(M:ℝ))⁻¹,by positivity,?_⟩
  intro B
  filter_upwards [PrimeHarmonic.eventually_classReciprocal M b (max B K) hM hb hbu] with X hm
  rw [←div_eq_inv_mul]
  apply hm.trans
  unfold PrimeHarmonic.classReciprocal
  apply sum_le_sum
  intro p _
  unfold reciprocalOn
  split_ifs with h1 h2 h2
  · rfl
  · obtain ⟨hp,hlarge,hpb⟩ := h1
    have hc : p ≡ b [MOD M] := hpb.trans (Nat.mod_eq_of_lt hb).symm
    exact False.elim (h2 ⟨hp,(le_max_left ..).trans_lt hlarge,(hc.of_dvd hBM).trans hba,
      h p ((le_max_right ..).trans_lt hlarge) hc⟩)
  · positivity
  · rfl

#print axioms simultaneous_prescribed_gap_subprogression
#print axioms residual_simultaneous_minimal_first_prime_mass

end ErdosStraus.BinomialShift
