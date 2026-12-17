import ErdosStraus.PrimePositionRatioLaw
import ErdosStraus.PrimePositionTwoShiftValuations

namespace ErdosStraus.PrimePositionRatioPairs

open Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCRTProduct
open PrimePositionBiasTransfer PrimePositionRatioBase PrimePositionRatioLaw
open PrimePositionThreePowerTower PrimePositionTwoShiftValuations
open scoped Topology

/-- Exact joint law for two observable ratios. The parameter s is the
valuation of the gap difference; repeated tests at one prime can be dependent. -/
theorem joint_ratio (u v s e f : ℕ) {q : ℕ} (hq : q.Prime) (qc : q%3=1) (pos : 0<s)
    (four : gap u ≡ gap v [MOD 4])
    (same : gap u ≡ gap v [MOD q^s]) (apart : ¬gap u ≡ gap v [MOD q^(s+1)]) :
    Tendsto (primeShare (fun p => RatioAt u q e p ∧ RatioAt v q f p)) atTop
      (𝓝 (jointMass q s (e+1) (f+1) (1/4))) := by
  have val := total (joint_exact (base_fiber u) hq (split_coprime hq qc)
    (gap_coprime_split hq qc u) (gap_coprime_split hq qc v) pos same apart
    (by omega : 0<e+1) (by omega : 0<f+1))
  apply transfer val (union_zero (split_prime_density_zero u 4 q (by decide) (by decide) hq qc)
    (split_prime_density_zero v 4 q (by decide) (by decide) hq qc))
  intro p hp good
  obtain ⟨gu,gv⟩ := not_or.mp good
  have hu : splitLaw u 4 q p := by by_contra bad; exact gu ⟨hp,bad⟩
  have hv : splitLaw v 4 q p := by by_contra bad; exact gv ⟨hp,bad⟩
  have both (h : Base u p) : Base v p :=
    ⟨h.1,Nat.modEq_zero_iff_dvd.mp ((four.add_left p).symm.trans (Nat.modEq_zero_iff_dvd.mpr h.2))⟩
  rw [ratio_iff hq qc hu,ratio_iff hq qc hv]
  exact ⟨fun ⟨⟨b,eu⟩,_,ev⟩ => ⟨b,eu,ev⟩,
    fun ⟨b,eu,ev⟩ => ⟨⟨b,eu⟩,both b,ev⟩⟩

/-- For h=3 and h=2187, a fraction 5/7 of the shared eligible primes
exhibit a ratio of three at both gaps; this is 5/168 of all primes. -/
theorem seven_both_triple :
    Tendsto (primeShare (fun p => RatioAt 0 7 0 p ∧ RatioAt 6 7 0 p)) atTop
      (𝓝 (5/168)) := by
  have h := joint_ratio 0 6 1 0 0 (q:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  norm_num [jointMass] at h ⊢
  exact h

/-- If both proposed ratios are smaller than three, the corresponding
event at gaps 3 and 2187 has density zero. -/
theorem seven_two_deeper (e f : ℕ) :
    Tendsto (primeShare (fun p => RatioAt 0 7 (e+1) p ∧ RatioAt 6 7 (f+1) p)) atTop
      (𝓝 0) := by
  have h := joint_ratio 0 6 1 (e+1) (f+1) (q:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have z : jointMass 7 1 (e+1+1) (f+1+1) (1/4)=0 := by
    unfold jointMass
    split <;> split <;> first | omega | rfl | split <;> omega
  rwa [z] at h

#print axioms joint_ratio
#print axioms seven_both_triple
#print axioms seven_two_deeper

end ErdosStraus.PrimePositionRatioPairs
