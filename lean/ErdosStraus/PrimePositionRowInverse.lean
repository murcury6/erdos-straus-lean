import ErdosStraus.PrimePositionRowSamples
import ErdosStraus.PrimePositionRowRigidity

namespace ErdosStraus.PrimePositionRowInverse

open PrimePositionRowSamples PrimePositionRowRigidity PrimePositionBiasCylinder
open PrimePositionBiasProgression PrimePositionPerfectPowerRows PrimePositionPerfectPowerCounts
open PrimePositionThreePowerTower PrimePositionBiasTransfer

theorem samples_iff_aligned {t r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (law : towerLaw t 4 r N p) : samples t r N p ↔ aligned t r N p := by
  constructor
  · rintro ⟨pc,x,edge,u,v⟩
    have obs := (observed_ratio rc pc edge law).2
    exact ⟨pc,x,edge,(two_sample_iff r x).mp
      ⟨(obs 1 (by omega) _).mp u,(obs 2 en _).mp v⟩⟩
  · rintro ⟨pc,x,edge,h⟩
    have obs := (observed_ratio rc pc edge law).2
    obtain ⟨u,v⟩ := (two_sample_iff r x).mpr h
    exact ⟨pc,x,edge,(obs 1 (by omega) _).mpr u,(obs 2 en _).mpr v⟩

theorem aligned_iff_power_rows {t r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (law : towerLaw t 4 r N p) :
    aligned t r N p ↔ powerRows t r (splitSupport r).card N p := by
  constructor
  · rintro ⟨pc,x,edge,h⟩
    obtain ⟨pos,obs⟩ := observed_ratio rc pc edge law
    refine ⟨pc,x,edge,by simpa [rowEntry] using pos,?_⟩
    intro i hi
    simpa [rowEntry] using (obs i hi _).mpr (eval_of_calibrated r x h (i:ℤ))
  · rintro ⟨pc,x,edge,_,h⟩
    apply (samples_iff_aligned rc en law).mp
    refine ⟨pc,x,edge,?_,?_⟩
    · simpa [rowEntry] using h 1 (by omega)
    · simpa [rowEntry] using h 2 en

/-- At gap three the first three discrepancies certify both entire rows of counts. -/
theorem gap_three_samples_iff_counts {r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime) (big : 3<p) :
    samples 0 r N p ↔ countRows 0 r (splitSupport r).card N p := by
  have law : towerLaw 0 4 r N p := gap_three_tower (by decide) (by omega) hp big
  exact (samples_iff_aligned rc en law).trans
    ((aligned_iff_power_rows rc en law).trans (gap_three_count_iff_power rc split hp big).symm)

theorem gap_three_counts_iff_aligned {r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime) (big : 3<p) :
    countRows 0 r (splitSupport r).card N p ↔ aligned 0 r N p :=
  (gap_three_count_iff_power rc split hp big).trans
    (aligned_iff_power_rows rc en (gap_three_tower (by decide) (by omega) hp big)).symm

#print axioms samples_iff_aligned
#print axioms aligned_iff_power_rows
#print axioms gap_three_samples_iff_counts
#print axioms gap_three_counts_iff_aligned

end ErdosStraus.PrimePositionRowInverse
