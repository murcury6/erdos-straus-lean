import ErdosStraus.FourPrimeBothTypes
import ErdosStraus.PrimeDensityDiagonal

namespace ErdosStraus.FourPrimeGrowingWindow

open Filter FourPrimeBothTypes PrimeDensityDiagonal

/-- At least one prescribed position for a numerator up to b fails to have
b strict completions of each type. -/
def windowFailure (b p : ℕ) : Prop :=
  ∃ k j : ℕ, 2≤k ∧ k≤b ∧ 0<j ∧ j≤b ∧ ¬BothTypes k p (p/k+j) (b:ℝ)

/-- A single unbounded nondecreasing function controls the numerator, the
length of the block of consecutive first denominators, and the number of
strict completions of each type. Its exceptional primes have relative density
zero. The explicit growth rate in the manuscript uses the written sieve. -/
theorem growing_window_both_types :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
      Tendsto (primeShare (fun p => windowFailure (B p) p)) atTop (nhds 0) := by
  apply increasing_windows windowFailure
  · rintro i j p hij ⟨k,s,hk,hki,hs,hsi,hbad⟩
    exact ⟨k,s,hk,hki.trans hij,hs,hsi.trans hij,fun good =>
      hbad (good.mono (Nat.cast_le.mpr hij))⟩
  · intro m
    obtain ⟨ε,hε,hdensity⟩ := fixed_window_both_types_density_one m m
    let F (p : ℕ) := ∃ k j : ℕ, 2≤k ∧ k≤m ∧ 0<j ∧ j≤m ∧
      ¬BothTypes k p (p/k+j) ((Real.log p)^ε)
    have hF : Tendsto (primeShare F) atTop (nhds 0) := hdensity
    apply zero_of_eventually_imp _ hF
    have htop : Tendsto (fun p : ℕ => (Real.log p)^ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [htop.eventually_ge_atTop (m:ℝ)] with p hl
    rintro ⟨k,j,hk,hkm,hj,hjm,hbad⟩
    exact ⟨k,j,hk,hkm,hj,hjm,fun good => hbad (good.mono hl)⟩

#print axioms growing_window_both_types

end ErdosStraus.FourPrimeGrowingWindow
