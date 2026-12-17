import ErdosStraus.PrimePositionFlatPrimeLimit
import ErdosStraus.PrimePositionAnyPowerCounts

namespace ErdosStraus.PrimePositionSlowCounts

open Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionOppositeBias PrimePositionFlatCells PrimePositionFlatTail
open PrimePositionFlatPrimeLimit PrimePositionAnyPowerCounts PrimePositionThreePowerDensity
open PrimePositionThreePowerTower PrimePositionObservedSpectrum PrimePositionRowSamples
open PrimePositionBiasProgression
open scoped Topology

/-- A test involving only counts of actual Type II solutions and integers. -/
def slowII (t N n p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, base N*x=p+gap t ∧
  n*typeIICount (4*91^(N-1)) p (91*x)≤(n+1)*typeIICount (base N) p x

private theorem split : ∀ q∈(91:ℕ).primeFactors,q%3=1 := by
  intro q h
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
  have div : q∣7*13 := dv
  rcases pr.dvd_mul.mp div with a|b
  · have := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 7)).mp a
    omega
  · have := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 13)).mp b
    omega

private theorem same {t N n p : ℕ} (hp : p.Prime) (big : gap t<p) (en : 0<N) (hn : 0<n)
    (law : towerLaw t 4 91 N p) (w : witnesses t (gap t) (base N) p) :
    slowII t N n p ↔ flat t N n p := by
  have atX {x : ℕ} (pc : p%3=2) (e : base N*x=p+gap t) :
      n*typeIICount (4*91^(N-1)) p (91*x)≤(n+1)*typeIICount (base N) p x ↔
      observed 91 N p x 1≤1+1/(n:ℚ) := by
    have pos := (observed_ratio (by decide : 91%3=1) pc e law).1
    have b : 0<typeIICount (base N) p x := by
      by_contra! z
      have z' : typeIICount (base N) p x=0 := by omega
      change typeIICount (4*91^N) p x=0 at z'
      simp [rowEntry,discrepancy,z'] at pos
      omega
    have sc := ((scales_iff_observed (by decide : 91%3=1) split pc hp big e w en
      (observed 91 N p x 1)).mpr rfl).2
    simp only [pow_one] at sc
    have bQ : (0:ℚ)<typeIICount (base N) p x := by exact_mod_cast b
    have np : (0:ℚ)<n := by exact_mod_cast hn
    have convertRatio : (1+1/(n:ℚ))*n=(n:ℚ)+1 := by field_simp
    rw [←mul_le_mul_iff_left₀ np,convertRatio,←mul_le_mul_iff_left₀ bQ]
    rw [show (observed 91 N p x 1*(n:ℚ))*(typeIICount (base N) p x:ℚ)=
      (n:ℚ)*(typeIICount (4*91^(N-1)) p (91*x):ℚ) by rw [sc]; unfold base; ring]
    exact_mod_cast Iff.rfl
  exact and_congr_right fun pc => exists_congr fun x => and_congr_right (fun e => atX pc e)

theorem gap_three_slow_count_iff {N n p : ℕ} (hp : p.Prime) (big : 3<p) (en : 0<N) (hn : 0<n) :
    slowII 0 N n p ↔ flat 0 N n p := same hp big en hn (gap_three_tower (by decide) (by decide) hp big)
      (fun _ h => by omega)

/-- Natural prime density, at any fixed ternary gap, of a small change in
the Type II count itself. No discrepancy test or valuation is part of this event. -/
theorem slow_count_density (t N n : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (primeShare (slowII t N n)) atTop (𝓝 (eligibleMass N*tailMass n)) := by
  have gp : 0<gap t := by unfold gap; positivity
  apply transfer (flat_density t N n en hn)
    (union_zero (tower_density_zero t 4 91 N (by decide) (by decide))
      (union_zero (PrimeMultiplierLaw.prefix_zero (gap t)) (missing_density_zero t (gap t) (base N) gp)))
  intro p hp ok
  obtain ⟨l,rest⟩ := not_or.mp ok
  obtain ⟨large,w⟩ := not_or.mp rest
  exact same hp (by omega) en hn (by by_contra bad; exact l ⟨hp,bad⟩) (Classical.not_not.mp w)

/-- Conditional prime frequency of the integer inequality between raw counts. -/
theorem conditional_slow_count_density (t N n : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (relative (slowII t N n) (eligible t N)) atTop (𝓝 (tailMass n)) := by
  have pos := eligibleMass_pos N
  simpa [mul_div_cancel_left₀ _ pos.ne'] using relative_limit pos.ne'
    (slow_count_density t N n en hn) (eligible_limit t N en)

#print axioms gap_three_slow_count_iff
#print axioms slow_count_density
#print axioms conditional_slow_count_density
end ErdosStraus.PrimePositionSlowCounts
