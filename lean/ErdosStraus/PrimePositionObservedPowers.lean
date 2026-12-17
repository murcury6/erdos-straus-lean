import ErdosStraus.PrimePositionObservedSpectrum
import ErdosStraus.PrimePositionUniformProfiles
import ErdosStraus.PrimePositionRayMass

namespace ErdosStraus.PrimePositionObservedPowers

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasCylinder
open PrimePositionObservedSpectrum PrimePositionUniformProfiles PrimePositionRowSpectrum
open PrimePositionBiasProgression PrimePositionThreePowerTower PrimePositionRayMass
open scoped Topology Classical

/-- Reduced vector of multiplier exponents, divided by its common gcd. -/
def reduced (r q : ℕ) : ℕ := r.factorization q / (splitSupport r).gcd (r.factorization ·)

/-- The slope is inferred from two ratios of actual counts and is unrestricted
apart from nonnegativity. No multiplier or endpoint valuations enter the event. -/
def somePower (t r N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  ∃ c : ℚ, 0≤c ∧ observed r N p x 1=(1+c*(1:ℕ))^(splitSupport r).card ∧
    observed r N p x 2=(1+c*(2:ℕ))^(splitSupport r).card

private theorem exponents_pos {r q : ℕ} (hq : q∈splitSupport r) : 0<r.factorization q := by
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  exact (pr.dvd_iff_one_le_factorization nz).mp dv

private theorem halve {w b m : ℕ} (h : Odd b) :
    2*w+1=(2*m+1)*b ↔ w=b/2+b*m := by
  obtain ⟨s,rfl⟩ := h
  rw [show (2*m+1)*(2*s+1)=2*(s+(2*s+1)*m)+1 by ring,
    show (2*s+1)/2=s by omega]
  omega

theorem observations_iff_ray {t r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (ne : (splitSupport r).Nonempty) (law : towerLaw t 4 r N p) :
    somePower t r N p ↔ (∀ q∈splitSupport r, Odd (reduced r q)) ∧
      ray t r N (fun q => reduced r q/2) (reduced r) p := by
  constructor
  · rintro ⟨pc,x,e,c,hc,h1,h2⟩
    have R : Row t r N p x := ⟨rc,pc,e,law⟩
    have uni := (two_observations_uniform R hc (by decide : 0<1) (by decide : 1<2) en).mp ⟨h1,h2⟩
    obtain ⟨m,_,hm⟩ := (uniform_iff_odd_multiple (splitSupport r) ne
      (r.factorization ·) (x.factorization ·) (fun _ h => exponents_pos h) c).mp uni
    have odd (q : ℕ) (hq : q∈splitSupport r) : Odd (reduced r q) := by
      have od : Odd ((2*m+1)*(reduced r q)) := ⟨x.factorization q,(hm q hq).symm⟩
      exact (Nat.odd_mul.mp od).2
    exact ⟨odd,m,pc,x,e,fun q hq => (halve (odd q hq)).mp (hm q hq)⟩
  · rintro ⟨odd,m,pc,x,e,hm⟩
    let c : ℚ := 2*(((splitSupport r).gcd (r.factorization ·):ℕ):ℚ)/(2*(m:ℚ)+1)
    have hc : 0≤c := by dsimp [c]; positivity
    have uni := (uniform_iff_odd_multiple (splitSupport r) ne (r.factorization ·)
      (x.factorization ·) (fun _ h => exponents_pos h) c).mpr
      ⟨m,rfl,fun q hq => (halve (odd q hq)).mpr (hm q hq)⟩
    have R : Row t r N p x := ⟨rc,pc,e,law⟩
    exact ⟨pc,x,e,c,hc,(two_observations_uniform R hc (by decide : 0<1)
      (by decide : 1<2) en).mpr uni⟩

/-- Exact prime density for a power pattern of any common slope, detected
from three positions even if the number of split prime divisors is large. -/
theorem some_power_density {r N : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (ne : (splitSupport r).Nonempty) (t : ℕ) :
    Tendsto (primeShare (somePower t r N)) atTop (𝓝
      (if ∀ q∈splitSupport r, Odd (reduced r q) then
        (1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(reduced r q/2))) /
        (1-1/(∏ q∈splitSupport r,(q:ℝ)^(reduced r q))) else 0)) := by
  classical
  have pos (q : ℕ) (hq : q∈splitSupport r) : 0<reduced r q := by
    have d : (splitSupport r).gcd (r.factorization ·) ∣ r.factorization q := gcd_dvd hq
    have h := Nat.div_mul_cancel d
    by_contra! bad
    have z : reduced r q=0 := by omega
    dsimp [reduced] at z
    rw [z,zero_mul] at h
    have := exponents_pos hq
    omega
  have exc := tower_density_zero t 4 r N (by decide) (by omega)
  by_cases odd : ∀ q∈splitSupport r, Odd (reduced r q)
  · rw [if_pos odd]
    apply transfer (ray_density rc (by omega) split ne _ _ pos t) exc
    intro p hp good
    have equiv := observations_iff_ray rc en ne
      (show towerLaw t 4 r N p by by_contra h; exact good ⟨hp,h⟩)
    exact ⟨fun h => (equiv.mp h).2,fun h => equiv.mpr ⟨odd,h⟩⟩
  · rw [if_neg odd]
    have empty : Tendsto (primeShare (fun _=>False)) atTop (𝓝 0) := by
      have eq : primeShare (fun _=>False)=fun _=>0 := by funext X; simp [primeShare]
      rw [eq]
      exact tendsto_const_nhds
    apply transfer empty exc
    intro p hp good
    simpa only [odd,false_and] using observations_iff_ray rc en ne
      (show towerLaw t 4 r N p by by_contra h; exact good ⟨hp,h⟩)

#print axioms observations_iff_ray
#print axioms some_power_density

end ErdosStraus.PrimePositionObservedPowers
