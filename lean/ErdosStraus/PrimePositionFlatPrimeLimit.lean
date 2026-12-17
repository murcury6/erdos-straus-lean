import ErdosStraus.PrimePositionFlatRate

namespace ErdosStraus.PrimePositionFlatPrimeLimit

open Filter Real PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionThreePowerTower
open PrimePositionFlatTail PrimePositionFlatCells PrimePositionFlatRate PrimePositionBiasProgression
open scoped Topology

def eligible (t N p : ℕ) : Prop := p%3=2 ∧ base N∣p+gap t

theorem eligible_limit (t N : ℕ) (en : 0<N) :
    Tendsto (primeShare (eligible t N)) atTop (𝓝 (eligibleMass N)) := by
  have eq : cell t N 0 0 false=eligible t N := by
    funext p
    apply propext
    simp [cell,eligible,dvd_def,eq_comm]
  simpa [eq] using cell_density t N 0 0 en false

theorem eligibleMass_pos (N : ℕ) : 0<eligibleMass N := by
  have bp : 0<base N := by unfold base; positivity
  unfold eligibleMass
  have φ : (0:ℝ)<(base N).totient := by exact_mod_cast Nat.totient_pos.mpr bp
  positivity

/-- The finite tail mass is the natural frequency among the actual eligible primes. -/
theorem conditional_flat_density (t N n : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (relative (flat t N n) (eligible t N)) atTop (𝓝 (tailMass n)) := by
  have pos := eligibleMass_pos N
  simpa [mul_div_cancel_left₀ _ pos.ne'] using relative_limit pos.ne'
    (flat_density t N n en hn) (eligible_limit t N en)

/-- Every eligible prime above three satisfies the exact valuation test
pointwise at gap three, on either side of the cutoff. -/
theorem gap_three_threshold (N n p : ℕ) (hp : p.Prime) (big : 3<p) (en : 0<N) (hn : 0<n) :
    flat 0 N n p ↔ (∃ i<stop n, cell 0 N (n+i) (n+cutoff n i) true p) ∨
      cell 0 N (n+stop n) n false p :=
  flat_iff en hn (gap_three_tower (by decide) (by decide) hp big)

/-- The exact excess in the exponent above its optimum is quadratic at
the minimizing coordinate. Here c is the positive solution of u*c²=v*T. -/
theorem saddle_identity {u v T x c : ℝ} (hx : 0<x) (h : u*c^2=v*T) :
    u*x+v*T/x=2*u*c+u*(x-c)^2/x := by
  field_simp [hx.ne']
  linarith only [h]

#print axioms eligible_limit
#print axioms eligibleMass_pos
#print axioms conditional_flat_density
#print axioms gap_three_threshold
#print axioms saddle_identity
end ErdosStraus.PrimePositionFlatPrimeLimit
