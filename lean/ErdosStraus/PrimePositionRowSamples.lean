import ErdosStraus.PrimePositionPerfectPowerCounts

namespace ErdosStraus.PrimePositionRowSamples

open Finset PrimePositionBiasTransfer PrimePositionBiasCylinder PrimePositionBiasProgression
open PrimePositionOppositeBias PrimePositionThreePowerTower PrimePositionThreeExact

def aligned (t r N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  ∀ q∈splitSupport r, r.factorization q=2*x.factorization q+1

noncomputable def rowEntry (r N p x i : ℕ) : ℤ :=
  discrepancy (4*r^(N-i)) p (r^i*x)

/-- The event only inspects the observed discrepancies at positions zero, one and two. -/
def samples (t r N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  rowEntry r N p x 1=3^(splitSupport r).card*rowEntry r N p x 0 ∧
  rowEntry r N p x 2=5^(splitSupport r).card*rowEntry r N p x 0

theorem class_four {r : ℕ} (rc : r%3=1) (n : ℕ) : (4*r^n)%3=1 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp [rc]

/-- Cancellation of the positive anchor identifies any observed integer ratio. -/
theorem observed_ratio {t r N p x : ℕ} (rc : r%3=1) (pc : p%3=2)
    (edge : (4*r^N)*x=p+gap t) (law : towerLaw t 4 r N p) :
    0<rowEntry r N p x 0 ∧ ∀ i≤N, ∀ c : ℤ,
      (rowEntry r N p x i=c*rowEntry r N p x 0 ↔
        (towerPolynomial r x).eval (i:ℤ)=c*(weight r x:ℤ)) := by
  have hx : x≠0 := by
    have gp : 0<gap t := by unfold gap; positivity
    intro bad
    simp [bad] at edge
    omega
  have bn : 0<threeBias x := by apply prod_pos; intro _ _; split <;> omega
  have bp : (0:ℤ)<threeBias x := by exact_mod_cast bn
  have wn : 0<weight r x := by rw [weight_eq]; apply prod_pos; intro _ _; split <;> omega
  have wp : (0:ℤ)<weight r x := by exact_mod_cast wn
  have tp : (0:ℤ)<3^t := by positivity
  have val (i : ℕ) (hi : i≤N) :
      (weight r x:ℤ)*((3:ℤ)^t*rowEntry r N p x i) =
        (threeBias x:ℤ)*(towerPolynomial r x).eval (i:ℤ) := by
    simpa [rowEntry,orientation,orientedCount,pc,class_four rc] using law x edge i hi
  have ev : (towerPolynomial r x).eval 0 = (weight r x:ℤ) := by
    apply mul_left_cancel₀ bp.ne'
    simpa [mul_comm] using (bias_polynomial (r:=r) (x:=x) (by omega) hx 0).symm
  have anchor : (3:ℤ)^t*rowEntry r N p x 0=threeBias x := by
    apply mul_left_cancel₀ wp.ne'
    simpa [ev,mul_comm] using val 0 (Nat.zero_le _)
  constructor
  · by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos tp.le bad
    omega
  · intro i hi c
    constructor
    · intro h
      apply mul_left_cancel₀ bp.ne'
      rw [←val i hi,h,←anchor]
      ring
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero wp.ne' tp.ne')
      rw [mul_assoc,val i hi,h,←anchor]
      ring

#print axioms class_four
#print axioms observed_ratio

end ErdosStraus.PrimePositionRowSamples
