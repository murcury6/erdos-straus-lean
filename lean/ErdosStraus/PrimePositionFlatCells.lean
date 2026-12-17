import ErdosStraus.PrimePositionObservedPowers

namespace ErdosStraus.PrimePositionFlatCells

open Finset Filter PrimeDensityDiagonal PrimePositionBiasCylinder PrimePositionThreePowerTower
open PrimePositionRowSpectrum PrimePositionObservedSpectrum
open scoped Topology Classical

def base (N : ℕ) := 4*91^N

private theorem seven : Nat.Prime 7 := by decide
private theorem thirteen : Nat.Prime 13 := by decide

private theorem factors : (91:ℕ).primeFactors={7,13} := by
  change (7*13:ℕ).primeFactors=_
  rw [Nat.primeFactors_mul (by decide) (by decide)]
  simp [seven,thirteen]
  decide

theorem readout_one (x : ℕ) :
    readout 91 x 1=(1+2/(2*(x.factorization 7:ℚ)+1))*(1+2/(2*(x.factorization 13:ℚ)+1)) := by
  have S : splitSupport 91={7,13} := by rw [splitSupport,factors]; decide
  have f : (91:ℕ).factorization=(7:ℕ).factorization+(13:ℕ).factorization :=
    Nat.factorization_mul (by decide : (7:ℕ)≠0) (by decide : (13:ℕ)≠0)
  rw [readout_prod,S]
  simp [localSlope,f,seven,thirteen,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
    (by decide : ¬7∣13),Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13∣7)]

/-- A rectangle of endpoint valuations, with an optional equality at 7. -/
def cell (t N u v : ℕ) (fixed : Bool) (p : ℕ) : Prop := p%3=2 ∧
  ∃ x : ℕ, base N*x=p+gap t ∧ (if fixed then x.factorization 7=u else u≤x.factorization 7) ∧
    v≤x.factorization 13

private theorem prod_val (u v : ℕ) :
    (7^u*13^v:ℕ).factorization 7=u ∧ (7^u*13^v:ℕ).factorization 13=v := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.factorization_pow,seven,thirteen,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬7∣13),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬13∣7)]

private theorem cell_iff (t N u v p : ℕ) (fixed : Bool) :
    cell t N u v fixed p ↔ cylinder t (base N*(7^u*13^v)) (if fixed then {7} else ∅) (fun _=>0) p := by
  have gp : 0<gap t := by unfold gap; positivity
  have bp : 0<base N := by unfold base; positivity
  have factor (y : ℕ) (hy : y≠0) :
      ((7^u*13^v)*y).factorization 7=u+y.factorization 7 ∧
      ((7^u*13^v)*y).factorization 13=v+y.factorization 13 := by
    simp only [Nat.factorization_mul (by positivity : (7^u*13^v:ℕ)≠0) hy,Finsupp.add_apply,
      (prod_val u v).1,(prod_val u v).2,and_self]
  constructor
  · rintro ⟨pc,x,e,a,b⟩
    have hx : x≠0 := by intro z; simp [z] at e; omega
    have ua : u≤x.factorization 7 := by cases fixed <;> simp_all
    have dvd := ((show Nat.Coprime 7 13 by decide).pow_left u).pow_right v
    obtain ⟨y,hy⟩ := dvd.mul_dvd_of_dvd_of_dvd ((seven.pow_dvd_iff_le_factorization hx).mpr ua)
      ((thirteen.pow_dvd_iff_le_factorization hx).mpr b)
    have yn : y≠0 := by intro z; simp [z] at hy; contradiction
    refine ⟨pc,y,by rw [mul_assoc,←hy,e],?_⟩
    cases fixed
    · simp
    · simp only [if_true,Finset.mem_singleton,forall_eq] at *
      rw [hy,(factor y yn).1] at a
      simpa using a
  · rintro ⟨pc,y,e,h⟩
    have yn : y≠0 := by intro z; simp [z] at e; omega
    refine ⟨pc,7^u*13^v*y,by rwa [←mul_assoc],?_,?_⟩
    · rw [(factor y yn).1]
      cases fixed <;> simp_all
    · rw [(factor y yn).2]; omega

private theorem totient_scale {q a : ℕ} (hq : q.Prime) (h : q∣a) (k : ℕ) :
    (a*q^k).totient=a.totient*q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc,mul_comm (a*q^k) q,Nat.totient_mul_of_prime_of_dvd hq
      (h.trans (dvd_mul_right ..)),ih]
    ring

noncomputable def eligibleMass (N : ℕ) : ℝ := 1/(2*((base N).totient:ℝ))

/-- Exact prime density of a cell, including its unbounded side. -/
theorem cell_density (t N u v : ℕ) (en : 0<N) (fixed : Bool) :
    Tendsto (primeShare (cell t N u v fixed)) atTop (𝓝 (eligibleMass N *
      (if fixed then (1-1/7:ℝ) else 1) / ((7:ℝ)^u*13^v))) := by
  let m := base N*(7^u*13^v)
  have mod3 : m%3≠0 := by
    dsimp [m,base]
    simp [Nat.mul_mod,Nat.pow_mod]
  have sevenD : 7∣base N := (show 7∣91 by decide).trans
    ((dvd_pow_self 91 en.ne').trans (dvd_mul_left ..))
  have thirtD : 13∣base N := (show 13∣91 by decide).trans
    ((dvd_pow_self 91 en.ne').trans (dvd_mul_left ..))
  have mp : m≠0 := by dsimp [m,base]; positivity
  have tc : m.totient=(base N).totient*(7^u*13^v) := by
    dsimp [m]
    rw [←mul_assoc,totient_scale thirteen (thirtD.trans (dvd_mul_right ..)),
      totient_scale seven sevenD,mul_assoc]
  have eq : cell t N u v fixed=cylinder t m (if fixed then {7} else ∅) (fun _=>0) := by
    funext p; exact propext (cell_iff t N u v p fixed)
  rw [eq]
  have sub : (if fixed then {7} else ∅)⊆m.primeFactors := by
    cases fixed
    · simp
    · simpa only [if_true,singleton_subset_iff] using
        (Nat.mem_primeFactors.mpr ⟨seven,sevenD.trans (dvd_mul_right ..),mp⟩ : 7∈m.primeFactors)
  have dist := cylinder_density t m mod3 _ sub (fun _=>0)
  rw [tc] at dist
  convert dist using 2 <;> cases fixed <;> simp [eligibleMass,geometric] <;> ring

#print axioms readout_one
#print axioms cell_density
end ErdosStraus.PrimePositionFlatCells
