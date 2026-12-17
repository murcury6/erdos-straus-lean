import ErdosStraus.PrimePositionObservedPowers
import ErdosStraus.PrimePositionCountRigidity

namespace ErdosStraus.PrimePositionAnyPowerCounts

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionThreePowerTower PrimePositionThreePowerDensity PrimePositionBiasCylinder
open PrimePositionBiasProgression PrimePositionCountRigidity PrimePositionObservedPowers
open PrimePositionObservedSpectrum PrimePositionRowSamples PrimePositionOppositeBias
open scoped Topology Classical

/-- Both individual counts at position i scale from the endpoint by z.
This definition also allows an endpoint count equal to zero. -/
def scales (r N p x i : ℕ) (z : ℚ) : Prop :=
  (typeICount (4*r^(N-i)) p (r^i*x):ℚ)=z*typeICount (4*r^N) p x ∧
  (typeIICount (4*r^(N-i)) p (r^i*x):ℚ)=z*typeIICount (4*r^N) p x

/-- An unknown rational common slope generates both entire rows of actual
counts, and the endpoint has strictly positive signed discrepancy. -/
def powerCountRows (t r N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  0<rowEntry r N p x 0 ∧ ∃ c : ℚ, 0≤c ∧ ∀ i≤N, scales r N p x i ((1+c*i)^(splitSupport r).card)

private theorem row_factor (r N i : ℕ) (hi : i≤N) : r^i*(4*r^(N-i))=4*r^N := by
  calc r^i*(4*r^(N-i))=4*(r^(N-i)*r^i) := by ring
       _ = _ := by rw [←pow_add,Nat.sub_add_cancel hi]

private theorem row_mark {t r N p x i : ℕ} (rp : 0<r) (hi : i≤N)
    (edge : (4*r^N)*x=p+gap t) (w : witnesses t (gap t) (4*r^N) p) :
    Marks t (r^i*x) := by
  have smaller : 4*r^(N-i)≤4*r^N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp (Nat.sub_le ..))
  have weak : witnesses t (gap t) (4*r^(N-i)) p := by
    intro j hj
    obtain ⟨q,mark,once⟩ := w j hj
    obtain ⟨prime,big,res⟩ := mem_filter.mp mark
    exact ⟨q,mem_filter.mpr ⟨prime,(max_le_max_left _ smaller).trans_lt big,res⟩,once⟩
  have at_i : (4*r^(N-i))*(r^i*x)=p+gap t := by rw [←edge,←row_factor r N i hi]; ring
  exact marks_of_witnesses (by positivity : 0<4*r^(N-i)) (by unfold gap; positivity) at_i weak

private theorem row_law {t r N p : ℕ} (rc : r%3=1) (pc : p%3=2) (hp : p.Prime) (big : gap t<p)
    (w : witnesses t (gap t) (4*r^N) p) : towerLaw t 4 r N p := by
  have rp : 0<r := by omega
  intro x edge i hi
  have at_i : (4*r^(N-i))*(r^i*x)=p+gap t := by rw [←edge,←row_factor r N i hi]; ring
  have hk := (by decide : 2≤4).trans (Nat.le_mul_of_pos_right _ (pow_pos rp (N-i)))
  have d := gap_discrepancy hp hk big at_i (row_mark rp hi edge w)
  have v : orientedCount t (4*r^(N-i)) p (r^i*x)=(PrimePositionThreeExact.threeBias (r^i*x):ℤ) := by
    unfold orientedCount discrepancy
    rw [d]
    simp [pc,orientation,class_four rc]
  have gp : 0<gap t := by unfold gap; positivity
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  rw [v,if_neg (by omega : p%3≠1)]
  exact bias_polynomial rp.ne' hx i

private theorem scale_ratio {a b A B z : ℚ} (nonzero : 2*B-A≠0) (det : a*B=A*b) :
    (a=z*A ∧ b=z*B) ↔ (2*b-a)/(2*B-A)=z := by
  rw [div_eq_iff nonzero]
  constructor
  · rintro ⟨h,j⟩
    rw [h,j]
    ring
  · intro h
    constructor
    · apply mul_right_cancel₀ nonzero
      calc a*(2*B-A)=A*(2*b-a) := by linarith only [det]
           _ = _ := by rw [h]; ring
    · apply mul_right_cancel₀ nonzero
      calc b*(2*B-A)=B*(2*b-a) := by linarith only [det]
           _ = _ := by rw [h]; ring

/-- At every position the actual discrepancy ratio is exactly the common
scale factor for both counts, for split multipliers on a witnessed endpoint. -/
theorem scales_iff_observed {t r N p x i : ℕ} (rc : r%3=1)
    (split : ∀ q∈r.primeFactors,q%3=1) (pc : p%3=2) (hp : p.Prime) (big : gap t<p)
    (edge : (4*r^N)*x=p+gap t) (w : witnesses t (gap t) (4*r^N) p) (hi : i≤N) (z : ℚ) :
    scales r N p x i z ↔ observed r N p x i=z := by
  have rp : 0<r := by omega
  have hk := (by decide : 2≤4).trans (Nat.le_mul_of_pos_right _ (pow_pos rp (N-i)))
  have m0 : Marks t x := by simpa using row_mark rp (Nat.zero_le N) edge w
  have m := row_mark rp hi edge w
  have e : (r^i*(4*r^(N-i)))*x=p+gap t := by rw [row_factor r N i hi,edge]
  have col := (proportional_iff hp hk big e m0 m pc).mpr (fun q hq => by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have := split q (Nat.mem_primeFactors.mpr ⟨pr,pr.dvd_of_dvd_pow dv,rp.ne'⟩)
    omega)
  unfold proportional at col
  rw [row_factor r N i hi] at col
  have h0 : (rowEntry r N p x 0:ℚ)≠0 := by
    exact_mod_cast (observed_ratio rc pc edge (row_law rc pc hp big w)).1.ne'
  have nonzero : 2*(typeIICount (4*r^N) p x:ℚ)-(typeICount (4*r^N) p x:ℚ)≠0 := by
    simpa [rowEntry,discrepancy] using h0
  unfold scales observed rowEntry discrepancy
  push_cast
  simp only [Nat.sub_zero,pow_zero,one_mul]
  exact scale_ratio nonzero (by exact_mod_cast col)

/-- Two measured discrepancy ratios decide whether both actual count rows
have a common rational power law at every index. -/
theorem power_counts_iff_observations {t r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime) (big : gap t<p)
    (w : witnesses t (gap t) (4*r^N) p) : powerCountRows t r N p ↔ somePower t r N p := by
  constructor
  · rintro ⟨pc,x,e,_,c,hc,h⟩
    exact ⟨pc,x,e,c,hc,(scales_iff_observed rc split pc hp big e w (by omega : 1≤N) _).mp
      (h 1 (by omega)),(scales_iff_observed rc split pc hp big e w en _).mp (h 2 en)⟩
  · rintro ⟨pc,x,e,c,hc,o₁,o₂⟩
    have law := row_law rc pc hp big w
    have R : Row t r N p x := ⟨rc,pc,e,law⟩
    have uni := (two_observations_uniform R hc (by decide : 0<1) (by decide : 1<2) en).mp ⟨o₁,o₂⟩
    refine ⟨pc,x,e,(observed_ratio rc pc e law).1,c,hc,fun i hi => ?_⟩
    apply (scales_iff_observed rc split pc hp big e w hi _).mpr
    rw [observed_eq_readout R hi]
    exact PrimePositionUniformSlopes.readout_of_uniform r x i uni

/-- Gap three requires only primality and the explicit lower bound. -/
theorem gap_three_power_counts_iff {r N p : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime) (big : 3<p) :
    powerCountRows 0 r N p ↔ somePower 0 r N p :=
  power_counts_iff_observations rc en split hp big (fun _ h => by omega)

/-- Exact relative prime density for an unrestricted common rational power
law in the two entire raw count rows. -/
theorem power_count_rows_density {r N : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (ne : (splitSupport r).Nonempty) (t : ℕ) :
    Tendsto (primeShare (powerCountRows t r N)) atTop (𝓝
      (if ∀ q∈splitSupport r, Odd (reduced r q) then
        (1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(reduced r q/2))) /
        (1-1/(∏ q∈splitSupport r,(q:ℝ)^(reduced r q))) else 0)) := by
  have gp : 0<gap t := by unfold gap; positivity
  apply transfer (some_power_density rc en split ne t)
    (union_zero (PrimeMultiplierLaw.prefix_zero (gap t)) (missing_density_zero t (gap t) (4*r^N) gp))
  intro p hp ok
  obtain ⟨big,marks⟩ := not_or.mp ok
  exact power_counts_iff_observations rc en split hp (by omega) (Classical.not_not.mp marks)

#print axioms scales_iff_observed
#print axioms power_counts_iff_observations
#print axioms gap_three_power_counts_iff
#print axioms power_count_rows_density

end ErdosStraus.PrimePositionAnyPowerCounts
