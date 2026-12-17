import ErdosStraus.ScaleAmplification
import ErdosStraus.PrimeFactorClassDensity
import ErdosStraus.ProgressionDensity

namespace ErdosStraus.ScaleAmplification

open QuadraticDensity PrimePositionCounts PrimePositionScaleCounts

/-- In every fixed arithmetic progression of scales, the one-divisible count
grows beyond any fixed additive threshold in natural density, simultaneously
at every admissible gap. The two-divisible count stays exactly fixed. -/
theorem density_one_amplification (p H L A M : ℕ) (hp : 0<p) (hM : 0<M) :
    DensityOne (fun j =>
      let s := A+M*j
      ∀ k h x : ℕ, 0<x → x≤p → 0<h → h≤p → h≤H+1 → k*x=p+h →
        typeICount k p x + L ≤ typeICount k (s*p) (s*x) ∧
        typeIICount k (s*p) (s*x) = typeIICount k p x) := by
  let D := p*(H+1).factorial
  have hD : 0<D := Nat.mul_pos hp (Nat.factorial_pos _)
  have cop : (D-1).Coprime D := by
    obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
    rw [ed]
    simp
  have supplies := PrimeFactorClassDensity.many_prime_divisors_in_progression hD cop
    ((H+1)*(p+2)) L A M hM
  have positive : DensityOne (fun j => 0<A+M*j) :=
    density_one_eventually (b:=1) (fun j hj => Nat.add_pos_right A (Nat.mul_pos hM hj))
  intro ε hε
  have both := (supplies (ε/2) (half_pos hε)).inter (positive (ε/2) (half_pos hε))
  rw [add_halves] at both
  apply both.mono
  rintro j ⟨⟨S,card,primeFactors⟩,hs⟩
  dsimp only
  intro k h x hx hxp hh hhp hhH edge
  refine ⟨?_,typeII_scale hs⟩
  rw [←card]
  apply typeI_add_of_divisors hp hx hxp hh hhp edge hs S
  intro r hr
  obtain ⟨_,hres,hbig,hdiv⟩ := primeFactors r hr
  have modD := hres.add_right 1
  rw [Nat.sub_add_cancel hD] at modD
  have dvdD : D∣r+1 := Nat.modEq_zero_iff_dvd.mp (modD.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hpH : h*p∣D := by
    rw [mul_comm h p]
    exact Nat.mul_dvd_mul_left p (Nat.dvd_factorial hh hhH)
  exact ⟨hdiv,hpH.trans dvdD,(Nat.mul_le_mul_right (p+2) hhH).trans (by omega)⟩

#print axioms density_one_amplification

end ErdosStraus.ScaleAmplification
