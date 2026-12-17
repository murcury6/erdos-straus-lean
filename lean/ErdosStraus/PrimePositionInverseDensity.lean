import ErdosStraus.PrimePositionRowInverse

namespace ErdosStraus.PrimePositionInverseDensity

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasCylinder
open PrimePositionBiasProgression PrimePositionRowSamples PrimePositionRowInverse
open PrimePositionPerfectPowerCounts PrimePositionPerfectPowerRows PrimePositionThreePowerTower
open scoped Topology Classical

def oddExponents (r : ℕ) : Prop := ∀ q∈splitSupport r, r.factorization q%2=1

noncomputable def rowDensity (r N : ℕ) : ℝ := by
  classical
  exact if oddExponents r then
    1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(r.factorization q/2)) else 0

theorem aligned_iff_cylinder (t r N p : ℕ) :
    aligned t r N p ↔ oddExponents r ∧
      cylinder t (4*r^N) (splitSupport r) (fun q => r.factorization q/2) p := by
  constructor
  · rintro ⟨pc,x,e,h⟩
    exact ⟨fun q hq => by have := h q hq; omega,pc,x,e,fun q hq => by dsimp; have := h q hq; omega⟩
  · rintro ⟨odd,pc,x,e,h⟩
    exact ⟨pc,x,e,fun q hq => by have := odd q hq; have h' : x.factorization q=r.factorization q/2 := h q hq; omega⟩

theorem cylinder_mass {r N : ℕ} (rc : r%3=1) (en : 0<N)
    (split : ∀ q∈r.primeFactors,q%3=1) (v : ℕ→ℕ) :
    1/(2*((4*r^N).totient:ℝ))*(∏ q∈splitSupport r,geometric q (v q)) =
      1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(v q)) := by
  have supp : splitSupport r=r.primeFactors := Finset.filter_true_of_mem split
  rw [supp]
  simp only [geometric,Finset.prod_div_distrib]
  let A : ℝ := ∏ q∈r.primeFactors,(1-1/(q:ℝ))
  let B : ℝ := ∏ q∈r.primeFactors,(q:ℝ)^(v q)
  change 1/(2*((4*r^N).totient:ℝ))*(A/B)=1/(4*(r:ℝ)^N*B)
  have pos : 0<A := by
    apply prod_pos
    intro q h
    have qp := Nat.prime_of_mem_primeFactors h
    apply sub_pos.mpr
    apply (div_lt_iff₀ (show (0:ℝ)<q by exact_mod_cast qp.pos)).mpr
    simpa using (show (1:ℝ)<q by exact_mod_cast qp.one_lt)
  have posB : 0<B := by
    apply prod_pos
    intro q h
    exact pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos) _
  have rp : 0<r := by omega
  have c2 : (2:ℕ).Coprime r := Nat.prime_two.coprime_iff_not_dvd.mpr fun bad => by
    have := split 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,bad,rp.ne'⟩)
    omega
  have c4 : (4:ℕ).Coprime (r^N) := (c2.pow_left 2).pow_right _
  have z : ((r^N).totient : ℝ)=(r:ℝ)^N*A := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors (r^N))
    push_cast at h
    simpa [A,one_div,Nat.primeFactors_pow r en.ne'] using h
  have big : (r:ℝ)≠0 := by exact_mod_cast rp.ne'
  rw [Nat.totient_mul c4,Nat.cast_mul,show Nat.totient 4=2 by decide,z]
  field_simp [big,pos.ne',posB.ne']
  <;> ring

theorem aligned_density {r N : ℕ} (rc : r%3=1) (en : 0<N)
    (split : ∀ q∈r.primeFactors,q%3=1) (t : ℕ) :
    Tendsto (primeShare (aligned t r N)) atTop (𝓝 (rowDensity r N)) := by
  classical
  by_cases odd : oddExponents r
  · have sub : splitSupport r⊆(4*r^N).primeFactors := by
      rw [Nat.primeFactors_mul (by decide : 4≠0) (pow_ne_zero _ (by omega : r≠0)),
        Nat.primeFactors_pow _ en.ne']
      exact fun q h => mem_union_right _ (mem_filter.mp h).1
    have eq : aligned t r N=cylinder t (4*r^N) (splitSupport r) (fun q => r.factorization q/2) := by
      funext p
      exact propext (by simp [aligned_iff_cylinder,odd])
    rw [eq,rowDensity,if_pos odd]
    have dist := cylinder_density t (4*r^N) (by rw [class_four rc]; decide) _ sub
      (fun q => r.factorization q/2)
    rwa [cylinder_mass rc en split] at dist
  · have eq : aligned t r N=(fun _ => False) := by
      funext p
      exact propext (by simp [aligned_iff_cylinder,odd])
    rw [eq,rowDensity,if_neg odd]
    have z : primeShare (fun _=>False)=fun _=>0 := by funext X; simp [primeShare]
    rw [z]
    exact tendsto_const_nhds

theorem sample_density {r N : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (t : ℕ) :
    Tendsto (primeShare (samples t r N)) atTop (𝓝 (rowDensity r N)) :=
  transfer (aligned_density rc (by omega) split t) (tower_density_zero t 4 r N (by decide) (by omega))
    (fun p hp good => samples_iff_aligned rc en (by by_contra bad; exact good ⟨hp,bad⟩))

/-- Exact relative prime density for the observed Type I and Type II row. -/
theorem count_row_density {r N : ℕ} (rc : r%3=1) (en : 2≤N)
    (split : ∀ q∈r.primeFactors,q%3=1) (t : ℕ) :
    Tendsto (primeShare (countRows t r (splitSupport r).card N)) atTop (𝓝 (rowDensity r N)) :=
  count_density_of_power rc split <|
    transfer (aligned_density rc (by omega) split t) (tower_density_zero t 4 r N (by decide) (by omega))
      (fun p hp good => (aligned_iff_power_rows rc en (by by_contra bad; exact good ⟨hp,bad⟩)).symm)

#print axioms aligned_iff_cylinder
#print axioms cylinder_mass
#print axioms aligned_density
#print axioms sample_density
#print axioms count_row_density

end ErdosStraus.PrimePositionInverseDensity
