import ErdosStraus.PrimePositionInverseDensity
import ErdosStraus.PrimePositionCountRigidity

namespace ErdosStraus.PrimePositionAllRowDensity

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionCounts
open PrimePositionBiasCylinder PrimePositionPerfectPowerCounts PrimePositionInverseDensity
open PrimePositionRowInverse PrimePositionCountRigidity PrimePositionThreePowerTower PrimePositionRowSamples
open scoped Topology Classical

/-- Multipliers supported entirely on primes congruent to one modulo three,
including the empty product and excluding zero. -/
def splitMultiplier (r : ℕ) : Prop := r%3=1 ∧ ∀ q∈r.primeFactors,q%3=1

private theorem inert_of_not_split {r : ℕ} (rc : r%3≠0) (bad : ¬splitMultiplier r) :
    ∃ q∈r.primeFactors,q%3=2 := by
  by_contra! none
  apply bad
  refine ⟨residue_of_no_inert rc none,fun q mem => ?_⟩
  have n0 : q%3≠0 := fun z => rc (Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero z) (Nat.dvd_of_mem_primeFactors mem)))
  have n2 := none q mem
  omega

private theorem first_pair {t r d n p : ℕ} (h : countRows t r d (n+1) p) :
    p%3=2 ∧ ∃ x : ℕ, (r*(4*r^n))*x=p+gap t ∧ proportional (4*r^n) r p x := by
  obtain ⟨pc,x,edge,_,rows⟩ := h
  have eq : r*(4*r^n)=4*r^(n+1) := by rw [pow_succ]; ring
  obtain ⟨one,two⟩ := rows 1 (by omega)
  simp only [Nat.add_sub_cancel,pow_one] at one two
  refine ⟨pc,x,eq ▸ edge,?_⟩
  unfold proportional
  rw [eq,one,two]
  ring

private theorem edge_unit {t k r p x : ℕ} (edge : (r*k)*x=p+gap t) (pc : p%3=2) :
    r%3≠0 := by
  intro z
  have gd : 3∣gap t := by unfold gap; rw [pow_succ]; exact dvd_mul_left ..
  have v := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero z) k) x)
  rw [edge,Nat.add_mod,Nat.mod_eq_zero_of_dvd gd,pc] at v
  contradiction

private theorem no_rows_mod_zero {t r d n p : ℕ} (z : r%3=0) :
    ¬countRows t r d (n+1) p := by
  intro row
  obtain ⟨pc,x,edge,_⟩ := first_pair row
  exact edge_unit edge pc z

/-- If the multiplier has an inert factor, or is divisible by three, no
positive-length row of either coordinate degree can occur at gap three. -/
theorem no_gap_three_rows {r d N p : ℕ} (bad : ¬splitMultiplier r) (en : 0<N)
    (hp : p.Prime) (big : 3<p) : ¬countRows 0 r d N p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero en.ne'
  by_cases z : r%3=0
  · exact no_rows_mod_zero z
  obtain ⟨q,mem,inert⟩ := inert_of_not_split z bad
  have rp : 0<r := by omega
  have hk := (by decide : 2≤4).trans (Nat.le_mul_of_pos_right 4 (pow_pos rp n))
  intro row
  obtain ⟨pc,x,edge,prop⟩ := first_pair row
  exact (gap_three_proportional_iff hp hk big edge pc).mp prop q mem inert

/-- Every multiplier, including mixed-support and ramified multipliers, is
covered by this pointwise characterization of the raw count row at gap three. -/
theorem gap_three_rows_iff {r N p : ℕ} (en : 2≤N) (hp : p.Prime) (big : 3<p) :
    countRows 0 r (splitSupport r).card N p ↔ splitMultiplier r ∧ oddExponents r ∧
      cylinder 0 (4*r^N) (splitSupport r) (fun q=>r.factorization q/2) p := by
  by_cases good : splitMultiplier r
  · simpa only [good,true_and] using
      (gap_three_counts_iff_aligned good.1 en good.2 hp big).trans (aligned_iff_cylinder 0 r N p)
  · simp [good,no_gap_three_rows good (by omega : 0<N) hp big]

/-- Three sampled discrepancies and a single adjacent count determinant
certify the two entire count rows, for an arbitrary multiplier at gap three. -/
theorem gap_three_samples_det_iff_rows {r N p : ℕ} (en : 2≤N) (hp : p.Prime) (big : 3<p) :
    (samples 0 r N p ∧ ∃ x : ℕ, (r*(4*r^(N-1)))*x=p+3 ∧
      proportional (4*r^(N-1)) r p x) ↔ countRows 0 r (splitSupport r).card N p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  simp only [Nat.succ_sub_one]
  constructor
  · rintro ⟨sm,x,edge,det⟩
    have rc := edge_unit (t:=0) edge sm.1
    have rp : 0<r := by omega
    have hk := (by decide : 2≤4).trans (Nat.le_mul_of_pos_right 4 (pow_pos rp n))
    have clean := (gap_three_proportional_iff hp hk big edge sm.1).mp det
    have good : splitMultiplier r := by
      by_contra bad
      obtain ⟨q,mem,hit⟩ := inert_of_not_split rc bad
      exact clean q mem hit
    exact (gap_three_samples_iff_counts good.1 en good.2 hp big).mp sm
  · intro row
    have good := ((gap_three_rows_iff en hp big).mp row).1
    exact ⟨(gap_three_samples_iff_counts good.1 en good.2 hp big).mpr row,(first_pair row).2⟩

private theorem false_density : Tendsto (primeShare (fun _=>False)) atTop (𝓝 0) := by
  have eq : primeShare (fun _=>False)=fun _=>0 := by funext X; simp [primeShare]
  rw [eq]
  exact tendsto_const_nhds

/-- A single inert factor forces the general three-power-gap row to have
prime density zero, for every coordinate degree and every positive length. -/
theorem nonsplit_rows_density_zero {r N : ℕ} (bad : ¬splitMultiplier r) (en : 0<N)
    (d t : ℕ) : Tendsto (primeShare (countRows t r d N)) atTop (𝓝 0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero en.ne'
  by_cases z : r%3=0
  · have eq : countRows t r d (n+1)=(fun _=>False) := by
      funext p
      exact propext (iff_false_intro (no_rows_mod_zero z))
    rw [eq]
    exact false_density
  obtain ⟨q,mem,inert⟩ := inert_of_not_split z bad
  have rp : 0<r := by omega
  have hk := (by decide : 2≤4).trans (Nat.le_mul_of_pos_right 4 (pow_pos rp n))
  apply transfer false_density (proportional_density_zero t (4*r^n) r hk z)
  intro p hp clean
  apply iff_false_intro
  intro row
  obtain ⟨pc,x,edge,prop⟩ := first_pair row
  apply clean
  refine ⟨hp,x,edge,fun eq => ?_⟩
  exact ((eq.mp prop).resolve_left (by omega)) q mem inert

/-- Exact density of the full pair of odd-power count rows for every natural
multiplier r and every N at least two. A nonzero value requires all prime
factors of r to be split and all their exponents to be odd. -/
theorem count_row_density_all (r N t : ℕ) (en : 2≤N) :
    Tendsto (primeShare (countRows t r (splitSupport r).card N)) atTop
      (𝓝 (if splitMultiplier r ∧ oddExponents r then
        1/(4*(r:ℝ)^N*∏ q∈splitSupport r,(q:ℝ)^(r.factorization q/2)) else 0)) := by
  by_cases good : splitMultiplier r
  · simpa only [good,true_and,rowDensity] using count_row_density good.1 en good.2 t
  · simpa only [good,false_and,if_false] using
      nonsplit_rows_density_zero good (by omega : 0<N) (splitSupport r).card t

#print axioms no_gap_three_rows
#print axioms gap_three_rows_iff
#print axioms gap_three_samples_det_iff_rows
#print axioms nonsplit_rows_density_zero
#print axioms count_row_density_all

end ErdosStraus.PrimePositionAllRowDensity
