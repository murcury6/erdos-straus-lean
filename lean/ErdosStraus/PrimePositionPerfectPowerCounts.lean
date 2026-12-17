import ErdosStraus.PrimePositionPerfectPowerRows
import ErdosStraus.PrimePositionBiasBalance
import ErdosStraus.PrimeMultiplierLaw

namespace ErdosStraus.PrimePositionPerfectPowerCounts

open Finset Filter PrimePositionCounts PrimeDensityDiagonal PrimePositionResidueDensity
open PrimePositionPerfectPowerRows PrimePositionBiasProgression PrimePositionBiasCylinder
open PrimePositionBiasTransfer PrimePositionOppositeBias PrimePositionBiasBalance
open PrimePositionThreePowerDensity PrimePositionThreePowerTower PrimePositionBiasGrowth
open scoped Topology Classical

/-- Every pair of counts in the row is an odd perfect-power multiple of
the top pair; the top discrepancy is strictly positive. -/
def countRows (t r d N p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, (4*r^N)*x=p+gap t ∧
  0<discrepancy (4*r^N) p x ∧ ∀ i≤N,
    typeICount (4*r^(N-i)) p (r^i*x)=(2*i+1)^d*typeICount (4*r^N) p x ∧
    typeIICount (4*r^(N-i)) p (r^i*x)=(2*i+1)^d*typeIICount (4*r^N) p x

private theorem stays_fixed {r x : ℕ} (rc : r%3=1)
    (split : ∀ q∈r.primeFactors,q%3=1) (hx : x≠0) (i : ℕ) :
    factorPart 3 2 (r^i*x)=factorPart 3 2 x := by
  have rp : r≠0 := by omega
  have ri := pow_ne_zero i rp
  have skip (q : ℕ) (hq : q∈(r^i).primeFactors) : q%3≠2 := by
    obtain ⟨qr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have := split q (Nat.mem_primeFactors.mpr ⟨qr,qr.dvd_of_dvd_pow dv,rp⟩)
    omega
  unfold factorPart
  rw [Nat.primeFactors_mul ri hx,eq_comm]
  apply prod_subset_one_on_sdiff (subset_union_right)
  · intro q h
    obtain ⟨h,n⟩ := mem_sdiff.mp h
    exact if_neg (skip q ((mem_union.mp h).resolve_right n))
  · intro q hq
    by_cases c : q%3=2
    · have nd : ¬q∣r^i := fun dv => skip q
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,dv,ri⟩) c
      simp only [if_pos c,Nat.factorization_mul ri hx,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
    · simp [c]

private theorem from_discrepancy {t r d N p : ℕ} (rc : r%3=1)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime)
    (large : gap t<p) (raw : powerRows t r d N p)
    (marked : ∀ x : ℕ, (4*r^N)*x=p+gap t → ∀ i≤N, Marks t (r^i*x)) :
    countRows t r d N p := by
  obtain ⟨pc,x,edge,pos,row⟩ := raw
  have gp : 0<gap t := by unfold gap; positivity
  have rp : 0<r := by omega
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  have htop : 2≤4*r^N := le_trans (by decide : 2≤4) (Nat.le_mul_of_pos_right _ (pow_pos rp N))
  have m0 : Marks t x := by simpa using marked x edge 0 (Nat.zero_le _)
  have w0 := relative_discrepancy_identity hp htop large edge m0 pc
  refine ⟨pc,x,edge,pos,?_⟩
  intro i hi
  let k := 4*r^(N-i)
  let y := r^i*x
  let c := (2*i+1)^d
  have ki : 2≤k := le_trans (by decide : 2≤4) (Nat.le_mul_of_pos_right _ (pow_pos rp _))
  have ed : k*y=p+gap t := by
    calc k*y = 4*(r^(N-i)*r^i)*x := by dsimp [k,y]; ring
         _ = _ := by rw [←pow_add,Nat.sub_add_cancel hi,edge]
  have z : discrepancy k p y=(c:ℤ)*discrepancy (4*r^N) p x := by
    simpa only [c,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using row i hi
  have az : (discrepancy k p y).natAbs=c*(discrepancy (4*r^N) p x).natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs z
  have w : weightedCount k p y=c*weightedCount (4*r^N) p x := by
    rw [←relative_discrepancy_identity hp ki large ed (marked x edge i hi) pc,
      stays_fixed rc split hx i,az,mul_assoc,w0]
  have wz := congrArg (fun n : ℕ => (n:ℤ)) w
  dsimp [weightedCount] at wz
  unfold discrepancy at z
  push_cast at wz
  change typeICount k p y=c*typeICount (4*r^N) p x ∧
    typeIICount k p y=c*typeIICount (4*r^N) p x
  constructor <;> zify <;> linarith only [wz,z]

theorem powerRows_of_counts {t r d N p : ℕ} (h : countRows t r d N p) : powerRows t r d N p := by
  obtain ⟨pc,x,edge,pos,rows⟩ := h
  refine ⟨pc,x,edge,pos,?_⟩
  intro i hi
  obtain ⟨one,two⟩ := rows i hi
  unfold discrepancy
  rw [one,two]
  push_cast
  ring

/-- At gap three, the congruence certificate realizes the separate
perfect-power identities for every prime on the cylinder above three. -/
theorem gap_three_count_rows {r d N p : ℕ} (shape : Shape r d) (hp : p.Prime) (large : 3<p)
    (cert : cylinder 0 (4*r^N) (splitSupport r) (fun _=>0) p) : countRows 0 r d N p :=
  from_discrepancy shape.1 (fun q h => (shape.2.2 q h).1) hp large (gap_three_realization shape hp large cert)
    (fun _ _ _ _ _ lt => by omega)

private theorem smaller_witnesses {t h K k p : ℕ} (le : k≤K) (H : witnesses t h K p) :
    witnesses t h k p := by
  intro i hi
  obtain ⟨q,mark,once⟩ := H i hi
  obtain ⟨prime,big,res⟩ := mem_filter.mp mark
  exact ⟨q,mem_filter.mpr ⟨prime,(max_le_max_left h le).trans_lt big,res⟩,once⟩

theorem gap_three_count_iff_power {r d N p : ℕ} (rc : r%3=1)
    (split : ∀ q∈r.primeFactors,q%3=1) (hp : p.Prime) (hl : 3<p) :
    countRows 0 r d N p ↔ powerRows 0 r d N p :=
  ⟨powerRows_of_counts, fun h => from_discrepancy rc split hp hl h
    (fun _ _ _ _ _ lt => by omega)⟩

/-- The entire row of actual count pairs, defined without valuations,
has the same limiting prime density as its signed discrepancy row. -/
theorem count_density_of_power {r d t N : ℕ} {m : ℝ} (rc : r%3=1)
    (split : ∀ q∈r.primeFactors,q%3=1)
    (dist : Tendsto (primeShare (powerRows t r d N)) atTop (𝓝 m)) :
    Tendsto (primeShare (countRows t r d N)) atTop (𝓝 m) := by
  have gp : 0<gap t := by unfold gap; positivity
  have rp : 0<r := by omega
  apply transfer dist
    (union_zero (PrimeMultiplierLaw.prefix_zero (gap t)) (missing_density_zero t (gap t) (4*r^N) gp))
  intro p hp ok
  obtain ⟨large,clean⟩ := not_or.mp ok
  refine ⟨powerRows_of_counts,fun raw => from_discrepancy rc split hp (by omega) raw ?_⟩
  intro x edge i hi
  have ed : (4*r^(N-i))*(r^i*x)=p+gap t := by
    calc _ = 4*(r^(N-i)*r^i)*x := by ring
         _ = _ := by rw [←pow_add,Nat.sub_add_cancel hi,edge]
  apply marks_of_witnesses (by positivity) gp ed
  apply smaller_witnesses _ (Classical.not_not.mp clean)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right rp (Nat.sub_le ..))

theorem count_rows_exact_density {r d : ℕ} (S : Shape r d) (t N : ℕ) (en : 0<N) :
    Tendsto (primeShare (countRows t r d N)) atTop (𝓝 (1/(4*(r:ℝ)^N))) :=
  count_density_of_power S.1 (fun q h => (S.2.2 q h).1) (power_rows_exact_density S t N en)

#print axioms gap_three_count_iff_power
#print axioms count_density_of_power
#print axioms powerRows_of_counts
#print axioms gap_three_count_rows
#print axioms count_rows_exact_density

end ErdosStraus.PrimePositionPerfectPowerCounts
