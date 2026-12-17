import ErdosStraus.PrimePositionRuns

namespace ErdosStraus.PrimePositionCountLift

open Finset PrimePositionCounts

private theorem divisor_count_le {h x z a b : ℕ} (hu : 0<z)
    (hc : (b : ZMod h)=(z : ZMod h)*a) :
    ((x^2).divisors.filter (fun d => h∣d+a)).card ≤
      (((z*x)^2).divisors.filter (fun d => h∣d+b)).card := by
  apply Finset.card_le_card_of_injOn (fun d => z*d)
  · intro d hd
    obtain ⟨dmem,div⟩ := mem_filter.mp hd
    obtain ⟨ddiv,nz⟩ := Nat.mem_divisors.mp dmem
    apply mem_filter.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      rw [mul_pow]
      exact ⟨Nat.mul_dvd_mul (by simp [pow_two]) ddiv,
        mul_ne_zero (pow_ne_zero _ hu.ne') nz⟩
    · rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,hc,←mul_add]
      have e := (ZMod.natCast_eq_zero_iff _ h).mpr div
      rw [Nat.cast_add] at e
      rw [e,mul_zero]
  · intro d _ d' _ he
    exact Nat.eq_of_mul_eq_mul_left hu he

/-- When the smallest denominator is multiplied by a positive integer at
the same gap and prime residue, each old count is a lower bound for the new count. -/
theorem counts_mono {k p r h x u : ℕ} (hp : p.Prime) (hr : r.Prime) (hk : 2≤k)
    (hh : 0<h) (hsmall : h<p) (hrsmall : h<r) (old : k*x=p+h)
    (new : k*(u*x)=r+h) (hu : 0<u) (same : r ≡ p [MOD h]) :
    typeICount k p x ≤ typeICount k r (u*x) ∧
      typeIICount k p x ≤ typeIICount k r (u*x) := by
  have e := (ZMod.natCast_eq_natCast_iff r p h).mpr same
  have ci := divisor_count_le (h:=h) (x:=x) (a:=p*x) (b:=r*(u*x)) hu (by push_cast; rw [e]; ring)
  have cii := divisor_count_le (h:=h) (x:=x) (a:=x) (b:=u*x) hu (by push_cast; rfl)
  constructor
  · rw [typeI_exact hp hk hh hsmall old,typeI_exact hr hk hh hrsmall new]
    exact ci
  · have first := typeII_exact hp hk hh hsmall old
    have next := typeII_exact hr hk hh hrsmall new
    change (binaryCompletionDivisors h x).card ≤ (binaryCompletionDivisors h (u*x)).card at cii
    omega

/-- One seed prime transmits both of its representation-count lower bounds
at a prescribed position to a reduced progression of primes. -/
theorem counts_on_progression {k p h x r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hk : 2≤k) (hh : 0<h) (hsmall : h<p) (hrsmall : h<r)
    (seed : k*x=p+h) (same : r ≡ p [MOD h*(k*x)]) :
    ∃ y, k*y=r+h ∧ typeICount k p x ≤ typeICount k r y ∧
      typeIICount k p x ≤ typeIICount k r y := by
  have dx : 0<k*x := seed ▸ Nat.add_pos_left hp.pos _
  have hku := Nat.ModEq.of_dvd (dvd_mul_left _ h) same
  have dp : k*x ∣ r+h := by
    rw [←Nat.modEq_zero_iff_dvd]
    exact (hku.add_right h).trans (seed ▸ Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  obtain ⟨u,hu⟩ := dp
  have up : 0<u := by by_contra! hz; simp [show u=0 by omega] at hu; omega
  have ne : k*(u*x)=r+h := by rw [hu]; ring
  exact ⟨u*x,ne,counts_mono hp hr hk hh hsmall hrsmall seed ne up
    (Nat.ModEq.of_dvd (dvd_mul_right _ _) same)⟩

/-- The inherited prime class is reduced whenever the seed prime exceeds the gap. -/
theorem seed_coprime {k p h x : ℕ} (hp : p.Prime) (hh : 0<h) (hl : h<p)
    (seed : k*x=p+h) : p.Coprime (h*(k*x)) := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hl.not_ge (Nat.le_of_dvd hh hd))
  rw [seed,Nat.coprime_mul_iff_right]
  exact ⟨hc,by simpa using hc⟩

#print axioms counts_mono
#print axioms counts_on_progression
#print axioms seed_coprime

end ErdosStraus.PrimePositionCountLift
