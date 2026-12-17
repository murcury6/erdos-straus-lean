import ErdosStraus.PolynomialRootSupply
import Mathlib.GroupTheory.OrderOfElement

namespace ErdosStraus.BinomialShift

open Polynomial

/-- The indicated polynomial takes every value modulo all sufficiently
large primes congruent to minus one modulo d. -/
def SurjectiveOnPrimeClass (G : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ B : ℕ, ∀ q : ℕ, q.Prime → B<q → d∣q+1 →
    Function.Surjective (G.map (Int.castRingHom (ZMod q))).eval

theorem surjectiveOnPrimeClass_affine (a b : ℤ) (ha : a≠0) :
    SurjectiveOnPrimeClass (Polynomial.C a*Polynomial.X+Polynomial.C b) 1 := by
  refine ⟨a.natAbs,?_⟩
  intro q hq hbig _ y
  letI : Fact q.Prime := ⟨hq⟩
  have hn : (a:ZMod q)≠0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
    have hnat : q ∣ a.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    exact (not_le_of_gt hbig) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hnat)
  refine ⟨(y-b)/a,?_⟩
  simp
  field_simp
  ring

/-- For odd r and q congruent to minus one modulo r, the r-th power
map permutes the prime field. -/
theorem surjectiveOnPrimeClass_odd_power (r : ℕ) (hr : Odd r) :
    SurjectiveOnPrimeClass ((Polynomial.X : Polynomial ℤ)^r) r := by
  refine ⟨0,?_⟩
  intro q hq _ hd y
  letI : Fact q.Prime := ⟨hq⟩
  have hg₁ := Nat.gcd_dvd_left r (q-1)
  have hg₂ := Nat.gcd_dvd_right r (q-1)
  have hg : Nat.gcd r (q-1) ∣ 2 := by
    have hh := Nat.dvd_sub (hg₁.trans hd) hg₂
    rwa [show q+1-(q-1)=2 by have := hq.two_le; omega] at hh
  have hcop : (q-1).Coprime r := by
    apply Nat.Coprime.symm
    change Nat.gcd r (q-1)=1
    apply Nat.dvd_one.mp
    simpa [hr.coprime_two_right.gcd_eq_one] using Nat.dvd_gcd hg₁ hg
  have hc : (Nat.card (ZMod q)ˣ).Coprime r := by
    simpa [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hq] using hcop
  by_cases hy : y=0
  · exact ⟨0,by simp [hy,hr.pos.ne']⟩
  obtain ⟨u,hu⟩ := hc.pow_left_bijective.surjective (Units.mk0 y hy)
  exact ⟨u,by simpa using congrArg Units.val hu⟩

theorem SurjectiveOnPrimeClass.comp {F G : Polynomial ℤ} {a b : ℕ}
    (hf : SurjectiveOnPrimeClass F a) (hg : SurjectiveOnPrimeClass G b) :
    SurjectiveOnPrimeClass (F.comp G) (a*b) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨max B D,?_⟩
  intro q hp hlarge hd y
  obtain ⟨z,hz⟩ := hB q hp ((le_max_left ..).trans_lt hlarge) ((dvd_mul_right ..).trans hd) y
  obtain ⟨x,hx⟩ := hD q hp ((le_max_right ..).trans_lt hlarge) ((dvd_mul_left ..).trans hd) z
  refine ⟨x,?_⟩
  dsimp only at hx hz ⊢
  rw [Polynomial.map_comp,Polynomial.eval_comp,hx,hz]

/-- A polynomial admitting enough shifted roots retains the same supply
after a substitution that permutes the designated prime fields. -/
theorem HasPolynomialRootSupply.comp {F G : Polynomial ℤ} {b : ℕ}
    (hf : HasPolynomialRootSupply F) (hb : 0<b) (hg : SurjectiveOnPrimeClass G b) :
    HasPolynomialRootSupply (F.comp G) := by
  obtain ⟨B,hB⟩ := hg
  intro k d z W hk hd
  obtain ⟨S,hS⟩ := hf k (b*d) z W hk (Nat.mul_pos hb hd)
  let T : PolynomialRootClasses (F.comp G) k d z := {
    shifts := S.shifts
    modulus := S.modulus
    classes := S.classes
    cutoff := max S.cutoff B
    admissible := S.admissible
    reduced := S.reduced
    roots := by
      intro s hs q hp hbig hc
      obtain ⟨hv,y,hy⟩ := S.roots s hs q hp ((le_max_left ..).trans_lt hbig) hc
      obtain ⟨x,hx⟩ := hB q hp ((le_max_right ..).trans_lt hbig)
        (((dvd_mul_right b d).trans (dvd_mul_right _ s)).trans hv) y
      refine ⟨?_,x,?_⟩
      · rw [mul_assoc] at hv; exact (dvd_mul_left ..).trans hv
      · dsimp only at hx; rwa [Polynomial.map_comp,Polynomial.eval_comp,hx]
  }
  exact ⟨T,hS⟩

#print axioms surjectiveOnPrimeClass_odd_power
#print axioms HasPolynomialRootSupply.comp

end ErdosStraus.BinomialShift
