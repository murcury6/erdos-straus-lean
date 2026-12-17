import ErdosStraus.PrimePositionParity
import Mathlib.GroupTheory.PGroup

namespace ErdosStraus.PrimePositionStabilizer

open Finset PrimePositionCubicSymmetry

/-- Unit residues whose translation preserves every divisor multiplicity. -/
def periods (h x : ℕ) : Subgroup (ZMod h)ˣ where
  carrier := {g | ∀ a, countAt x a = countAt x (a*g)}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk a
    rw [←mul_assoc]
    exact (hg a).trans (hk (a*g))
  inv_mem' := by
    intro g hg a
    simpa [mul_assoc] using (hg (a*g⁻¹)).symm

private theorem sum_count {h x : ℕ} [NeZero h] (hc : x.Coprime h) :
    ∑ a : (ZMod h)ˣ, countAt x a = (x^2).divisors.card := by
  classical
  let unit (d : ℕ) := if hd : d.Coprime h then ZMod.unitOfCoprime d hd else 1
  have left (a : (ZMod h)ˣ) : countAt x a = ((x^2).divisors.filter fun d => unit d=a).card := by
    apply congrArg Finset.card
    ext d
    simp only [mem_filter]
    apply and_congr_right
    intro hd
    have cop := (hc.pow_left 2).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    rw [show unit d = ZMod.unitOfCoprime d cop by unfold unit; rw [dif_pos cop]]
    exact ⟨fun e => Units.ext (by simpa using e),fun e => by
      simpa using congrArg (fun u : (ZMod h)ˣ => (u:ZMod h)) e⟩
  simp_rw [left]
  simpa using sum_card_fiberwise_eq_card_filter (x^2).divisors univ unit

/-- A coset-constant integer weight has total mass divisible by the subgroup order. -/
theorem card_dvd_sum {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (w : G → ℕ) (hw : ∀ a {g}, g∈H → w a=w (a*g)) :
    Nat.card H ∣ ∑ a, w a := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  rw [← Fintype.sum_fiberwise (fun a : G => (a:G ⧸ H)) w]
  apply dvd_sum
  intro z _
  induction z using QuotientGroup.induction_on with
  | H b =>
    let T := {g : G // (g:G ⧸ H) = (b:G ⧸ H)}
    let e : T ≃ H := {
      toFun := fun g => ⟨b⁻¹*g.val,QuotientGroup.eq.mp g.property.symm⟩
      invFun := fun k => ⟨b*k.val,QuotientGroup.eq.mpr (by simp)⟩
      left_inv := by intro g; apply Subtype.ext; simp
      right_inv := by intro g; apply Subtype.ext; simp }
    have same (g : T) : w g.val = w b := by
      simpa using (hw b (QuotientGroup.eq.mp g.property.symm)).symm
    change Nat.card H ∣ ∑ g : T, w g.val
    simp_rw [same]
    rw [sum_const,card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.card_congr e]
    exact dvd_mul_right .. 

/-- The period subgroup order divides the total number of divisors of x². -/
theorem card_periods_dvd {h x : ℕ} [NeZero h] (hc : x.Coprime h) :
    Nat.card (periods h x) ∣ (x^2).divisors.card := by
  rw [←sum_count hc]
  exact card_dvd_sum (periods h x) (countAt x) (fun a _ hg => hg a)

/-- The stabilizer has odd order for every square input coprime to its modulus. -/
theorem card_periods_odd {h x : ℕ} [NeZero h] (hx : 0<x) (hc : x.Coprime h) :
    Odd (Nat.card (periods h x)) := by
  have all : (x^2).divisors.filter (fun d : ℕ => (d:ZMod 1)=x)=(x^2).divisors :=
    filter_eq_self.mpr (fun _ _ => Subsingleton.elim ..)
  have odd := PrimePositionParity.odd_center hx (Nat.coprime_one_right x)
  rw [all] at odd
  exact odd.of_dvd_nat (card_periods_dvd hc)

/-- A unit group of 2-power order permits only the identity period. -/
theorem trivial_of_two_group {h x : ℕ} [NeZero h] (hx : 0<x) (hc : x.Coprime h)
    (hG : IsPGroup 2 (ZMod h)ˣ) : periods h x = ⊥ := by
  have odd := card_periods_odd hx hc
  obtain ⟨n,hn⟩ := (hG.to_subgroup (periods h x)).exists_card_eq
  apply Subgroup.eq_bot_of_card_eq
  cases n with
  | zero => simpa using hn
  | succ n =>
    rw [hn,pow_succ,Nat.odd_iff] at odd
    omega

#print axioms card_dvd_sum
#print axioms card_periods_dvd
#print axioms card_periods_odd
#print axioms trivial_of_two_group

end ErdosStraus.PrimePositionStabilizer
