import ErdosStraus.PrimePositionDoubleLaw
import ErdosStraus.PrimePositionCubicSymmetry

namespace ErdosStraus.PrimePositionNineExact

open Finset PrimePositionCubicSymmetry PrimePositionCounts PrimePositionThreeExact

private def residueCount (m x a : ℕ) : ℕ := ((x^2).divisors.filter fun d => d%m=a).card

private theorem count_unit {x a : ℕ} (v : (ZMod 9)ˣ) (ha : a<9)
    (hv : (v:ZMod 9) = a) : countAt x v = residueCount 9 x a := by
  unfold countAt residueCount
  apply congrArg Finset.card
  ext d
  simp only [mem_filter,hv,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]

private theorem rotate_four {x q : ℕ} (hq : q∈x.primeFactors)
    (hv : x.factorization q=1) (hr : q%9=4)
    (a : ℕ) (ha : a<9) (hc : a.Coprime 9) :
    residueCount 9 x a = residueCount 9 x (a*4%9) := by
  let v := ZMod.unitOfCoprime a hc
  let u := ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 9)
  have uq : (q:ZMod 9)=u := by
    rw [←ZMod.natCast_mod q 9,hr]
    exact (ZMod.coe_unitOfCoprime ..).symm
  have u3 : u^3=1 := by decide
  have vval : (v:ZMod 9)=a := ZMod.coe_unitOfCoprime .. 
  have vu : ((v*u:(ZMod 9)ˣ):ZMod 9) = (a*4%9:ℕ) := by
    rw [Units.val_mul,vval,ZMod.natCast_mod,Nat.cast_mul]
    simp [u]
  exact (count_unit v ha vval).symm.trans ((cubic_rotation hq hv u uq u3 v).trans
    (count_unit _ (Nat.mod_lt _ (by decide)) vu))

private theorem three_lifts (x r : ℕ) (hr : r<3) :
    residueCount 3 x r = residueCount 9 x r + residueCount 9 x (r+3) +
      residueCount 9 x (r+6) := by
  simp only [residueCount,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d _
  split_ifs <;> omega

/-- Each of the three lifts of a nonzero residue modulo three accounts for
exactly one third of its divisors when the gap-nine cubic mark is present. -/
theorem square_lifts_equidistributed {x q a : ℕ} (hq : q∈x.primeFactors)
    (hv : x.factorization q=1) (hr : q%9=4) (ha : a<9) (hu : a%3≠0) :
    3*((x^2).divisors.filter fun d => d%9=a).card =
      ((x^2).divisors.filter fun d => d%3=a%3).card := by
  change 3*residueCount 9 x a = residueCount 3 x (a%3)
  have r1 := rotate_four hq hv hr 1 (by decide) (by decide)
  have r4 := rotate_four hq hv hr 4 (by decide) (by decide)
  have r2 := rotate_four hq hv hr 2 (by decide) (by decide)
  have r8 := rotate_four hq hv hr 8 (by decide) (by decide)
  have s1 := three_lifts x 1 (by decide)
  have s2 := three_lifts x 2 (by decide)
  norm_num at r1 r4 r2 r8 s1 s2
  rcases (show a=1 ∨ a=2 ∨ a=4 ∨ a=5 ∨ a=7 ∨ a=8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> omega

private theorem lift_negative {x q n : ℕ} (hq : q∈x.primeFactors)
    (hv : x.factorization q=1) (hr : q%9=4) (hn : n%3≠0) :
    3*((x^2).divisors.filter fun d => 9∣d+n).card = residueCount 3 x (3-n%3) := by
  let a := (9-n%9)%9
  have ha : a<9 := Nat.mod_lt _ (by decide)
  have h3 : a%3=3-n%3 := by dsimp [a]; omega
  have hu : a%3≠0 := by omega
  have eqc : (x^2).divisors.filter (fun d => 9∣d+n) =
      (x^2).divisors.filter (fun d => d%9=a) := by
    ext d
    simp only [mem_filter,Nat.dvd_iff_mod_eq_zero]
    apply and_congr_right
    intro _
    rw [Nat.add_mod]
    dsimp [a]
    omega
  rw [eqc]
  simpa [residueCount,h3] using square_lifts_equidistributed hq hv hr ha hu

/-- On the marked branch the exact quadratic discrepancy at gap nine is
the corresponding unsigned factor product divided by three. -/
theorem gap_nine_count_formulas {p x q : ℕ} (hp : p.Prime) (hl : 9<p)
    (he : 4*x=p+9) (hq : q∈x.primeFactors) (hv : x.factorization q=1) (hr : q%9=4) :
    6*typeICount 4 p x + threeBias x = (x^2).divisors.card ∧
      3*(2*(typeIICount 4 p x:ℤ) - typeICount 4 p x) =
        if p%3=1 then 0 else (threeBias x:ℤ) := by
  have hp3 : p%3≠0 := by
    intro hz
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hx3 : x%3=p%3 := by omega
  have hpx : (p*x)%3=1 := by
    rw [Nat.mul_mod,hx3]
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [h]
  have hi := typeI_exact hp (by decide : 2≤4) (by decide : 0<9) hl he
  have hii := typeII_exact hp (by decide : 2≤4) (by decide : 0<9) hl he
  change typeICount 4 p x = ((x^2).divisors.filter fun d => 9∣d+p*x).card at hi
  change 2*typeIICount 4 p x+(if 9∣2 then 1 else 0)=((x^2).divisors.filter fun d => 9∣d+x).card at hii
  norm_num at hii
  have ci := lift_negative (n:=p*x) hq hv hr (by omega)
  have cii := lift_negative (n:=x) hq hv hr (by omega)
  rw [←hi,hpx] at ci
  rw [←hii,hx3] at cii
  obtain ⟨diff,total⟩ := square_residue_counts (Nat.mem_primeFactors.mp hq).2.2
    (by rw [Nat.dvd_iff_mod_eq_zero]; omega : ¬3∣x)
  change (residueCount 3 x 1:ℤ) - residueCount 3 x 2 = _ at diff
  change residueCount 3 x 1 + residueCount 3 x 2 = _ at total
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;>
    norm_num [h] at ci cii ⊢ <;> omega

theorem third_doubles_iff {p q : ℕ} (hp : p.Prime) (hl : 9<p) (h4 : p%4=3)
    (hq : q∈(p/4+3).primeFactors) (hv : (p/4+3).factorization q=1) (hr : q%9=4) :
    PrimePositionDoubleLaw.doubles 3 p ↔ p%3=1 := by
  have h := (gap_nine_count_formulas hp hl (show 4*(p/4+3)=p+9 by omega) hq hv hr).2
  have pos : 0<threeBias (p/4+3) := by
    apply prod_pos
    intro _ _
    split <;> omega
  unfold PrimePositionDoubleLaw.doubles
  by_cases hc : p%3=1 <;> simp [hc] at h ⊢ <;> omega

#print axioms square_lifts_equidistributed
#print axioms gap_nine_count_formulas
#print axioms third_doubles_iff

end ErdosStraus.PrimePositionNineExact
