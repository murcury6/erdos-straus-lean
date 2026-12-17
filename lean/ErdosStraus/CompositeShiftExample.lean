import ErdosStraus.CompositeShiftFrontier

namespace ErdosStraus.CompositeShift

private theorem factors_eq (n : ℕ) (l : List ℕ) (hprod : l.prod=n)
    (hprime : ∀ p ∈ l, p.Prime) (hs : l.Sorted (·≤·)) : n.primeFactorsList=l :=
  (List.eq_of_perm_of_sorted (Nat.primeFactorsList_unique hprod hprime) hs (Nat.primeFactorsList_sorted n)).symm

local macro "certify_factors" : tactic => `(tactic|
  apply factors_eq _ _ (by decide) (by simp only [List.forall_mem_cons,List.forall_mem_nil,and_true]; norm_num) (by decide))

/-- Both 4, 9, 14 and 19 shifts miss this prime. In its ordinary 24
cofactor no single prime represents 19 or 23, while two independent
classes produce a genuine ternary expansion. -/
theorem two_class_example :
    let p := 1192451401
    p.Prime ∧ BothShiftsAvoidThree p ∧
      (∀ q : ℕ, q.Prime → q∣(p+9)/10 → q%9=1) ∧
      (∀ q : ℕ, q.Prime → q∣(9*p+1)/10 → q%9=1) ∧
      ¬Nineteen.passes ((p+19)/20).primeFactorsList ∧
      ¬Nineteen.passes ((19*p+1)/20).primeFactorsList ∧
      ¬Fourteen ((p+14)/15) ∧ ¬Fourteen ((14*p+1)/15) ∧
      ¬FactorIn (fun z : ZMod 24 => z=19 ∨ z=23) ((p+24)/25) ∧
      WithFirst 5 p ((p+24)/5) := by
  dsimp only
  have hp : Nat.Prime 1192451401 := by norm_num
  have h₁ : Nat.primeFactorsList 953961121=[37,25782733] := by certify_factors
  have h₂ : Nat.primeFactorsList 238490281=[3469,68749] := by certify_factors
  have h₃ : Nat.primeFactorsList 119245141=[119245141] := by certify_factors
  have h₄ : Nat.primeFactorsList 1073206261=[109,127,77527] := by certify_factors
  have h₅ : Nat.primeFactorsList 59622571=[59622571] := by certify_factors
  have h₆ : Nat.primeFactorsList 1132828831=[67,191,88523] := by certify_factors
  have h₇ : Nat.primeFactorsList 79496761=[79496761] := by certify_factors
  have h₈ : Nat.primeFactorsList 1112954641=[1112954641] := by certify_factors
  have h₉ : Nat.primeFactorsList 47698057=[11,31,137,1021] := by certify_factors
  have check {m : ℕ} {l : List ℕ} (hm : m≠0) (he : m.primeFactorsList=l)
      {P : ℕ → Prop} (h : ∀ q ∈ l, P q) (q : ℕ) (hq : q.Prime) (hd : q∣m) : P q :=
    h q (he ▸ (Nat.mem_primeFactorsList_iff_dvd hm hq).mpr hd)
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨q,hq,hr,hd|hd⟩
    · exact check (by decide) h₁ (P:=fun q => q%4≠3) (by decide) q hq hd hr
    · exact check (by decide) h₂ (P:=fun q => q%4≠3) (by decide) q hq hd hr
  · exact check (by decide) h₃ (by decide)
  · exact check (by decide) h₄ (by decide)
  · change ¬Nineteen.passes (Nat.primeFactorsList 59622571)
    rw [h₅]
    exact fun h => (by decide : ¬7 ≤ Nineteen.weightSum [59622571]) h.2
  · change ¬Nineteen.passes (Nat.primeFactorsList 1132828831)
    rw [h₆]
    exact fun h => (by decide : ¬7 ≤ Nineteen.weightSum [67,191,88523]) h.2
  · rintro ⟨q,hq,hd,hr⟩
    exact hr (check (by decide) h₇ (P:=fun q => (q:ZMod 14)=1) (by decide) q hq hd)
  · rintro ⟨q,hq,hd,hr⟩
    exact hr (check (by decide) h₈ (P:=fun q => (q:ZMod 14)=1) (by decide) q hq hd)
  · rintro ⟨q,hq,hd,hr⟩
    exact check (by decide) h₉ (P:=fun q => ¬((q:ZMod 24)=19 ∨ (q:ZMod 24)=23))
      (by decide) q hq hd hr
  · apply (twentyFour_pair hp (by decide)).1.mpr
    exact Or.inr ⟨⟨11,by decide,by decide,by decide⟩,⟨137,by decide,by decide,by decide⟩⟩

#print axioms two_class_example

end ErdosStraus.CompositeShift
