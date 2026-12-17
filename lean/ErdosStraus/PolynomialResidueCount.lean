import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ErdosStraus.PolynomialResidueCount

private theorem congruence_product {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime)
    {x y : ℕ} (he : ∀ q ∈ S, x ≡ y [MOD q]) : x ≡ y [MOD ∏ q ∈ S, q] := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this (fun q h => (he q h).symm) (by omega)).symm
  apply (Nat.modEq_iff_dvd' hxy).mpr
  exact Finset.prod_primes_dvd _ (fun q h => Nat.prime_iff.mp (hp q h))
    (fun q h => (Nat.modEq_iff_dvd' hxy).mp (he q h))

/-- For each complete period the tuple of local residues is equidistributed,
including the case of empty local residue sets. -/
theorem count_complete_periods (S : Finset ℕ) (R : ℕ → Finset ℕ) (C : ℕ)
    (hp : ∀ q ∈ S, q.Prime) (hR : ∀ q ∈ S, R q ⊆ Finset.range q) :
    ((Finset.range (C*∏ q ∈ S, q)).filter (fun j => ∀ q ∈ S, j%q ∈ R q)).card =
      C*∏ q ∈ S, (R q).card := by
  classical
  let P := ∏ q ∈ S, q
  have hP : 0 < P := Finset.prod_pos fun q h => (hp q h).pos
  let full (j : Fin (C*P)) : Fin C × (∀ q : S, Fin q.val) :=
    (⟨j.val/P,(Nat.div_lt_iff_lt_mul hP).mpr j.isLt⟩,
      fun q => ⟨j.val%q.val,Nat.mod_lt _ (hp q q.property).pos⟩)
  have hi : Function.Injective full := by
    intro x y he
    have hd : x.val/P = y.val/P := congrArg (fun v => (v.1 : Fin C).val) he
    have hm : x.val%P = y.val%P := by
      apply congruence_product hp
      intro q hq
      exact congrArg (fun v : Fin C × (∀ t : S, Fin t.val) => (v.2 ⟨q,hq⟩).val) he
    apply Fin.ext
    calc
      x.val = x.val%P + P*(x.val/P) := (Nat.mod_add_div ..).symm
      _ = y.val%P + P*(y.val/P) := by rw [hm,hd]
      _ = y.val := Nat.mod_add_div ..
  have hfull : Function.Surjective full := ((Fintype.bijective_iff_injective_and_card full).mpr
    ⟨hi,by simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_pi];
           rw [Finset.prod_coe_sort S (fun q => q)]⟩).2
  let W := (Finset.range (C*P)).filter (fun j => ∀ q ∈ S, j%q ∈ R q)
  let index (j : W) : Fin (C*P) := ⟨j.val,Finset.mem_range.mp (Finset.mem_filter.mp j.prop).1⟩
  let encode (j : W) : Fin C × (∀ q : S, R q.val) :=
    ((full (index j)).1, fun q => ⟨j.val%q.val,(Finset.mem_filter.mp j.prop).2 q q.prop⟩)
  have henc : Function.Injective encode := by
    intro x y he
    apply Subtype.ext
    apply congrArg Fin.val (hi (a₁ := index x) (a₂ := index y) ?_)
    apply Prod.ext
    · exact congrArg (fun v : Fin C × (∀ t : S, R t.val) => v.1) he
    funext q
    exact Fin.ext (congrArg (fun v : Fin C × (∀ t : S, R t.val) => (v.2 q).val) he)
  have hsur : Function.Surjective encode := by
    rintro ⟨i,t⟩
    let t' (q : S) : Fin q.val := ⟨(t q).val,Finset.mem_range.mp (hR q q.prop (t q).prop)⟩
    obtain ⟨j,he⟩ := hfull (i,t')
    have hr (q : S) : j.val%q.val = (t q).val :=
      congrArg (fun v : Fin C × (∀ r : S, Fin r.val) => (v.2 q).val) he
    let w : W := ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
      fun q hq => (hr ⟨q,hq⟩) ▸ (t ⟨q,hq⟩).prop⟩⟩
    refine ⟨w,Prod.ext ?_ ?_⟩
    · exact congrArg (fun v : Fin C × (∀ t : S, Fin t.val) => v.1) he
    funext q
    exact Subtype.ext (hr q)
  have hcard := Fintype.card_congr (Equiv.ofBijective encode ⟨henc,hsur⟩)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_pi,
    Finset.prod_coe_sort S (fun q => (R q).card)] using hcard

set_option maxHeartbeats 800000 in
/-- The count on an arbitrary initial interval differs from the CRT main
term by at most one for each admissible residue tuple. -/
theorem residue_intersection_error (S : Finset ℕ) (R : ℕ → Finset ℕ) (X : ℕ)
    (hp : ∀ q ∈ S, q.Prime) (hR : ∀ q ∈ S, R q ⊆ Finset.range q) :
    |(((Finset.range X).filter (fun j => ∀ q ∈ S, j%q ∈ R q)).card : ℝ) -
      X * ∏ q ∈ S, ((R q).card : ℝ)/q| ≤ ∏ q ∈ S, ((R q).card : ℝ) := by
  let P := ∏ q ∈ S, q
  let A := ∏ q ∈ S, (R q).card
  let K := X/P
  let count (N : ℕ) := ((Finset.range N).filter (fun j => ∀ q ∈ S, j%q ∈ R q)).card
  have hP : 0 < P := Finset.prod_pos fun q h => (hp q h).pos
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hperiod (C : ℕ) : count (C*P) = C*A := count_complete_periods S R C hp hR
  have hmono : Monotone count := fun _ _ h => Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono h))
  have hlo : K*P ≤ X := Nat.div_mul_le_self .. 
  have hup : X ≤ (K+1)*P := ((Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self K)).le
  have hl := hmono hlo
  have hu := hmono hup
  rw [hperiod] at hl hu
  have hlR : (K : ℝ)*A ≤ count X := by exact_mod_cast hl
  have huR : (count X : ℝ) ≤ (K+1)*A := by exact_mod_cast hu
  have hL : (K : ℝ) ≤ (X : ℝ)/P := (le_div_iff₀ hPR).mpr (by exact_mod_cast hlo)
  have hU : (X : ℝ)/P ≤ K+1 := (div_le_iff₀ hPR).mpr (by exact_mod_cast hup)
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hmass : (∏ q ∈ S, ((R q).card : ℝ)/q) = (A : ℝ)/P := by
    rw [Finset.prod_div_distrib]; simp [A,P]
  have hprod : (∏ q ∈ S, ((R q).card : ℝ)) = A := by simp [A]
  rw [hmass,hprod,show (X : ℝ)*((A : ℝ)/P) = ((X : ℝ)/P)*A by ring]
  change |(count X : ℝ)-_| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hlR,huR,mul_le_mul_of_nonneg_right hL hA,
    mul_le_mul_of_nonneg_right hU hA]

#print axioms residue_intersection_error

end ErdosStraus.PolynomialResidueCount
