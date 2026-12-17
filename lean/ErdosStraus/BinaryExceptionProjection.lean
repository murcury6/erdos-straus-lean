import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.Abel

namespace ErdosStraus.BinaryExceptionProjection

open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- Differences in the indicated coordinates, with the free subgroup initially H. -/
def difference (F : AddSubgroup G → ℤ) : List G → AddSubgroup G → ℤ
  | [], H => F H
  | g :: l, H => difference F l H - difference F l (H ⊔ AddSubgroup.zmultiples g)

private theorem difference_invariant (F : AddSubgroup G → ℤ) (a : G)
    (l : List G) (H : AddSubgroup G)
    (h : ∀ K, H ≤ K → F (K ⊔ AddSubgroup.zmultiples a) = F K) :
    difference F l (H ⊔ AddSubgroup.zmultiples a) = difference F l H := by
  induction l generalizing H with
  | nil => exact h H le_rfl
  | cons g l ih =>
    simp only [difference]
    rw [ih H h, sup_right_comm, ih (H ⊔ AddSubgroup.zmultiples g)
      (fun K hK => h K (le_trans le_sup_left hK))]

/-- A coordinate acting as a period kills its mixed difference. -/
theorem zero_of_period (F : AddSubgroup G → ℤ) {a : G} {l : List G} (ha : a ∈ l)
    (H : AddSubgroup G)
    (h : ∀ K, H ≤ K → F (K ⊔ AddSubgroup.zmultiples a) = F K) :
    difference F l H = 0 := by
  induction l generalizing H with
  | nil => simp at ha
  | cons g l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [difference, difference_invariant F a l H h, sub_self]
    · simp only [difference]
      rw [ih ha H h, ih ha (H ⊔ AddSubgroup.zmultiples g)
        (fun K hK => h K (le_trans le_sup_left hK)), sub_self]

/-- Saturating coordinates that generate H rules out every term where
some remaining coordinate already belongs to H. -/
theorem zero_of_mem_free_subgroup (F : AddSubgroup G → ℤ)
    {g : G} {l : List G} (hg : g ∈ l) {H : AddSubgroup G} (hH : g ∈ H) :
    difference F l H = 0 := by
  apply zero_of_period F hg H
  intro K hK
  rw [sup_eq_left.mpr ((AddSubgroup.zmultiples_le).mpr (hK hH))]

/-- A box records its unrestricted subgroup and its difference coordinates. -/
abbrev Box (G : Type*) [AddCommGroup G] := AddSubgroup G × List G

private def refineBoxes (g : G) : List (Box G) → List (Box G)
  | [] => []
  | (H,l) :: bs => (H ⊔ AddSubgroup.zmultiples g, l) :: (H,g :: l) :: refineBoxes g bs

def boxes : List G → List (Box G)
  | [] => [(⊥, [])]
  | g :: l => refineBoxes g (boxes l)

private theorem refine_sum (g : G) (F : AddSubgroup G → ℤ) (bs : List (Box G)) :
    ((refineBoxes g bs).map (fun b => difference F b.2 b.1)).sum =
    (bs.map (fun b => difference F b.2 b.1)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨H,l⟩ := b
    simp only [refineBoxes,List.map_cons,List.sum_cons,difference,ih]
    abel

/-- Exact subgroup/difference expansion at the trivial subgroup. -/
theorem box_expansion (F : AddSubgroup G → ℤ) (l : List G) :
    ((boxes l).map (fun b => difference F b.2 b.1)).sum = F ⊥ := by
  induction l with
  | nil => simp [boxes,difference]
  | cons g l ih => exact (refine_sum g F (boxes l)).trans ih

private theorem shifted_difference (F : AddSubgroup G → ℤ) (K : AddSubgroup G)
    (l : List G) (H : AddSubgroup G) :
    difference (fun R => F (R ⊔ K)) l H = difference F l (H ⊔ K) := by
  induction l generalizing H with
  | nil => rfl
  | cons g l ih => simp only [difference,ih]; rw [sup_right_comm H K]

private theorem refined_mem {g : G} {bs : List (Box G)} {b : Box G}
    (hb : b ∈ refineBoxes g bs) :
    ∃ c ∈ bs, b = (c.1 ⊔ AddSubgroup.zmultiples g,c.2) ∨ b = (c.1,g::c.2) := by
  induction bs with
  | nil => simp [refineBoxes] at hb
  | cons c cs ih =>
    obtain ⟨H,l⟩ := c
    simp only [refineBoxes,List.mem_cons] at hb
    rcases hb with hb | hb | hb
    · exact ⟨_,List.mem_cons_self,Or.inl hb⟩
    · exact ⟨_,List.mem_cons_self,Or.inr hb⟩
    · obtain ⟨d,hd,he⟩ := ih hb
      exact ⟨d,List.mem_cons_of_mem _ hd,he⟩

private theorem covers_input {g : G} {l : List G} (hg : g ∈ l)
    {b : Box G} (hb : b ∈ boxes l) : g ∈ b.1 ∨ g ∈ b.2 := by
  induction l generalizing b with
  | nil => simp at hg
  | cons a l ih =>
    obtain ⟨c,hc,hs | hd⟩ := refined_mem hb
    · rw [hs]
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inl ((show AddSubgroup.zmultiples g ≤ c.1 ⊔ AddSubgroup.zmultiples g
            from le_sup_right) (AddSubgroup.mem_zmultiples g))
      · rcases ih hg hc with h | h
        · exact Or.inl ((show c.1 ≤ c.1 ⊔ AddSubgroup.zmultiples a from le_sup_left) h)
        · exact Or.inr h
    · rw [hd]
      rcases List.mem_cons.mp hg with rfl | hg
      · exact Or.inr List.mem_cons_self
      · rcases ih hg hc with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- Passing to a quotient with kernel K retains exactly the box terms
whose free subgroup contains K. Subtracting this identity from
`box_expansion` isolates the population first failing at a lifting step. -/
theorem quotient_box_expansion (F : AddSubgroup G → ℤ) (K : AddSubgroup G)
    (l : List G) (hK : ∀ g ∈ K, g ∈ l) :
    (by classical exact ((boxes l).map (fun b =>
      if K ≤ b.1 then difference F b.2 b.1 else 0)).sum) = F K := by
  classical
  have same (b : Box G) (hb : b ∈ boxes l) :
      (if K ≤ b.1 then difference F b.2 b.1 else 0) =
        difference (fun R => F (R ⊔ K)) b.2 b.1 := by
    rw [shifted_difference]
    split_ifs with h
    · rw [sup_eq_left.mpr h]
    · obtain ⟨g,hg,hg'⟩ : ∃ g ∈ K, g ∉ b.1 := by
        by_contra! hall
        exact h hall
      exact (zero_of_mem_free_subgroup F ((covers_input (hK g hg) hb).resolve_left hg')
        ((show K ≤ b.1 ⊔ K from le_sup_right) hg)).symm
  have hs := congrArg List.sum (List.map_congr_left (l := boxes l) same)
  exact hs.trans (by simpa using box_expansion (fun R => F (R ⊔ K)) l)

private theorem coe_sup (H K : AddSubgroup G) :
    (↑(H ⊔ K) : Set G) = (H : Set G) + (K : Set G) :=
  Set.ext (fun _ => AddSubgroup.mem_sup)

/-- A period of the reachable set forces cancellation in the actual exception indicator.
Here adding a cyclic subgroup saturates that residue coordinate. -/
theorem exception_difference_zero {a e : G} {l : List G} (ha : a ∈ l)
    (A : Set G) (H : AddSubgroup G)
    (period : (A + (H : Set G)) + (AddSubgroup.zmultiples a : Set G) = A + (H : Set G)) :
    difference (fun K => by classical exact if e ∈ A + (K : Set G) then 0 else 1) l H = 0 := by
  classical
  apply zero_of_period _ ha H
  intro K hK
  have addHK : (H : Set G) + (K : Set G) = K := by rw [← coe_sup, sup_eq_right.mpr hK]
  have eqset : A + (↑(K ⊔ AddSubgroup.zmultiples a) : Set G) = A + (K : Set G) := by
    rw [coe_sup, ← addHK]
    calc A + ((↑H + ↑K) + (↑(AddSubgroup.zmultiples a) : Set G)) =
        ((A + ↑H) + (↑(AddSubgroup.zmultiples a) : Set G)) + ↑K := by
          simp only [add_assoc]
          rw [add_comm (K : Set G) (AddSubgroup.zmultiples a : Set G)]
      _ = A + (↑H + ↑K) := by rw [period, add_assoc]
  simp only [eqset]

end ErdosStraus.BinaryExceptionProjection
