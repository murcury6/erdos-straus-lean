import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ByContra

namespace ErdosStraus.BinaryExceptionExtremal

open Finset
open scoped Pointwise

/-- The three choices contributed by a signed additive block. -/
def signedTriple {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) : Finset G :=
  {0, a, -a}

/-- Adding a signed block creates at least two elements whenever its sum still
has a point that leaves the set under translation by the block generator. -/
theorem card_add_signedTriple_of_nonperiod {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (a x : G) (hx : x ∈ s + signedTriple a)
    (hexit : x + a ∉ s + signedTriple a) : s.card + 2 ≤ (s + signedTriple a).card := by
  have hs : s ⊆ s + signedTriple a := fun z hz =>
    mem_add.mpr ⟨z, hz, 0, by simp [signedTriple], add_zero z⟩
  have hxout : x ∉ s := fun h => hexit (mem_add.mpr ⟨x, h, a, by simp [signedTriple], rfl⟩)
  have hdown : ¬∀ z ∈ s, z - a ∈ s := by
    intro hall
    have hinj : Function.Injective (fun z : G => z - a) := by
      intro y z he
      simpa using congrArg (· + a) he
    have heq : s.image (· - a) = s := eq_of_subset_of_card_le
      (image_subset_iff.mpr hall) (card_image_of_injective _ hinj).ge
    have hplus (z : G) (hz : z ∈ s) : z + a ∈ s := by
      obtain ⟨y, hy, he⟩ := mem_image.mp (heq.symm ▸ hz : z ∈ s.image (· - a))
      simpa [← he] using hy
    obtain ⟨z, hz, b, hb, hzb⟩ := mem_add.mp hx
    apply hxout
    rw [← hzb]
    simp only [signedTriple, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simpa using hz
    · exact hplus z hz
    · simpa [sub_eq_add_neg] using hall z hz
  push_neg at hdown
  obtain ⟨z, hz, hout⟩ := hdown
  have hy : z - a ∈ s + signedTriple a := mem_add.mpr
    ⟨z, hz, -a, by simp [signedTriple], (sub_eq_add_neg z a).symm⟩
  have hne : x ≠ z - a := fun he => hexit (by simpa [he] using hs hz)
  have htwo : insert x (insert (z-a) s) ⊆ s + signedTriple a :=
    insert_subset hx (insert_subset hy hs)
  have hcard := card_le_card htwo
  rw [card_insert_of_notMem (by simpa [hne] using hxout), card_insert_of_notMem hout] at hcard
  omega

/-- Add the indicated signed blocks to the initial finite set. -/
def signedSums {G : Type*} [AddCommGroup G] [DecidableEq G] (s : Finset G) (l : List G) :
    Finset G := l.foldl (fun u a => u + signedTriple a) s

private theorem closed_signedSums {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (l : List G) (a : G) (h : ∀ x ∈ s, x + a ∈ s) :
    ∀ x ∈ signedSums s l, x + a ∈ signedSums s l := by
  induction l generalizing s with
  | nil => exact h
  | cons b l ih =>
    apply ih (s + signedTriple b)
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨y + a, h y hy, z, hz, add_right_comm y a z⟩

/-- If none of the block generators is a period of the final sum, every
block added to the initial set gains at least two elements. -/
theorem card_signedSums_of_nonperiods {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (l : List G)
    (h : ∀ a ∈ l, ∃ x ∈ signedSums s l, x + a ∉ signedSums s l) :
    s.card + 2 * l.length ≤ (signedSums s l).card := by
  induction l generalizing s with
  | nil => simp [signedSums]
  | cons a l ih =>
    obtain ⟨x, hx, hexit⟩ := h a (by simp)
    have hw : ∃ y ∈ s + signedTriple a, y + a ∉ s + signedTriple a := by
      by_contra! hall
      exact hexit (closed_signedSums (s + signedTriple a) l a hall x hx)
    obtain ⟨y, hy, hleave⟩ := hw
    have hfirst := card_add_signedTriple_of_nonperiod s a y hy hleave
    have htail := ih (s + signedTriple a) (fun b hb => h b (by simp [hb]))
    change s.card + 2 * (l.length + 1) ≤ (signedSums (s + signedTriple a) l).card
    omega

/-- A missing group element and absence of the indicated periods imply the
sharp upper bound on the number of nonzero signed blocks. -/
theorem signed_length_bound {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (l : List G) (j : G) (hj : j ∉ signedSums {0} l)
    (h : ∀ a ∈ l, ∃ x ∈ signedSums {0} l, x + a ∉ signedSums {0} l) :
    2 * (l.length + 1) ≤ Fintype.card G := by
  have hg := card_signedSums_of_nonperiods ({0} : Finset G) l h
  simp only [card_singleton] at hg
  have hm := card_le_card (subset_univ (insert j (signedSums {0} l)))
  rw [card_insert_of_notMem hj, card_univ] at hm
  omega

/-- Put any selected pair first. At maximum length the pair has sumset of
cardinality at most five. -/
theorem pair_card_le_five_at_maximum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a b j : G) (l : List G) (hsize : Fintype.card G = 2 * (l.length + 3))
    (hj : j ∉ signedSums (signedTriple a + signedTriple b) l)
    (h : ∀ c ∈ l, ∃ x ∈ signedSums (signedTriple a + signedTriple b) l,
      x + c ∉ signedSums (signedTriple a + signedTriple b) l) :
    (signedTriple a + signedTriple b).card ≤ 5 := by
  have hg := card_signedSums_of_nonperiods (signedTriple a + signedTriple b) l h
  have hm := card_le_card (subset_univ (insert j (signedSums (signedTriple a + signedTriple b) l)))
  rw [card_insert_of_notMem hj, card_univ, hsize] at hm
  omega

/-- Two three-element signed blocks with sumset of size at most five force
the second element into the five short multiples of the first. -/
theorem short_multiples_of_pair_card_le_five {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a b : G) (ha : (signedTriple a).card = 3)
    (hpair : (signedTriple a + signedTriple b).card ≤ 5) :
    b = 0 ∨ b = a ∨ b = -a ∨ b = a + a ∨ b = -(a + a) := by
  let shifted := (signedTriple a).image (fun z => b + z)
  have hsub : signedTriple a ∪ shifted ⊆ signedTriple a + signedTriple b := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_add.mpr ⟨x, hx, 0, by simp [signedTriple], add_zero x⟩
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact mem_add.mpr ⟨z, hz, b, by simp [signedTriple], add_comm z b⟩
  have hinter : ¬ Disjoint (signedTriple a) shifted := by
    intro hd
    have h := (card_le_card hsub).trans hpair
    have hc : shifted.card = 3 := (card_image_of_injective _ (add_right_injective b)).trans ha
    rw [card_union_of_disjoint hd, ha, hc] at h
    omega
  obtain ⟨x, hx, hshift⟩ := not_disjoint_iff.mp hinter
  obtain ⟨z, hz, heq⟩ := mem_image.mp hshift
  rw [eq_sub_of_add_eq heq]
  simp only [signedTriple, mem_insert, mem_singleton] at hx hz
  rcases hx with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp [sub_eq_add_neg]

/-- In an even cyclic group, generators map to one under reduction modulo two.
For any such pair a size-five sumset forces agreement up to sign. -/
theorem same_direction_of_pair_card_le_five {G : Type*} [AddCommGroup G] [DecidableEq G]
    (χ : G →+ ZMod 2) (a b : G) (ha : (signedTriple a).card = 3)
    (hodd : χ a = 1) (hodd' : χ b = 1)
    (hpair : (signedTriple a + signedTriple b).card ≤ 5) : b = a ∨ b = -a := by
  rcases short_multiples_of_pair_card_le_five a b ha hpair with h | h | h | h | h
  · rw [h, map_zero] at hodd'
    contradiction
  · exact Or.inl h
  · exact Or.inr h
  · rw [h, map_add, hodd] at hodd'
    exact False.elim ((by decide : (1 : ZMod 2) + 1 ≠ 1) hodd')
  · rw [h, map_neg, map_add, hodd] at hodd'
    exact False.elim ((by decide : -((1 : ZMod 2) + 1) ≠ 1) hodd')

private theorem image_signedTriple {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (a : G) :
    (signedTriple a).image f = signedTriple (f a) := by simp [signedTriple]

/-- The equality of the two integer coefficient sets `[-3,3]` survives in
every abelian group, including groups where some of the multiples coincide. -/
theorem triple_add_double {G : Type*} [AddCommGroup G] [DecidableEq G] (a : G) :
    signedTriple a + signedTriple (a + a) = signedTriple a + signedTriple a + signedTriple a := by
  have h : signedTriple (1 : ℤ) + signedTriple 2 =
      signedTriple 1 + signedTriple 1 + signedTriple 1 := by decide
  have h' := congrArg (fun u : Finset ℤ => u.image (zmultiplesHom G a)) h
  simpa only [image_add, image_signedTriple, zmultiplesHom_apply, one_zsmul, two_zsmul] using h'

/-- An aperiodic pair of signed triples of total size at most five has a
single direction, even in an arbitrary abelian ambient group. -/
theorem same_direction_of_nonperiodic_pair {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a b : G) (hb : b ≠ 0) (ha : (signedTriple a).card = 3)
    (hpair : (signedTriple a + signedTriple b).card ≤ 5)
    (hnp : ∃ x ∈ signedTriple a + signedTriple b, x + a ∉ signedTriple a + signedTriple b) :
    b = a ∨ b = -a := by
  have hbad (heq : signedTriple b = signedTriple (a + a)) : False := by
    have hsum : signedSums ({0} : Finset G) [a, a, a] = signedTriple a + signedTriple b := by
      change (0 : Finset G) + signedTriple a + signedTriple a + signedTriple a = _
      rw [zero_add, heq, triple_add_double]
    have hg := card_signedSums_of_nonperiods ({0} : Finset G) [a, a, a] (by
      intro c hc
      have hc' : c = a := by simpa using hc
      simpa only [hc', hsum] using hnp)
    rw [hsum] at hg
    simp only [card_singleton, List.length_cons, List.length_nil] at hg
    omega
  rcases short_multiples_of_pair_card_le_five a b ha hpair with h | h | h | h | h
  · exact (hb h).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (hbad (congrArg signedTriple h)).elim
  · apply (hbad _).elim
    ext x
    simp [h, signedTriple, or_comm, or_assoc]

private theorem signedSums_eq_list_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (l : List G) : signedSums s l = s + (l.map signedTriple).sum := by
  induction l generalizing s with
  | nil => simp [signedSums]
  | cons a l ih =>
    change signedSums (s + signedTriple a) l = s + ((a :: l).map signedTriple).sum
    simp [ih, add_assoc]

private theorem signedTriple_card_of_nonperiod {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a : G) (s : Finset G) (hnp : ∃ x ∈ signedTriple a + s, x + a ∉ signedTriple a + s) :
    (signedTriple a).card = 3 := by
  obtain ⟨x, hx, hleave⟩ := hnp
  have hn : a ≠ 0 := fun h => hleave (by simpa [h] using hx)
  have hd : a ≠ -a := by
    intro he
    have hdouble : a + a = 0 := (congrArg (a + ·) he).trans (add_neg_cancel a)
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    apply hleave
    refine mem_add.mpr ⟨y + a, ?_, z, hz, add_right_comm y a z⟩
    simp only [signedTriple, mem_insert, mem_singleton] at hy ⊢
    rcases hy with rfl | rfl | rfl <;> simp [hdouble]
  simp [signedTriple, hn, hd, Ne.symm hn]

/-- Every entry of a longest nonempty aperiodic sequence missing a target
equals its first entry up to sign. The hypotheses only require that each
individual generator fails to be a period of the full signed sum. -/
theorem all_same_direction_at_maximum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a j : G) (l : List G) (hsize : Fintype.card G = 2 * (l.length + 2))
    (hj : j ∉ signedSums {0} (a :: l))
    (h : ∀ c ∈ a :: l, ∃ x ∈ signedSums {0} (a :: l), x + c ∉ signedSums {0} (a :: l)) :
    ∀ b ∈ a :: l, b = a ∨ b = -a := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Or.inl rfl
  let rest := l.erase b
  have hp : (a :: l).Perm (a :: b :: rest) := List.Perm.cons a (List.perm_cons_erase hb)
  have hsum : signedSums {0} (a :: l) = signedSums (signedTriple a + signedTriple b) rest := by
    calc
      _ = signedSums {0} (a :: b :: rest) := by
        rw [signedSums_eq_list_sum, signedSums_eq_list_sum, (hp.map signedTriple).sum_eq]
      _ = _ := by
        change signedSums ((0 : Finset G) + signedTriple a + signedTriple b) rest = _
        rw [zero_add]
  rw [hsum] at hj h
  have hlen := hp.length_eq
  simp only [List.length_cons] at hlen
  have hpair := pair_card_le_five_at_maximum a b j rest (by omega) hj (fun c hc =>
    h c (hp.mem_iff.mpr (by simp [hc])))
  obtain ⟨x, hx, he⟩ := h a (by simp)
  have hlocal : ∃ y ∈ signedTriple a + signedTriple b, y + a ∉ signedTriple a + signedTriple b := by
    by_contra! hall
    exact he (closed_signedSums _ rest a hall x hx)
  have hbn : b ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := h b (by simp [hb])
    exact fun hb0 => hy' (by simpa [hb0] using hy)
  exact same_direction_of_nonperiodic_pair a b hbn
    (signedTriple_card_of_nonperiod a (signedTriple b) hlocal) hpair hlocal

private theorem signedSums_mem_subgroup {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) (s : Finset G) (l : List G) (hs : ∀ x ∈ s, x ∈ H)
    (hl : ∀ a ∈ l, a ∈ H) : ∀ x ∈ signedSums s l, x ∈ H := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    apply ih (s + signedTriple a)
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
      apply H.add_mem (hs y hy)
      have ha := hl a (by simp)
      simp only [signedTriple, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact H.zero_mem
      · exact ha
      · exact H.neg_mem ha
    · exact fun y hy => hl y (by simp [hy])

/-- The common direction generates the entire ambient group for every
nonempty maximum-length sequence. -/
theorem generates_at_maximum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a j : G) (l : List G) (hsize : Fintype.card G = 2 * (l.length + 2))
    (hj : j ∉ signedSums {0} (a :: l))
    (h : ∀ c ∈ a :: l, ∃ x ∈ signedSums {0} (a :: l), x + c ∉ signedSums {0} (a :: l)) :
    AddSubgroup.zmultiples a = ⊤ := by
  let H := AddSubgroup.zmultiples a
  have hain : a ∈ H := AddSubgroup.mem_zmultiples a
  have hsub : ∀ x ∈ signedSums {0} (a :: l), x ∈ H := by
    apply signedSums_mem_subgroup H
    · simp
    · intro c hc
      rcases all_same_direction_at_maximum a j l hsize hj h c hc with rfl | rfl
      · exact hain
      · exact H.neg_mem hain
  apply top_unique
  intro g _
  by_contra hg
  have hout : g + a ∉ H := fun hh => hg (by simpa using H.sub_mem hh hain)
  have hn : a ≠ 0 := by
    obtain ⟨x, hx, he⟩ := h a (by simp)
    exact fun ha => he (by simpa [ha] using hx)
  have hdiff : g + a ≠ g := by simpa using hn
  let s := signedSums ({0} : Finset G) (a :: l)
  have hg' : g ∉ s := fun hmem => hg (hsub g hmem)
  have hga' : g + a ∉ s := fun hmem => hout (hsub _ hmem)
  have hm := card_le_card (subset_univ (insert (g + a) (insert g s)))
  rw [card_insert_of_notMem (by simpa [hdiff] using hga'), card_insert_of_notMem hg', card_univ] at hm
  have hlow := card_signedSums_of_nonperiods ({0} : Finset G) (a :: l) h
  change ({0} : Finset G).card + 2 * (a :: l).length ≤ s.card at hlow
  simp only [card_singleton, List.length_cons] at hlow
  omega

#print axioms signed_length_bound
#print axioms pair_card_le_five_at_maximum
#print axioms all_same_direction_at_maximum
#print axioms generates_at_maximum

end ErdosStraus.BinaryExceptionExtremal
