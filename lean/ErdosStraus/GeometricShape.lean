import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt

namespace ErdosStraus
namespace Geometric

/-- A block at one exponent. The two counts distinguish denominators that
    acquire a factor of the target prime and those that do not. -/
structure Block where
  free : ℕ
  marked : ℕ
  deriving DecidableEq, Repr

def Block.size (u : Block) := u.free + u.marked
def Block.weight (p : ℕ) (u : Block) := p * u.free + u.marked

abbrev Steps := List (ℕ × Block)

def span : Steps → ℕ
  | [] => 0
  | (g, _) :: s => g + span s

def count : Steps → ℕ
  | [] => 0
  | (_, u) :: s => u.size + count s

def valid : Steps → Prop
  | [] => True
  | (g, u) :: s => 0 < g ∧ 0 < u.size ∧ valid s

/-- Clear the common denominator (ab)^span in the weighted geometric sum. -/
def polynomial (p a b : ℕ) (c : ℕ) : Steps → ℕ
  | [] => c
  | (g,u) :: s => c * b^(g + span s) + a^g * polynomial p a b (u.weight p) s

/-- A weighted geometric shape after clearing all denominators. -/
def Shape (k p t : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ first : Block, ∃ s : Steps,
    0 < b ∧ b < a ∧ a.Coprime b ∧ 0 < first.size ∧ valid s ∧
    first.size + count s = t ∧ k * (a*b)^(span s) ∣ polynomial p a b (first.weight p) s

/-- Fix the orientation of the reduced rational base and record its span. -/
def ShapeAt (k p t a b e : ℕ) : Prop :=
  ∃ u : Block, ∃ s : Steps, 0 < u.size ∧ valid s ∧ u.size+count s=t ∧
    span s=e ∧ k*(a*b)^e ∣ polynomial p a b (u.weight p) s

theorem ShapeAt.toShape {k p t a b e : ℕ} (h : ShapeAt k p t a b e)
    (hb : 0<b) (hba : b<a) (hab : a.Coprime b) : Shape k p t := by
  obtain ⟨u,s,hu,hs,ht,rfl,hd⟩ := h
  exact ⟨a,b,u,s,hb,hba,hab,hu,hs,ht,hd⟩

end Geometric
end ErdosStraus

