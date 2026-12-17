import ErdosStraus.PrimePositionRatioHistogram

namespace ErdosStraus.PrimePositionGapPatterns

open Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasTransfer
open PrimePositionRatioLaw PrimePositionRatioBase PrimePositionRatioHistogram
open PrimePositionSevenGapOrbit
open scoped Topology

/-- A complete pattern of observed ratios. The distinguished position z has
index m+b. At every position all lower-index ratios are specified by the
residue of its distance from z. -/
def Pattern (m start : ℕ) (z : Fin (7^m)) (b p : ℕ) : Prop :=
  RatioAt (6*(start+z)) 7 (m+b) p ∧
  ∀ i : Fin (7^m), ∀ e<m, RatioAt (6*(start+i)) 7 e p ↔
    (i:ℕ) ≡ z [MOD 7^e] ∧ ¬(i:ℕ) ≡ z [MOD 7^(e+1)]

theorem pinned {m start b p : ℕ} (z : Fin (7^m))
    (all : ∀ i : Fin (7^m), splitLaw (6*(start+i)) 4 7 p)
    (anchor : RatioAt (6*(start+z)) 7 (m+b) p) : Pattern m start z b p := by
  have cl := anchor.1
  have d := anchor.2.1
  rw [gap_eq] at d
  have dvd : 28∣p+3 := by omega
  let X (i : Fin (7^m)) := (p+3)/28+offset (start+i)
  have pos (i : Fin (7^m)) : X i≠0 := by
    have h := Nat.div_pos (Nat.le_of_dvd (by omega : 0<p+3) dvd) (by decide : 0<28)
    dsimp [X]
    omega
  have seven : Nat.Prime 7 := by decide
  have val (i : Fin (7^m)) (e : ℕ) : RatioAt (6*(start+i)) 7 e p ↔ (X i).factorization 7=e :=
    ratio_index cl dvd i (all i) e
  have high := (val z _).mp anchor
  have read (i : Fin (7^m)) (e : ℕ) (le : e≤m) :
      e≤(X i).factorization 7 ↔ (i:ℕ) ≡ z [MOD 7^e] := by
    have zero : X z ≡ 0 [MOD 7^e] := Nat.modEq_zero_iff_dvd.mpr
      ((seven.pow_dvd_iff_le_factorization (pos z)).mpr (by omega))
    rw [←seven.pow_dvd_iff_le_factorization (pos i),←Nat.modEq_zero_iff_dvd]
    constructor
    · intro h
      have a : offset (start+i) ≡ offset (start+z) [MOD 7^e] :=
        Nat.ModEq.add_left_cancel' ((p+3)/28) (h.trans zero.symm)
      exact Nat.ModEq.add_left_cancel' start ((offset_isometry e _ _).mp a)
    · intro h
      have a := (offset_isometry e _ _).mpr (h.add_left start)
      exact (a.add_left ((p+3)/28)).trans zero
  refine ⟨anchor,?_⟩
  intro i e he
  rw [val,←read i e he.le,←read i (e+1) he]
  omega

/-- The complete ordered pattern has the probability of its distinguished
ratio alone. In particular the exceptional position is uniform and its
excess index b has an independent geometric distribution. -/
theorem pattern_density (m start : ℕ) (z : Fin (7^m)) (b : ℕ) :
    Tendsto (primeShare (Pattern m start z b)) atTop (𝓝 (1/4/(7:ℝ)^(m+b+1))) := by
  apply transfer (ratio_atom (6*(start+z)) (m+b) (by decide : Nat.Prime 7) (by decide))
    (bad_window start (7^m))
  intro p hp good
  exact ⟨And.left,pinned z (fun i => by by_contra bad; exact good ⟨i,i.isLt,hp,bad⟩)⟩

#print axioms pinned
#print axioms pattern_density

end ErdosStraus.PrimePositionGapPatterns
