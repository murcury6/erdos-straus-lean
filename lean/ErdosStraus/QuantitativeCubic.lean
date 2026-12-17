import ErdosStraus.CubicShiftFamily
import ErdosStraus.CubicShiftWeights
import ErdosStraus.CubicDiscriminantClasses

namespace ErdosStraus.BinomialShift

open Finset Filter

/-- Every positive-leading integer cubic admits arbitrarily strong
logarithmic exceptional-set bounds on each fixed arithmetic progression. -/
theorem cubic_polynomial_logRatioRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hd : P.natDegree=3) (hl : 0<P.leadingCoeff)
    (H : ℝ) (hH : 0<H) :
    LogRatioRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  classical
  have hlead : 0<P.coeff 3 := by simpa [Polynomial.leadingCoeff,hd] using hl
  obtain ⟨D,hD⟩ := eventually_negative_shifted_disc P hlead.ne'
  apply logRatioRich_of_residue_classes k hk
  intro i
  let U := A+M*i.val
  let V := M*k
  have heq (j : ℕ) : A+M*(i.val+k*j)=U+V*j := by dsimp [U,V]; ring
  simp only [heq]
  apply cubic_logRatioRich_of_shift_classes P k U V H hd hl hk (Nat.mul_pos hM hk) (dvd_mul_left ..) hH
  intro B
  obtain ⟨I,hI,hW⟩ := unbounded_cubic_shift_weights k (P.eval (U:ℤ)) (max B D) (2*(H+1)) hk
  let disc (s : ℕ) := (shiftedCubic P s).disc
  let L (s : ℕ) := s*(4*(disc s).natAbs)
  have hneg (s : ℕ) (hs : s∈I) : disc s<0 := hD s ((le_max_right ..).trans_lt (hI s hs).1)
  have hpos (s : ℕ) (hs : s∈I) : 0<s := (Nat.zero_le _).trans_lt (hI s hs).1
  have hex (s : ℕ) (hs : s∈I) := negative_discriminant_classes (disc s) s (hneg s hs) (hpos s hs)
  choose! C hcard hred hclasses using hex
  have hL (s : ℕ) (hs : s∈I) : 0<L s := by
    dsimp [L]
    have := Int.natAbs_pos.mpr (hneg s hs).ne
    have := hpos s hs
    positivity
  refine ⟨I,L,C,fun s hs => ⟨(le_max_left ..).trans_lt (hI s hs).1,(hI s hs).2⟩,
    fun s hs => ⟨hL s hs,hred s hs⟩,hclasses,hW.trans_le (Finset.sum_le_sum ?_)⟩
  intro s hs
  have hc : (L s).totient ≤ 2*(C s).card*s :=
    (hcard s hs).trans (Nat.mul_le_mul_left _ (Nat.totient_le s))
  have hp := Nat.totient_pos.mpr (hL s hs)
  have hspos := hpos s hs
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  norm_cast
  calc
    _ ≤ 64*(2*(C s).card*s) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem cubic_polynomial_logRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hd : P.natDegree=3) (hl : 0<P.leadingCoeff)
    (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H :=
  (cubic_polynomial_logRatioRich P k A M hk hM hd hl H hH).strict

#print axioms cubic_polynomial_logRich
#print axioms cubic_polynomial_logRatioRich

end ErdosStraus.BinomialShift
