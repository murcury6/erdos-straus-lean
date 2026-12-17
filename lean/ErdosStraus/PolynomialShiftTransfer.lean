import ErdosStraus.ConstructionDistinct
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Perm.Basic

namespace ErdosStraus

/-- Scaling every denominator by the same positive integer preserves
distinctness up to permutation at any fixed length. -/
theorem distinct_expansions_scale {k n t L h : ℕ} (hh : 0 < h)
    (hw : HasDistinctExpansions k n t L) : HasDistinctExpansions k (h*n) t L := by
  obtain ⟨F,hF,hsep⟩ := hw
  refine ⟨fun i => (F i).map (h*·),?_,?_⟩
  · intro i
    obtain ⟨ht,hp,hs⟩ := hF i
    refine ⟨by simpa using ht,?_,?_⟩
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact Nat.mul_pos hh (hp _ hv)
    · rw [unitSum_scale,← hs,Nat.cast_mul]
      ring
  · intro i j heq
    exact hsep i j ((List.map_perm_map_iff (fun _ _ h => Nat.eq_of_mul_eq_mul_left hh h)).mp heq)

/-- Canceling a common positive factor in the input fraction preserves the
very same denominator lists and hence preserves their unordered count. -/
theorem distinct_expansions_cancel {g k n t L : ℕ} (hg : 0 < g) :
    HasDistinctExpansions (g*k) (g*n) t L ↔ HasDistinctExpansions k n t L := by
  have hr : ((g*k:ℕ):ℚ)/(g*n:ℕ) = (k:ℚ)/n := by
    push_cast
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hg.ne')
  simp only [HasDistinctExpansions,IsEgyptianList,hr]

/-- A positive polynomial cofactor transfers the same lower bound for
unordered expansions from Q(t) to P(t)=Q(t)R(t). -/
theorem polynomial_factor_distinct_expansions {P Q R : Polynomial ℤ} (hP : P=Q*R)
    (x : ℤ) (hQ : 0 < Q.eval x) (hR : 0 < R.eval x) {k t L : ℕ}
    (h : HasDistinctExpansions k (Q.eval x).toNat t L) :
    HasDistinctExpansions k (P.eval x).toNat t L := by
  have hp : (P.eval x).toNat = (R.eval x).toNat * (Q.eval x).toNat := by
    rw [hP,Polynomial.eval_mul]
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg (mul_nonneg hQ.le hR.le),Int.toNat_of_nonneg hQ.le,
      Int.toNat_of_nonneg hR.le,mul_comm]
  rw [hp]
  exact distinct_expansions_scale (by omega) h

/-- On x = u+kX the denominator has a fixed residue after canceling
gcd(k,P(u)). The displayed normalized polynomial has constant coefficient
a coprime to the normalized numerator b, including when P(u) is negative. -/
theorem affine_polynomial_reduction (P : Polynomial ℤ) (k : ℕ) (hk : 0 < k) (u : ℤ) :
    let g := Int.gcd (k:ℤ) (P.eval u)
    ∃ b a : ℤ, ∃ H : Polynomial ℤ, 0 < g ∧ 0 < b ∧
      (k:ℤ) = b*g ∧ P.eval u = a*g ∧ Int.gcd b a=1 ∧
      P.comp (Polynomial.C u + Polynomial.C (k:ℤ)*Polynomial.X) =
        Polynomial.C (g:ℤ) *
          (Polynomial.C a + Polynomial.C b*Polynomial.X*H) := by
  intro g
  have hg : 0 < g := by
    change 0 < Nat.gcd (k:ℤ).natAbs (P.eval u).natAbs
    exact Nat.gcd_pos_of_pos_left _ hk
  obtain ⟨b,a,hco,hk',ha⟩ := Int.exists_gcd_one hg
  have hk'' : 0 < (k:ℤ) := by exact_mod_cast hk
  have hg' : 0 < (g:ℤ) := by exact_mod_cast hg
  have hb : 0 < b := pos_of_mul_pos_left (hk' ▸ hk'') hg'.le
  let Y : Polynomial ℤ := Polynomial.C u + Polynomial.C (k:ℤ)*Polynomial.X
  have hfac : Polynomial.C (k:ℤ)*Polynomial.X ∣ P.comp Y - Polynomial.C (P.eval u) := by
    have h := Polynomial.sub_dvd_eval_sub Y (Polynomial.C u) (P.map Polynomial.C)
    simp only [Polynomial.eval_map] at h
    change Y-Polynomial.C u ∣ P.comp Y - P.comp (Polynomial.C u) at h
    simpa only [Y,add_sub_cancel_left,Polynomial.comp_C] using h
  obtain ⟨H,hH⟩ := hfac
  refine ⟨b,a,H,hg,hb,hk',ha,hco,?_⟩
  have hp := eq_add_of_sub_eq hH
  change P.comp Y = _
  calc
    _ = Polynomial.C (k:ℤ)*Polynomial.X*H + Polynomial.C (P.eval u) := hp
    _ = Polynomial.C (b*(g:ℤ))*Polynomial.X*H + Polynomial.C (a*(g:ℤ)) :=
      congrArg₂ (fun r v : ℤ => Polynomial.C r*Polynomial.X*H + Polynomial.C v) hk' ha
    _ = _ := by simp only [map_mul]; ring

#print axioms polynomial_factor_distinct_expansions
#print axioms affine_polynomial_reduction

end ErdosStraus
