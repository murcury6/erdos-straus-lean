import ErdosStraus.CubicShiftFamily
import ErdosStraus.CubicShiftWeights
import ErdosStraus.CubicDiscriminantClasses
import ErdosStraus.PolynomialPermutationSubstitution

namespace ErdosStraus.BinomialShift

open Polynomial Finset

/-- Cubic discriminants still give unbounded total weight when every
eligible prime must also be minus one modulo a prescribed integer. -/
theorem cubic_has_root_supply (P : Polynomial ℤ) (hd : P.natDegree=3) :
    HasPolynomialRootSupply P := by
  classical
  have hlead : P.coeff 3 ≠ 0 := by
    rw [← hd]; exact Polynomial.coeff_natDegree (p:=P) ▸ Polynomial.leadingCoeff_ne_zero.mpr
      (fun h => by simp [h] at hd)
  obtain ⟨D,hD⟩ := eventually_negative_shifted_disc P hlead
  intro k d z W hk hdpos
  obtain ⟨I,hI,hW⟩ := unbounded_cubic_shift_weights k z D (W*d) hk
  let disc (s : ℕ) := (shiftedCubic P s).disc
  let L (s : ℕ) := (d*s)*(4*(disc s).natAbs)
  have hneg (s : ℕ) (hs : s∈I) : disc s<0 := hD s (hI s hs).1
  have hpos (s : ℕ) (hs : s∈I) : 0<s := (Nat.zero_le _).trans_lt (hI s hs).1
  have hex (s : ℕ) (hs : s∈I) := negative_discriminant_classes (disc s) (d*s)
    (hneg s hs) (Nat.mul_pos hdpos (hpos s hs))
  choose! C hcard hred hclasses using hex
  have hL (s : ℕ) (hs : s∈I) : 0<L s := by
    dsimp [L]; have := Int.natAbs_pos.mpr (hneg s hs).ne; have := hpos s hs; positivity
  let S : PolynomialRootClasses P k d z := {
    shifts := I
    modulus := L
    classes := C
    cutoff := (P.coeff 3).natAbs
    admissible := fun s hs => ⟨hpos s hs,(hI s hs).2⟩
    reduced := fun s hs => ⟨hL s hs,hred s hs⟩
    roots := by
      intro s hs q hp hb hmem
      letI : Fact q.Prime := ⟨hp⟩
      obtain ⟨hdiv,hns⟩ := hclasses s hs q hp hmem
      have ha : ((shiftedCubic P s).a:ZMod q)≠0 := by
        intro hh
        have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh
        have hnat : q ∣ (P.coeff 3).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh')
        exact (not_le_of_gt hb) (Nat.le_of_dvd (Int.natAbs_pos.mpr hlead) hnat)
      obtain ⟨x,hx⟩ := cubic_int_root_mod_prime (shiftedCubic P s) ha hns
      have he : (shiftedCubic P s).toPoly = P+Polynomial.C (s:ℤ) := by
        apply Polynomial.funext
        intro b; simp [shiftedCubic_eval P hd]
      exact ⟨hdiv,x,by simpa [he] using hx⟩
  }
  refine ⟨S,(lt_div_iff₀ (by exact_mod_cast hdpos : (0:ℝ)<d)).mpr hW |>.trans_le ?_⟩
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro s hs
  have hc : (L s).totient ≤ 2*(C s).card*(d*s) :=
    (hcard s hs).trans (Nat.mul_le_mul_left _ (Nat.totient_le _))
  have hp := Nat.totient_pos.mpr (hL s hs)
  have hspos := hpos s hs
  change 1/(128*(s:ℝ))/d ≤ ((C s).card:ℝ)/(64*(L s).totient)
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  norm_cast
  calc
    _ ≤ 64*(2*(C s).card*(d*s)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- The arbitrary saving for a cubic holds after any positive-leading
nonconstant substitution surjective at the indicated primes. -/
theorem cubic_substitution_logRatioRich (P G : Polynomial ℤ) (d k A M : ℕ) (H : ℝ)
    (hp : P.natDegree=3) (hPl : 0<P.leadingCoeff) (hg : 0<G.natDegree)
    (hGl : 0<G.leadingCoeff) (hd : 0<d) (hsurj : SurjectiveOnPrimeClass G d)
    (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRatioRich k (fun j => (P.eval (G.eval ((A+M*j:ℕ):ℤ))).toNat) H := by
  have hdeg : 0<(P.comp G).natDegree := by rw [Polynomial.natDegree_comp,hp]; positivity
  have hl : 0<(P.comp G).leadingCoeff := by rw [Polynomial.leadingCoeff_comp hg.ne']; positivity
  simpa only [Polynomial.eval_comp] using logRatioRich_of_polynomial_root_supply (P.comp G) k A M H
    hdeg hl hk hM hH ((cubic_has_root_supply P hp).comp hd hsurj)

/-- Cubics on arbitrary odd powers have every prescribed logarithmic
exceptional-set saving, uniformly in the count of progression indices. -/
theorem cubic_on_odd_powers_logRich (P : Polynomial ℤ) (r k A M : ℕ) (H : ℝ)
    (hp : P.natDegree=3) (hl : 0<P.leadingCoeff) (hr : Odd r)
    (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRich k (fun j => (P.eval (((A+M*j:ℕ):ℤ)^r)).toNat) H := by
  simpa using (cubic_substitution_logRatioRich P (Polynomial.X^r) r k A M H hp hl
    (by simpa using hr.pos) (by simp) hr.pos (surjectiveOnPrimeClass_odd_power r hr) hk hM hH).strict

#print axioms cubic_has_root_supply
#print axioms cubic_substitution_logRatioRich
#print axioms cubic_on_odd_powers_logRich

end ErdosStraus.BinomialShift
