import ErdosStraus.QuantitativeOddPowers
import ErdosStraus.CubicLocalRoot

namespace ErdosStraus.BinomialShift

open Finset Filter Polynomial
open ErdosStraus.SieveCutoff

/-- Add a constant to an integer cubic. -/
def shiftedCubic (P : Polynomial ℤ) (s : ℕ) : Cubic ℤ :=
  ⟨P.coeff 3,P.coeff 2,P.coeff 1,P.coeff 0+s⟩

theorem shiftedCubic_eval (P : Polynomial ℤ) (hd : P.natDegree=3) (s : ℕ) (x : ℤ) :
    (shiftedCubic P s).toPoly.eval x = P.eval x+s := by
  rw [Polynomial.eval_eq_sum_range' (p:=P) (n:=4) (by omega)]
  simp [shiftedCubic,Cubic.toPoly,Finset.sum_range_succ]
  ring

/-- As a function of the shift, the discriminant has leading term
minus 27 times the square of the cubic's leading coefficient. -/
theorem eventually_negative_shifted_disc (P : Polynomial ℤ) (ha : P.coeff 3 ≠ 0) :
    ∃ B : ℕ, ∀ s : ℕ, B<s → (shiftedCubic P s).disc < 0 := by
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let d := P.coeff 0
  let v := -4*b^3 - 54*a^2*d + 18*a*b*c
  let w := (shiftedCubic P 0).disc
  refine ⟨v.natAbs+w.natAbs+1,?_⟩
  intro s hs
  have hspos : (0:ℤ)<s := by omega
  have he : (shiftedCubic P s).disc = w+v*s-27*a^2*(s:ℤ)^2 := by
    dsimp [shiftedCubic,Cubic.disc,w,v,a,b,c,d]; ring
  have hcoef : (1:ℤ) ≤ 27*a^2 := by have := sq_pos_of_ne_zero (show a≠0 from ha); omega
  have hw : w ≤ (w.natAbs:ℤ)*s := by
    apply le_trans Int.le_natAbs
    exact le_mul_of_one_le_right (Int.natCast_nonneg w.natAbs) (by omega)
  have hv : v≤(v.natAbs:ℤ) := Int.le_natAbs
  have hsum := add_le_add hw (mul_le_mul_of_nonneg_right hv hspos.le)
  rw [← add_mul] at hsum
  have hlt := mul_lt_mul_of_pos_right (show (w.natAbs:ℤ)+(v.natAbs:ℤ)<s by omega) hspos
  have hsq := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (s:ℤ))
  rw [he]; nlinarith only [hsum,hlt,hsq]

/-- A finite supply of eligible prime progressions for cubic shifts
is enough for the parameter-count bound on a fixed class modulo k. -/
theorem cubic_logRatioRich_of_shift_classes (P : Polynomial ℤ) (k U V : ℕ) (H : ℝ)
    (hd : P.natDegree=3) (hl : 0<P.leadingCoeff) (hk : 0<k) (hV : 0<V)
    (hkV : k∣V) (hH : 0<H)
    (supply : ∀ B : ℕ, ∃ I : Finset ℕ, ∃ L : ℕ → ℕ, ∃ C : ℕ → Finset ℕ,
      (∀ s ∈ I, B<s ∧ (k:ℤ) ∣ (s:ℤ)+P.eval (U:ℤ)) ∧
      (∀ s ∈ I, 0<L s ∧ ∀ u∈C s, u<L s ∧ u.Coprime (L s)) ∧
      (∀ s ∈ I, ∀ q : ℕ, q.Prime → q%L s ∈ C s →
        s ∣ q+1 ∧ ¬IsSquare ((shiftedCubic P s).disc : ZMod q)) ∧
      2*(H+1) < ∑ s∈I, ((C s).card:ℝ)/(64*(L s).totient)) :
    LogRatioRich k (fun j => (P.eval ((U+V*j:ℕ):ℤ)).toNat) H := by
  classical
  have hlead : 0<P.coeff 3 := by simpa [Polynomial.leadingCoeff,hd] using hl
  obtain ⟨I,L,C,hI,hred,hclasses,hweight⟩ := supply 0
  let B := max (max k V) (max (P.coeff 3).natAbs (I.sup id))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (large_odd_polynomial P B (by rw [hd]; decide) hl)
  let x (j : ℕ) := U+V*(J+j)
  let f (j : ℕ) := (P.eval (x j:ℤ)).toNat
  have hbig (j : ℕ) : (B:ℤ) < P.eval (x j:ℤ) :=
    hJ (x j) ((Nat.le_add_right J j).trans ((Nat.le_mul_of_pos_left _ hV).trans (Nat.le_add_left ..)))
  have hcast (j : ℕ) : (f j:ℤ)=P.eval (x j:ℤ) := Int.toNat_of_nonneg
    ((Int.natCast_nonneg B).trans (hbig j).le)
  have hf (j : ℕ) : B<f j := by have := hcast j; have := hbig j; omega
  have hbnd (s : ℕ) (hs : s∈I) : s≤B := (Finset.le_sup (f:=id) hs).trans
    ((le_max_right ..).trans (le_max_right ..))
  let marks : ProgressionMarks k f := {
    indices := I
    shift := id
    inj := fun _ _ _ _ h => h
    modulus := L
    classes := C
    cutoff := B
    large := (le_max_left ..).trans (le_max_left ..)
    bounded := hbnd
    normalized := by
      intro j s hs
      refine ⟨(hbnd s hs).trans_lt (hf j),?_⟩
      change k ∣ f j+s
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_add,hcast]
      have hx : (k:ℤ)∣(x j:ℤ)-(U:ℤ) := by
        dsimp [x]; rw [add_sub_cancel_left]
        exact_mod_cast (dvd_mul_of_dvd_left hkV (J+j))
      have he := hx.trans (Polynomial.sub_dvd_eval_sub (x j:ℤ) (U:ℤ) P)
      convert dvd_add he (hI s hs).2 using 1
      ring
    reduced := hred
    roots := by
      intro s hs q hp hq hmem
      letI : Fact q.Prime := ⟨hp⟩
      obtain ⟨hdiv,hnonsq⟩ := hclasses s hs q hp hmem
      have ha : ((shiftedCubic P s).a:ZMod q) ≠ 0 := by
        change ((P.coeff 3:ℤ):ZMod q)≠0
        intro hh
        have hh' := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hh
        have hnat : q ∣ (P.coeff 3).natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh')
        have hpos : 0<(P.coeff 3).natAbs := Int.natAbs_pos.mpr hlead.ne'
        exact (not_le_of_gt (((le_max_left ..).trans (le_max_right ..)).trans_lt hq)) (Nat.le_of_dvd hpos hnat)
      obtain ⟨z,hz⟩ := cubic_int_root_mod_prime (shiftedCubic P s) ha hnonsq
      obtain ⟨u,hu⟩ := QuadraticDensity.index_attains hp (U+V*J) V hV
        (((le_max_right ..).trans (le_max_left ..)).trans_lt hq) z
      refine ⟨u%q,Nat.mod_lt _ hp.pos,hdiv,?_⟩
      intro j hj
      have hx : ((x j:ℕ):ZMod q)=z := by
        rw [show x j=(U+V*J)+V*j by dsimp [x]; ring]; exact hu j hj
      change q ∣ f j+s
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_add,hcast,← shiftedCubic_eval P hd s]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      change (Int.castRingHom (ZMod q)) (_root_.Polynomial.eval _ _) = 0
      rw [← Polynomial.eval₂_at_apply,← Polynomial.eval_map]
      have he : Int.castRingHom (ZMod q) ((x j:ℕ):ℤ)=z := by simpa using hx
      rw [he]; exact hz
  }
  apply logRatioRich_of_tail (J:=J)
  have hm : ∀ᶠ Z : ℕ in atTop, 2*(H+1)*logLog Z ≤ marks.system.mass Z := by
    filter_upwards [marks.eventually_mass_lower_totient,logLog_tendsto.eventually_ge_atTop 0] with Z hz hZ
    exact (mul_le_mul_of_nonneg_right hweight.le hZ).trans hz
  exact logRatioRich_of_lower_mass hk (fun j => (Nat.zero_le B).trans_lt (hf j)) marks.system hH zero_lt_one hm

theorem cubic_logRich_of_shift_classes (P : Polynomial ℤ) (k U V : ℕ) (H : ℝ)
    (hd : P.natDegree=3) (hl : 0<P.leadingCoeff) (hk : 0<k) (hV : 0<V)
    (hkV : k∣V) (hH : 0<H)
    (supply : ∀ B : ℕ, ∃ I : Finset ℕ, ∃ L : ℕ → ℕ, ∃ C : ℕ → Finset ℕ,
      (∀ s ∈ I, B<s ∧ (k:ℤ) ∣ (s:ℤ)+P.eval (U:ℤ)) ∧
      (∀ s ∈ I, 0<L s ∧ ∀ u∈C s, u<L s ∧ u.Coprime (L s)) ∧
      (∀ s ∈ I, ∀ q : ℕ, q.Prime → q%L s ∈ C s →
        s ∣ q+1 ∧ ¬IsSquare ((shiftedCubic P s).disc : ZMod q)) ∧
      2*(H+1) < ∑ s∈I, ((C s).card:ℝ)/(64*(L s).totient)) :
    LogRich k (fun j => (P.eval ((U+V*j:ℕ):ℤ)).toNat) H :=
  (cubic_logRatioRich_of_shift_classes P k U V H hd hl hk hV hkV hH supply).strict

end ErdosStraus.BinomialShift
