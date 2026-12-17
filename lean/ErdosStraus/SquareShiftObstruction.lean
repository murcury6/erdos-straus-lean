import ErdosStraus.CubicDiscriminantClasses
import ErdosStraus.PolynomialShiftSieve

namespace ErdosStraus.BinomialShift

/-- No positive integer equal to minus one modulo 4m can divide x²+m.
The Jacobi obstruction applies to composite candidate divisors as well. -/
theorem square_shift_no_divisor {x m d : ℕ} (hm : 0<m) (hminus : 4*m∣d+1) :
    ¬ d∣x^2+m := by
  have hcon : d ≡ 4*m-1 [MOD 4*m] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega)]
    exact (Nat.modEq_zero_iff_dvd.mpr hminus).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have hpar := hcon.of_dvd (show 2∣4*m from dvd_mul_of_dvd_left (by decide) m)
  have hodd : Odd d := Nat.odd_iff.mpr (by change d%2=(4*m-1)%2 at hpar; omega)
  have hodd' : Odd (4*m-1) := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-(m:ℤ)) d = -1 := (jacobi_congr hodd hodd'
    (by simpa using hcon)).trans (jacobi_last m hm)
  intro hd
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(x:ZMod d),?_⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz ⊢
  linear_combination -hz

/-- If both the numerator and denominator carry the factor four and the
denominator after dividing by four is a square, every integral shift has
an empty hit set, for every prime-search cutoff. -/
theorem square_scaled_shift_hits_empty {k x h Z : ℕ} (hk : 4∣k)
    (hint : k∣4*x^2+h) : shiftPrimeHits k (4*x^2) h Z = ∅ := by
  have hh : 4∣h := (Nat.dvd_add_right (dvd_mul_right 4 (x^2))).mp (hk.trans hint)
  obtain ⟨m,rfl⟩ := hh
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hp,hqk,hm,hd⟩ := (Finset.mem_filter.mp hq).2
  have hmp : 0<m := by
    by_contra! h
    rw [show m=0 by omega] at hm
    simp at hm
  have h4 : ¬q∣4 := fun h => hqk (h.trans hk)
  rw [← Nat.mul_add] at hd
  exact square_shift_no_divisor hmp hm ((hp.dvd_mul.mp hd).resolve_left h4)

/-- For h equal to three modulo four, reciprocity gives the same
obstruction for every odd divisor equal to minus one modulo h. -/
theorem square_odd_shift_no_divisor {x h d : ℕ} (hh : h%4=3)
    (hod : Odd d) (hminus : h∣d+1) : ¬d∣x^2+h := by
  have hoh : Odd h := Nat.odd_iff.mpr (by omega)
  have hcon : (d:ℤ) ≡ -1 [ZMOD (h:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hi : (h:ℤ)∣((d+1:ℕ):ℤ) := by exact_mod_cast hminus
    convert dvd_neg.mpr hi using 1
    push_cast
    ring
  have hswap : jacobiSym (d:ℤ) h = -1 := by
    rw [jacobiSym.mod_left' hcon, jacobiSym.at_neg_one hoh,ZMod.χ₄_nat_three_mod_four hh]
  have hj : jacobiSym (-(h:ℤ)) d = -1 := by
    rw [jacobiSym.neg _ hod]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hod) with hd | hd
    · rw [ZMod.χ₄_nat_one_mod_four hd,jacobiSym.quadratic_reciprocity_one_mod_four' hoh hd,hswap]
      decide
    · rw [ZMod.χ₄_nat_three_mod_four hd,jacobiSym.quadratic_reciprocity_three_mod_four hh hd,hswap]
      decide
  intro hd
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(x:ZMod d),?_⟩
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz ⊢
  linear_combination -hz

/-- No prime marks exist at any square denominator for a numerator
divisible by four. In particular this holds for the reduced fractions
4/x² for every odd x as well as for even x. -/
theorem square_shift_hits_empty {k x h Z : ℕ} (hk : 4∣k)
    (hint : k∣x^2+h) : shiftPrimeHits k (x^2) h Z = ∅ := by
  rcases Nat.even_or_odd x with ⟨y,hy⟩ | hodd
  · have he : x^2=4*y^2 := by rw [hy]; ring
    rw [he] at hint ⊢
    exact square_scaled_shift_hits_empty hk hint
  have h4 : 4∣x^2+h := hk.trans hint
  obtain ⟨w,hw⟩ := hodd
  have hmod : h%4=3 := by
    have hx : x^2=4*(w*w+w)+1 := by rw [hw]; ring
    rw [hx] at h4
    omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hp,hqk,hm,hd⟩ := (Finset.mem_filter.mp hq).2
  have hqo : Odd q := hp.odd_of_ne_two (fun he => hqk (he ▸ (by decide : 2∣4).trans hk))
  exact square_odd_shift_no_divisor hmod hqo hm hd

#print axioms square_shift_no_divisor
#print axioms square_scaled_shift_hits_empty
#print axioms square_shift_hits_empty

end ErdosStraus.BinomialShift
