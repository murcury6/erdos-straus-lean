import ErdosStraus.PolynomialPermutationSubstitution
import ErdosStraus.EvenQuarticShifts
import ErdosStraus.QuarticPrimeClasses
import ErdosStraus.QuarticLocalRoot

namespace ErdosStraus.BinomialShift

open Polynomial Finset

/-- The quadratic aY²+bY+e with the substitution Y=Xʳ. -/
noncomputable def quadraticPowerPoly (a : ℕ) (b e : ℤ) (r : ℕ) : Polynomial ℤ :=
  (Polynomial.C (a:ℤ)*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C e).comp
    (Polynomial.X^r)

@[simp] theorem quadraticPowerPoly_eval (a r : ℕ) (b e x : ℤ) :
    (quadraticPowerPoly a b e r).eval x = (a:ℤ)*(x^r)^2+b*x^r+e := by
  simp [quadraticPowerPoly]

private theorem quadraticPowerPoly_data (a r : ℕ) (b e : ℤ) (ha : 0<a) (hr : 0<r) :
    0<(quadraticPowerPoly a b e r).natDegree ∧ 0<(quadraticPowerPoly a b e r).leadingCoeff := by
  let Q : Polynomial ℤ := Polynomial.C (a:ℤ)*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C e
  have hdeg : Q.natDegree=2 := by dsimp [Q]; compute_degree!; positivity
  have hlead : Q.leadingCoeff=(a:ℤ) := by
    exact Polynomial.leadingCoeff_quadratic (by exact_mod_cast ha.ne')
  change 0<(Q.comp (Polynomial.X^r)).natDegree ∧ 0<(Q.comp (Polynomial.X^r)).leadingCoeff
  rw [Polynomial.natDegree_comp,Polynomial.leadingCoeff_comp (by simpa using hr.ne')]
  simp [hdeg,hlead,hr,ha]

/-- An independent quadratic character in each of two auxiliary prime
directions gives root supply for every power substitution. -/
theorem quadratic_power_has_root_supply (a r : ℕ) (b e : ℤ)
    (ha : 0<a) (hr : 0<r) (hb : b≠0) (he : e≠0) (hdisc : b^2-4*(a:ℤ)*e≠0) :
    HasPolynomialRootSupply (quadraticPowerPoly a b e r) := by
  classical
  intro k d z W hk hd
  let m := r*d
  have hm : 0<m := Nat.mul_pos hr hd
  obtain ⟨p,l,hp,hl,hp4,hl4,hpl,I,hI,hW⟩ := unbounded_even_quartic_shifts
    a k m b e z ha hk hm hb he hdisc (W*(2*m))
  let D (s : ℕ) := b^2-4*(a:ℤ)*(e+s)
  let T (s : ℕ) := (a:ℤ)*(e+s)
  have hex (s : ℕ) (hs : s∈I) := by
    have hv := (hI s hs).2.2
    have hD : D s≠0 := fun h => hv.disc_once (show (p:ℤ)^2∣D s by rw [h]; exact dvd_zero _)
    have hT : T s≠0 := fun h => hv.product_once (show (l:ℤ)^2∣T s by rw [h]; exact dvd_zero _)
    exact quartic_prime_classes (D s) (T s) (m*s) p l (Nat.mul_pos hm (hI s hs).1)
      hp hl hp4 hl4 hpl hD hT hv.disc hv.disc_once hv.product hv.product_once
      hv.first_modulus hv.second_modulus hv.first_other hv.second_other
  choose! L C hL hcard hred hclasses using hex
  let S : PolynomialRootClasses (quadraticPowerPoly a b e r) k d z := {
    shifts := I
    modulus := L
    classes := C
    cutoff := max a 2
    admissible := fun s hs => ⟨(hI s hs).1,(hI s hs).2.1⟩
    reduced := fun s hs => ⟨hL s hs,hred s hs⟩
    roots := by
      intro s hs q hq hlarge hc
      letI : Fact q.Prime := ⟨hq⟩
      letI : NeZero (2:ZMod q) := ⟨by
        change ((2:ℕ):ZMod q)≠0
        intro h
        exact (not_le_of_gt ((le_max_right ..).trans_lt hlarge))
          (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff ..).mp h))⟩
      have hn : (a:ZMod q)≠0 := fun hh => (not_le_of_gt ((le_max_left ..).trans_lt hlarge))
        (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff ..).mp hh))
      obtain ⟨hdiv,hD,hT⟩ := hclasses s hs q hq hc
      have hrq : r∣q+1 := ((dvd_mul_right r d).trans (dvd_mul_right m s)).trans hdiv
      obtain ⟨x,hx⟩ := quadratic_power_root (a:ZMod q) (b:ZMod q) ((e:ZMod q)+s) hn
        (by simpa [D] using hD) (by simpa [T] using hT) hrq
      refine ⟨?_,x,?_⟩
      · dsimp [m] at hdiv; rw [mul_assoc] at hdiv; exact (dvd_mul_left ..).trans hdiv
      · simpa [quadraticPowerPoly,Polynomial.map_comp,Polynomial.eval_comp,add_assoc] using hx
  }
  refine ⟨S,((lt_div_iff₀ (by positivity : 0<(2*(m:ℝ)))).mpr hW).trans_le ?_⟩
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro s hs
  have hc : (L s).totient ≤ 4*(C s).card*(m*s) :=
    (hcard s hs).trans (Nat.mul_le_mul_left _ (Nat.totient_le _))
  have hφ := Nat.totient_pos.mpr (hL s hs)
  have hspos := (hI s hs).1
  change 1/(128*(s:ℝ))/(2*m) ≤ ((C s).card:ℝ)/(64*(L s).totient)
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  norm_cast
  calc
    _ ≤ 64*(4*(C s).card*(m*s)) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

/-- Nonzero constant, linear coefficient and discriminant give many
distinct squarefree ratio completions of a common first denominator. -/
theorem quadratic_power_logRatioRich (a r k A M : ℕ) (b e : ℤ) (H : ℝ)
    (ha : 0<a) (hr : 0<r) (hk : 0<k) (hM : 0<M) (hH : 0<H)
    (hb : b≠0) (he : e≠0) (hdisc : b^2-4*(a:ℤ)*e≠0) :
    LogRatioRich k (fun j => (let x : ℤ := (A+M*j:ℕ); (a:ℤ)*(x^r)^2+b*x^r+e).toNat) H := by
  obtain ⟨hdeg,hl⟩ := quadraticPowerPoly_data a r b e ha hr
  simpa using logRatioRich_of_polynomial_root_supply _ k A M H hdeg hl hk hM hH
    (quadratic_power_has_root_supply a r b e ha hr hb he hdisc)

/-- Every positive-leading integer quadratic evaluated on any fixed
positive power has all logarithmic savings, including the singular cases. -/
theorem quadratic_on_all_powers_logRich (a r k A M : ℕ) (b e : ℤ) (H : ℝ)
    (ha : 0<a) (hr : 0<r) (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRich k (fun j => (let x : ℤ := (A+M*j:ℕ); (a:ℤ)*(x^r)^2+b*x^r+e).toNat) H := by
  by_cases hb : b=0
  · simpa [hb,pow_mul] using all_signed_binomial_logRich k a (r*2) A M e hk ha
      (by positivity) hM H hH
  let x (j : ℕ) : ℤ := (A+M*j:ℕ)
  let n (j : ℕ) := (a:ℤ)*(x j^r)^2+b*x j^r+e
  change LogRich k (fun j => (n j).toNat) H
  have eventually_pos_bin (c : ℕ) (hc : 0<c) : ∀ᶠ j : ℕ in Filter.atTop, 0<(c:ℤ)*x j^r+b := by
    filter_upwards [Filter.eventually_gt_atTop b.natAbs] with j hj
    have hxj : j ≤ c*(A+M*j)^r := (Nat.le_mul_of_pos_left j hM).trans
      ((Nat.le_add_left ..).trans ((Nat.le_self_pow hr.ne' _).trans (Nat.le_mul_of_pos_left _ hc)))
    have h := hj.trans_le hxj
    have hbabs := Int.natAbs_eq b
    dsimp [x]; exact_mod_cast (show 0 < ((c*(A+M*j)^r:ℕ):ℤ)+b by omega)
  by_cases he : e=0
  · apply logRich_of_eventual_multiples (f:=fun j => (A+M*j)^r)
    · simpa only [one_mul,add_zero,Int.toNat_natCast] using
        all_signed_binomial_logRich k 1 r A M 0 hk (by decide) hr hM H hH
    filter_upwards [eventually_pos_bin a ha,Filter.eventually_gt_atTop (0:ℕ)] with j hpos hj
    have hy : 0<(A+M*j)^r := pow_pos (by have := Nat.mul_pos hM hj; omega) _
    have hfac : n j = ((A+M*j)^r:ℕ)*((a:ℤ)*x j^r+b) := by dsimp [n,x]; rw [he]; push_cast; ring
    rw [hfac,scale_toNat]
    exact ⟨Nat.mul_pos hy (Int.pos_iff_toNat_pos.mp hpos),dvd_mul_right ..⟩
  by_cases hd : b^2-4*(a:ℤ)*e=0
  · let u (j : ℕ) := (2*a:ℕ)*(x j)^r+b
    have hbase : LogRich (4*a*k) (fun j => (u j).toNat) H := by
      simpa [u,x] using all_signed_binomial_logRich (4*a*k) (2*a) r A M b
        (by positivity) (by positivity) hr hM H hH
    have hsquare : LogRich (4*a*k) (fun j => ((u j)^2).toNat) H := by
      apply logRich_of_eventual_multiples hbase
      filter_upwards [eventually_pos_bin (2*a) (by positivity)] with j hj
      change 0<u j at hj
      have hu : ((u j)^2).toNat = (u j).toNat^2 := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg (sq_nonneg _),Nat.cast_pow,Int.toNat_of_nonneg hj.le]
      rw [hu]; exact ⟨pow_pos (Int.pos_iff_toNat_pos.mp hj) _,dvd_pow_self _ (by decide)⟩
    apply logRich_of_triple_transfer hsquare
    intro j t hw
    have heq : (u j)^2=((4*a:ℕ):ℤ)*n j := by dsimp [u,n]; linear_combination hd
    rw [heq,scale_toNat] at hw
    exact (manyStrict_cancel (4*a) k _ _ (by positivity)).mp hw
  exact (quadratic_power_logRatioRich a r k A M b e H ha hr hk hM hH hb he hd).strict

/-- Explicit quartic form used by translation and scaling. -/
theorem even_quartic_logRich (a : ℕ) (b e : ℤ) (k A M : ℕ) (H : ℝ)
    (ha : 0<a) (hk : 0<k) (hM : 0<M) (hH : 0<H) :
    LogRich k (fun j => let x : ℤ := (A+M*j:ℕ); ((a:ℤ)*x^4+b*x^2+e).toNat) H := by
  simpa only [← pow_mul] using quadratic_on_all_powers_logRich a 2 k A M b e H ha (by decide) hk hM hH

#print axioms quadratic_power_has_root_supply
#print axioms quadratic_power_logRatioRich
#print axioms quadratic_on_all_powers_logRich
#print axioms even_quartic_logRich

end ErdosStraus.BinomialShift
