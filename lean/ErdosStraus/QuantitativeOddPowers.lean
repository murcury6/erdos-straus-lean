import ErdosStraus.QuantitativeQuadratic

namespace ErdosStraus.BinomialShift

open Filter Finset QuadraticDensity

/-- A positive logarithmic saving follows from a single shift with
positive prime-progression weight. -/
theorem logRich_of_single_power_shift {k r t ℓ c A M : ℕ} {f : ℕ → ℕ}
    (hk : 0<k) (hr : 0<r) (ht : 0<t) (hc : 0<c) (hM : 0<M)
    (hp : ℓ.Prime) (h4 : ℓ%4=1) (hcop : ℓ.Coprime (8*r*t*c))
    (hint : ∀ j, k ∣ (A+M*j)^r+t*ℓ)
    (hf : ∀ᶠ j : ℕ in atTop, c < f j ∧ (A+M*j)^r+t*ℓ ∣ f j+c) :
    ∃ H : ℝ, 0<H ∧ LogRich k f H := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hf
  obtain ⟨C,hcount,hred,hroot⟩ := power_prime_classes r t ℓ c hr ht hc hp h4 hcop
  let N := ℓ*(8*r*t*c)
  let L := max k (max c M)
  have hN : 0<N := by dsimp [N]; have := hp.pos; positivity
  have hv (j : ℕ) := hJ (J+j) (Nat.le_add_right ..)
  let S : ProgressionMarks k (fun j => f (J+j)) := {
    indices := {0}
    shift := fun _ => c
    inj := by simp
    modulus := fun _ => N
    classes := fun _ => C
    cutoff := L
    large := le_max_left ..
    bounded := fun _ _ => (le_max_left ..).trans (le_max_right ..)
    normalized := fun j _ _ => ⟨(hv j).1,(hint _).trans (hv j).2⟩
    reduced := fun _ _ => ⟨hN,hred⟩
    roots := by
      intro i hi q hq hlarge hx
      obtain ⟨hcd,z,hz⟩ := hroot q hq hx
      obtain ⟨v,hw⟩ := index_attains hq (A+M*J) M hM
        (((le_max_right c M).trans (le_max_right k _)).trans_lt hlarge) z
      refine ⟨v%q,Nat.mod_lt _ hq.pos,hcd,fun j hj => ?_⟩
      apply dvd_trans _ (hv j).2
      apply (ZMod.natCast_eq_zero_iff ..).mp
      rw [Nat.cast_add,Nat.cast_pow,show A+M*(J+j)=A+M*J+M*j by ring,hw j hj,hz]
      simp
  }
  let W : ℝ := C.card/(64*N)
  have hC : 0<C.card := by have := hp.two_le; omega
  have hW : 0<W := by dsimp [W]; positivity
  have hm := S.eventually_mass_lower
  have hmass : ∀ᶠ Z : ℕ in atTop, 2*(W/4+W/4)*SieveCutoff.logLog Z ≤ S.system.mass Z := by
    simpa only [S,Finset.sum_singleton,show 2*(W/4+W/4)=W by ring] using hm
  have hH : 0<W/4 := by positivity
  obtain ⟨ε,he,hb⟩ := logarithmic_exception_of_lower_mass hk (fun j => hc.trans (hv j).1) S.system hH hH hmass
  exact ⟨W/4,hH,logRich_of_tail (J:=J) ⟨ε,he,3,by norm_num,hb⟩⟩

private theorem logRich_mono_exponent {k : ℕ} {f : ℕ → ℕ} {H H' : ℝ}
    (h : LogRich k f H) (hh : H'≤H) : LogRich k f H' := by
  obtain ⟨ε,he,C,hC,hb⟩ := h
  refine ⟨ε,he,C,hC,?_⟩
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hb,ht.eventually_ge_atTop 1] with X hX hl
  exact hX.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hh)) (by positivity))

private theorem exists_logRich_of_classes {k : ℕ} {f : ℕ → ℕ} (m : ℕ) (hm : 0<m)
    (h : ∀ i : Fin m, ∃ H : ℝ, 0<H ∧ LogRich k (fun j => f (i.val+m*j)) H) :
    ∃ H : ℝ, 0<H ∧ LogRich k f H := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  choose H hpos hb using h
  obtain ⟨i,_,hi⟩ := univ.exists_min_image H univ_nonempty
  exact ⟨H i,hpos i,logRich_of_residue_classes m hm (fun a =>
    logRich_mono_exponent (hb a) (hi a (mem_univ a)))⟩

/-- A positive-leading odd-degree polynomial eventually exceeds any given
natural bound along the positive integers. -/
theorem large_odd_polynomial (P : Polynomial ℤ) (D : ℕ) (hodd : Odd P.natDegree)
    (hl : 0<P.leadingCoeff) : ∀ᶠ n : ℕ in atTop, (D:ℤ) < P.eval (n:ℤ) := by
  let R := P.map (Int.castRingHom ℝ)
  have hdeg : 0<R.natDegree := by
    dsimp [R]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    obtain ⟨b,h⟩ := hodd; omega
  have hlead : 0<R.leadingCoeff := by
    dsimp [R]; rw [Polynomial.leadingCoeff_map' Int.cast_injective]
    change (0:ℝ)<(P.leadingCoeff:ℝ)
    exact_mod_cast hl
  have ht := (R.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg) hlead.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (D:ℝ))] with n hn
  have he : R.eval (n:ℝ)=((P.eval (n:ℤ):ℤ):ℝ) := by simp [R,Polynomial.eval_map]
  change (D:ℝ)<R.eval (n:ℝ) at hn
  rw [he] at hn
  exact_mod_cast hn

/-- For every odd-degree, positive-leading polynomial and every power
substitution on a progression, both the multiplicity exponent and the
logarithmic exceptional-set saving can be taken strictly positive. -/
theorem odd_polynomial_on_powers_logRich (P : Polynomial ℤ) (k r A M : ℕ)
    (hk : 0<k) (hr : 0<r) (hM : 0<M) (hodd : Odd P.natDegree) (hl : 0<P.leadingCoeff) :
    ∃ H : ℝ, 0<H ∧ LogRich k (fun j => (P.eval (((A+M*j:ℕ):ℤ)^r)).toNat) H := by
  have hgrows (B U V : ℕ) (hV : 0<V) :
      ∀ᶠ j : ℕ in atTop, (B:ℤ) < P.eval (((U+V*j:ℕ):ℤ)^r) := by
    obtain ⟨D,hD⟩ := eventually_atTop.mp (large_odd_polynomial P B hodd hl)
    filter_upwards [eventually_ge_atTop D] with j hj
    have harg : D ≤ (U+V*j)^r := hj.trans ((Nat.le_mul_of_pos_left _ hV).trans
      ((Nat.le_add_left ..).trans (Nat.le_self_pow hr.ne' _)))
    exact_mod_cast hD _ harg
  by_cases h0 : P.eval 0=0
  · refine ⟨1,by norm_num,?_⟩
    have hlin : LogRich k (fun j => A+M*j) 1 := by
      simpa only [mul_one,one_mul,pow_one,add_zero,Int.toNat_natCast] using
        all_signed_binomial_logRich k 1 1 A M 0 hk (by decide) (by decide) hM 1 (by norm_num)
    apply logRich_of_eventual_multiples hlin
    filter_upwards [hgrows 0 A M hM] with j hj
    let x : ℤ := (A+M*j:ℕ)
    have hn : 0<P.eval (x^r) := hj
    refine ⟨Int.pos_iff_toNat_pos.mp hn,?_⟩
    have hd := Polynomial.sub_dvd_eval_sub (x^r) 0 P
    rw [h0,sub_zero,sub_zero] at hd
    have hd' : x ∣ ((P.eval (x^r)).toNat:ℤ) := by
      rw [Int.toNat_of_nonneg hn.le]; exact (dvd_pow_self x hr.ne').trans hd
    exact Int.natCast_dvd_natCast.mp hd'
  obtain ⟨B,hB⟩ := odd_polynomial_signs P hodd hl
  apply exists_logRich_of_classes k hk
  intro i
  let U := A+M*i.val
  let V := M*k
  let t := k-U^r%k
  have hrem := Nat.mod_lt (U^r) hk
  have ht : 0<t := by dsimp [t]; omega
  have hV : 0<V := Nat.mul_pos hM hk
  obtain ⟨ℓ,c,hℓ,hclass,hc,hco,hce⟩ := negative_coprime_shift P k r t B hk hr ht h0 hB
  have heq (j : ℕ) : A+M*(i.val+k*j) = U+V*j := by dsimp [U,V]; ring
  simp only [heq]
  apply logRich_of_single_power_shift (A:=U) (M:=V) hk hr ht hc hV hℓ (hclass.of_mul_right k) hco
  · intro j
    have hv : V*j ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) j)
    have hu : U+V*j ≡ U [MOD k] := by simpa using hv.add_left U
    have hx := (hu.pow r).trans (Nat.mod_modEq ..).symm
    have hi : t*ℓ ≡ t [MOD k] := by simpa using (hclass.of_mul_left 4).mul_left t
    have hsum := hx.add hi
    rw [show U^r%k+t=k by dsimp [t]; omega] at hsum
    exact Nat.modEq_zero_iff_dvd.mp (hsum.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)))
  · filter_upwards [hgrows c U V hV] with j hj
    let x := U+V*j
    have hn : (c:ℤ)<P.eval ((x:ℤ)^r) := hj
    have hpos : 0≤P.eval ((x:ℤ)^r) := (Int.natCast_nonneg _).trans hn.le
    refine ⟨by change c<(P.eval ((x:ℤ)^r)).toNat; omega,?_⟩
    have hd := Polynomial.sub_dvd_eval_sub ((x:ℤ)^r) (-(t*ℓ:ℕ):ℤ) P
    rw [hce,sub_neg_eq_add,sub_neg_eq_add] at hd
    have hcast : (x:ℤ)^r+(t*ℓ:ℕ) ∣ ((P.eval ((x:ℤ)^r)).toNat:ℤ)+(c:ℤ) := by
      rw [Int.toNat_of_nonneg hpos]
      exact hd
    exact_mod_cast hcast

#print axioms odd_polynomial_on_powers_logRich

end ErdosStraus.BinomialShift
