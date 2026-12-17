import ErdosStraus.QuantitativeQuadratic

namespace ErdosStraus.BinomialShift

/-- Cancelling a common factor in numerator and denominator contracts
the first-term gap and preserves the first denominator and all ratios. -/
theorem HasRatioCluster.cancel {s k n B : ℕ} {t : ℝ} (hs : 0<s)
    (h : HasRatioCluster (s*k) (s*n) B t) : HasRatioCluster k n B t := by
  obtain ⟨T,hl,hu,D,hD,hw⟩ := h
  rw [Nat.mul_assoc] at hl hu
  have hlow := (Nat.mul_lt_mul_left hs).mp hl
  have hcap : k*T≤n+B := by
    have hc : k*T-n≤s*(k*T-n) := Nat.le_mul_of_pos_left _ hs
    rw [Nat.mul_sub] at hc
    omega
  refine ⟨T,hlow,hcap,D,hD,?_⟩
  intro d hd
  obtain ⟨h₁,h₂,h₃,y,hr⟩ := hw d hd
  have he : ((s*k:ℕ):ℚ)/(s*n:ℕ)=(k:ℚ)/n := by
    push_cast
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hs.ne')
  exact ⟨h₁,h₂,h₃,y,by simpa only [StrictRepresentation,he] using hr⟩

/-- Every positive-leading integer quadratic with nonzero discriminant
has many squarefree ratios at one uniformly near-minimal first term. -/
theorem quadratic_polynomial_logRatioRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hdeg : P.natDegree=2) (hl : 0<P.leadingCoeff)
    (hdisc : (P.coeff 1)^2 ≠ 4*P.coeff 2*P.coeff 0) (H : ℝ) (hH : 0<H) :
    LogRatioRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  let a := (P.coeff 2).toNat
  let b := P.coeff 1
  let v := 4*(a:ℤ)*P.coeff 0-b^2
  have ha : 0<P.coeff 2 := by simpa [Polynomial.leadingCoeff,hdeg] using hl
  have he : (a:ℤ) = P.coeff 2 := Int.toNat_of_nonneg ha.le
  have hap : 0<a := by dsimp [a]; omega
  have hv : v≠0 := by dsimp [v,b]; rw [he]; exact sub_ne_zero.mpr hdisc.symm
  let J := b.natAbs+1
  let u := 2*a
  let U := (u:ℤ)*((A+M*J:ℕ):ℤ)+b
  have hu : 0<u := by dsimp [u]; positivity
  have hjx : J≤u*(A+M*J) := (Nat.le_mul_of_pos_left J hM).trans
    ((Nat.le_add_left (M*J) A).trans (Nat.le_mul_of_pos_left _ hu))
  have hU : 0≤U := by
    have h : (J:ℤ)≤(u:ℤ)*((A+M*J:ℕ):ℤ) := by exact_mod_cast hjx
    dsimp [U,J] at *; omega
  obtain ⟨B,hb⟩ := signed_binomial_logRatioRich (4*a*k) 1 2 U.toNat (u*M) v (by positivity)
    (by decide) (by decide) (Nat.mul_pos hu hM) hv H hH
  apply logRatioRich_of_tail (J:=J)
  refine ⟨B,hb.mono ?_⟩
  intro j t hj
  let x := A+M*(J+j)
  have hx : ((U.toNat+(u*M)*j:ℕ):ℤ) = (u:ℤ)*(x:ℤ)+b := by
    push_cast; rw [Int.toNat_of_nonneg hU]
    dsimp [U,x]; ring
  have hval : ((u:ℤ)*(x:ℤ)+b)^2+v = ((4*a:ℕ):ℤ)*P.eval (x:ℤ) := by
    rw [Polynomial.eval_eq_sum_range' (n:=3) (p:=P) (by omega)]
    simp [v,u,b,Finset.sum_range_succ,he]
    ring
  change HasRatioCluster (4*a*k) _ B t at hj
  simp only [one_mul,Nat.cast_pow,hx,hval,scale_toNat] at hj
  exact hj.cancel (by positivity)

#print axioms quadratic_polynomial_logRatioRich

end ErdosStraus.BinomialShift
