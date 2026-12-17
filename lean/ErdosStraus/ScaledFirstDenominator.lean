import ErdosStraus.SplitPrimeFirstDenominator

namespace ErdosStraus.BinomialShift

open Polynomial

/-- Scaling the numerator, input and shift together preserves each strict triple. -/
theorem HasExactRatioCluster.scale {k n s g : ℕ} {t : ℝ}
    (h : HasExactRatioCluster k n s t) (hg : 0<g) :
    HasExactRatioCluster (g*k) (g*n) (g*s) t := by
  obtain ⟨T,hs,hT,D,hD,hd⟩ := h
  refine ⟨T,Nat.mul_pos hg hs,by rw [mul_assoc,hT,mul_add],D,hD,?_⟩
  intro d hmem
  obtain ⟨h1,h2,h3,y,hy,hyT,hyd,he⟩ := hd d hmem
  refine ⟨h1,h2,h3,y,hy,hyT,hyd,?_⟩
  push_cast
  rwa [mul_div_mul_left _ _ (by exact_mod_cast hg.ne' : (g:ℚ)≠0)]

/-- If g divides the progression step and the value at its base, the
restriction to the progression factors over the integers as g times a
polynomial of the original degree with positive leading coefficient. -/
private theorem divide_progression_polynomial (P : Polynomial ℤ) (A M g : ℕ)
    (hl : 0<P.leadingCoeff) (hM : 0<M) (hg : 0<g) (hgm : g∣M)
    (hga : (g:ℤ)∣P.eval (A:ℤ)) :
    ∃ Q : Polynomial ℤ, Q.natDegree=P.natDegree ∧ 0<Q.leadingCoeff ∧
      ∀ j : ℕ, P.eval ((A+M*j:ℕ):ℤ)=(g:ℤ)*Q.eval (j:ℤ) := by
  let U : Polynomial ℤ := C (M:ℤ)*X+C (A:ℤ)
  have hMi : (M:ℤ)≠0 := by exact_mod_cast hM.ne'
  have hgi : 0<(g:ℤ) := by exact_mod_cast hg
  have hdU : U.natDegree=1 := natDegree_linear hMi
  have hlU : U.leadingCoeff=(M:ℤ) := leadingCoeff_linear hMi
  obtain ⟨R,hR⟩ := X_sub_C_dvd_sub_C_eval (a:=(A:ℤ)) (p:=P)
  have he := congrArg (fun W : Polynomial ℤ => W.comp U) hR
  simp only [sub_comp,C_comp,mul_comp,X_comp] at he
  have hdU' : C (g:ℤ)∣U-C (A:ℤ) := by
    simpa [U] using dvd_mul_of_dvd_left (map_dvd C (Int.natCast_dvd_natCast.mpr hgm)) (X:Polynomial ℤ)
  have hsub : C (g:ℤ)∣P.comp U-C (P.eval (A:ℤ)) := he ▸ dvd_mul_of_dvd_left hdU' _
  have hdiv : C (g:ℤ)∣P.comp U := by
    simpa using dvd_add hsub (map_dvd C hga)
  obtain ⟨Q,hQ⟩ := hdiv
  have hdQ := congrArg natDegree hQ
  rw [natDegree_comp,hdU,mul_one,natDegree_C_mul hgi.ne'] at hdQ
  have hlQ := congrArg leadingCoeff hQ
  rw [leadingCoeff_comp (by omega : U.natDegree≠0),hlU,leadingCoeff_mul,leadingCoeff_C] at hlQ
  have hM' : 0<(M:ℤ) := by exact_mod_cast hM
  have hp := mul_pos hl (pow_pos hM' P.natDegree)
  rw [hlQ] at hp
  refine ⟨Q,hdQ.symm,pos_of_mul_pos_right hp hgi.le,?_⟩
  intro j
  have h := congrArg (Polynomial.eval (j:ℤ)) hQ
  simpa [U,add_comm] using h

/-- For any shift dividing twice the numerator, all but logarithmically
few progression indices have many strict triples sharing k*T = P(x)+s. -/
theorem all_degrees_first_denominator_of_dvd_twice (P : Polynomial ℤ) (k A M s : ℕ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hs : s∣2*k) (hstep : k∣M) (hbase : (k:ℤ)∣P.eval (A:ℤ)+(s:ℤ)) :
    LogAbundance (fun j => HasExactRatioCluster k
      (P.eval ((A+M*j:ℕ):ℤ)).toNat s) (1/(64*(P.natDegree:ℝ))) := by
  let g := k.gcd s
  let a := k/g
  let b := s/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hk
  have hga : g*a=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hgb : g*b=s := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ha : 0<a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hga; omega
  have his : b∣2 := by
    have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    apply hcop.symm.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [hgb,← mul_assoc,hga,mul_comm]
    exact hs
  have hgi : 0<(g:ℤ) := by exact_mod_cast hg
  have hgaI : (g:ℤ)*(a:ℤ)=(k:ℤ) := by exact_mod_cast hga
  have hgbI : (g:ℤ)*(b:ℤ)=(s:ℤ) := by exact_mod_cast hgb
  have hbaseg : (g:ℤ)∣P.eval (A:ℤ) := by
    have hsum := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left k s)).trans hbase
    simpa [g] using dvd_sub hsum (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right k s))
  obtain ⟨Q,hQ,hlQ,heval⟩ := divide_progression_polynomial P A M g hl hM hg
    ((Nat.gcd_dvd_left ..).trans hstep) hbaseg
  have hi (j : ℕ) : (k:ℤ)∣P.eval ((A+M*j:ℕ):ℤ)+(s:ℤ) := by
    let x : ℤ := ((A+M*j:ℕ):ℤ)
    have hdiff : (k:ℤ)∣x-A := by
      simpa [x] using dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hstep) (j:ℤ)
    have h := dvd_add (hdiff.trans (Polynomial.sub_dvd_eval_sub x (A:ℤ) P)) hbase
    convert h using 1
    ring
  have hlocal (j : ℕ) : (a:ℤ)∣Q.eval ((0+1*j:ℕ):ℤ)+(b:ℤ) := by
    have h := hi j
    rw [heval,←hgaI,←hgbI,←mul_add,mul_dvd_mul_iff_left hgi.ne'] at h
    simpa using h
  have hr := all_degrees_exact_first_denominator Q a 0 1 b (hQ ▸ hdeg) hlQ ha
    (by decide) his hlocal
  rw [hQ] at hr
  refine hr.mono (fun j t hc => ?_)
  simp only [Nat.one_mul,Nat.zero_add] at hc
  have h := hc.scale hg
  rw [hga,hgb] at h
  rw [heval]
  by_cases hp : 0≤Q.eval (j:ℤ)
  · convert h using 2
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (mul_nonneg hgi.le hp),Nat.cast_mul,Int.toNat_of_nonneg hp]
  · have hz : (g:ℤ)*Q.eval (j:ℤ)≤0 := mul_nonpos_of_nonneg_of_nonpos hgi.le (by omega)
    simpa [Int.toNat_eq_zero.mpr (by omega : Q.eval (j:ℤ)≤0),Int.toNat_eq_zero.mpr hz] using h

#print axioms all_degrees_first_denominator_of_dvd_twice

end ErdosStraus.BinomialShift
