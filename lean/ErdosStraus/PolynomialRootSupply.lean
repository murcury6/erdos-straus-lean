import ErdosStraus.QuantitativeOddPowers
import ErdosStraus.RatioClusters

namespace ErdosStraus.BinomialShift

open Filter Finset Polynomial ErdosStraus.SieveCutoff

/-- Prime progressions for shifted polynomial roots. The extra modulus
allows the same progressions to support a change of variable. -/
structure PolynomialRootClasses (P : Polynomial ℤ) (k d : ℕ) (z : ℤ) where
  shifts : Finset ℕ
  modulus : ℕ → ℕ
  classes : ℕ → Finset ℕ
  cutoff : ℕ
  admissible : ∀ s ∈ shifts, 0<s ∧ (k:ℤ) ∣ (s:ℤ)+z
  reduced : ∀ s ∈ shifts, 0<modulus s ∧ ∀ a∈classes s, a<modulus s ∧ a.Coprime (modulus s)
  roots : ∀ s ∈ shifts, ∀ q : ℕ, q.Prime → cutoff<q → q%(modulus s) ∈ classes s →
    d*s ∣ q+1 ∧ ∃ x : ZMod q, (P.map (Int.castRingHom (ZMod q))).eval x + (s:ZMod q) = 0

noncomputable def PolynomialRootClasses.weight {P k d z} (S : PolynomialRootClasses P k d z) : ℝ :=
  ∑ s∈S.shifts, ((S.classes s).card:ℝ)/(64*(S.modulus s).totient)

/-- Arbitrarily large total prime-progression weight for each prescribed
shift congruence and each additional prime modulus. -/
def HasPolynomialRootSupply (P : Polynomial ℤ) : Prop :=
  ∀ k d : ℕ, ∀ z : ℤ, ∀ W : ℝ, 0<k → 0<d → ∃ S : PolynomialRootClasses P k d z, W<S.weight

private theorem polynomial_eventually_above (P : Polynomial ℤ) (hp : 0<P.natDegree)
    (hl : 0<P.leadingCoeff) (B : ℕ) :
    ∀ᶠ x : ℕ in atTop, (B:ℤ)<P.eval (x:ℤ) := by
  have he := P.natDegree_pos_iff_degree_pos.mp hp
  have hlead : 0<(P-Polynomial.C (B:ℤ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt]
    · exact hl
    · exact Polynomial.degree_C_le.trans_lt he
  simpa using eventually_pos_polynomial (P-Polynomial.C (B:ℤ)) hlead

/-- Root classes imply the quantitative three-term result in every
positive-step arithmetic progression. -/
theorem logRatioRich_of_polynomial_root_supply (P : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hH : 0<H) (supp : HasPolynomialRootSupply P) :
    LogRatioRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  classical
  apply logRatioRich_of_residue_classes k hk
  intro i
  let U := A+M*i.val
  let V := M*k
  have hV : 0<V := Nat.mul_pos hM hk
  have heq (j : ℕ) : A+M*(i.val+k*j)=U+V*j := by dsimp [U,V]; ring
  simp only [heq]
  obtain ⟨S,hweight⟩ := supp k 1 (P.eval (U:ℤ)) (2*(H+1)) hk (by decide)
  let B := max (max k V) (max S.cutoff (S.shifts.sup id))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (polynomial_eventually_above P hdeg hl B)
  let x (j : ℕ) := U+V*(J+j)
  let f (j : ℕ) := (P.eval (x j:ℤ)).toNat
  have hbig (j : ℕ) : (B:ℤ)<P.eval (x j:ℤ) :=
    hJ (x j) ((Nat.le_add_right J j).trans ((Nat.le_mul_of_pos_left _ hV).trans (Nat.le_add_left ..)))
  have hcast (j : ℕ) : (f j:ℤ)=P.eval (x j:ℤ) := Int.toNat_of_nonneg
    ((Int.natCast_nonneg B).trans (hbig j).le)
  have hf (j : ℕ) : B<f j := by have := hcast j; have := hbig j; omega
  have hbnd (s : ℕ) (hs : s∈S.shifts) : s≤B := (Finset.le_sup (f:=id) hs).trans
    ((le_max_right ..).trans (le_max_right ..))
  let marks : ProgressionMarks k f := {
    indices := S.shifts
    shift := id
    inj := fun _ _ _ _ h => h
    modulus := S.modulus
    classes := S.classes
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
        exact_mod_cast (dvd_mul_of_dvd_left (dvd_mul_left k M) (J+j))
      have he := hx.trans (Polynomial.sub_dvd_eval_sub (x j:ℤ) (U:ℤ) P)
      convert dvd_add he (S.admissible s hs).2 using 1
      ring
    reduced := S.reduced
    roots := by
      intro s hs q hq hlarge hmem
      obtain ⟨hdiv,w,hw⟩ := S.roots s hs q hq
        (((le_max_left ..).trans (le_max_right ..)).trans_lt hlarge) hmem
      obtain ⟨u,hu⟩ := QuadraticDensity.index_attains hq (U+V*J) V hV
        (((le_max_right ..).trans (le_max_left ..)).trans_lt hlarge) w
      refine ⟨u%q,Nat.mod_lt _ hq.pos,by simpa using hdiv,?_⟩
      intro j hj
      have hx : ((x j:ℕ):ZMod q)=w := by
        rw [show x j=(U+V*J)+V*j by dsimp [x]; ring]; exact hu j hj
      change q ∣ f j+s
      apply Int.natCast_dvd_natCast.mp
      rw [Nat.cast_add,hcast]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      change (Int.castRingHom (ZMod q)) (P.eval _ + _) = 0
      rw [map_add,← Polynomial.eval₂_at_apply,← Polynomial.eval_map]
      simpa [hx] using hw
  }
  apply logRatioRich_of_tail (J:=J)
  have hm : ∀ᶠ Z : ℕ in atTop, 2*(H+1)*logLog Z ≤ marks.system.mass Z := by
    filter_upwards [marks.eventually_mass_lower_totient,logLog_tendsto.eventually_ge_atTop 0] with Z hz hZ
    exact (mul_le_mul_of_nonneg_right hweight.le hZ).trans hz
  exact logRatioRich_of_lower_mass hk
    (fun j => (Nat.zero_le B).trans_lt (hf j)) marks.system hH zero_lt_one hm

theorem logRich_of_polynomial_root_supply (P : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hdeg : 0<P.natDegree) (hl : 0<P.leadingCoeff) (hk : 0<k) (hM : 0<M)
    (hH : 0<H) (supp : HasPolynomialRootSupply P) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H :=
  (logRatioRich_of_polynomial_root_supply P k A M H hdeg hl hk hM hH supp).strict

end ErdosStraus.BinomialShift
