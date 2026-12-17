import ErdosStraus.IdealPrimeHarmonicSharp

namespace ErdosStraus.IdealPrimeHarmonic

open Finset Filter Topology NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

private noncomputable def smooth (s : ℝ) (I : Ideal (𝓞 K)) : ℝ :=
  ((Ideal.absNorm I : ℝ)^s)⁻¹

private noncomputable def coeff (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ)^s

private noncomputable def zeta (s : ℝ) := ∑' n, coeff K s n

private theorem complex_zeta (s : ℝ) : (zeta K s : ℂ) = dedekindZeta K s := by
  unfold zeta dedekindZeta LSeries
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp [coeff, LSeries.term_def, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_cpow n.cast_nonneg]

private theorem sum_smooth_le_zeta {s : ℝ} (hs : zeta K s ≠ 0)
    (S : Finset (Ideal (𝓞 K))) (hn : ∀ I∈S, I ≠ 0) :
    ∑ I∈S, smooth K s I ≤ zeta K s := by
  classical
  have hsum : Summable (coeff K s) := by
    by_contra h
    exact hs (tsum_eq_zero_of_not_summable h)
  let f (n:ℕ) := ((n:ℝ)^s)⁻¹
  change ∑ I∈S, f (Ideal.absNorm I) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to' (fun I hI => mem_image_of_mem Ideal.absNorm hI) f]
  apply le_trans _ (hsum.sum_le_tsum (S.image Ideal.absNorm) (fun n _ => by
    dsimp [coeff]; split_ifs <;> positivity))
  apply sum_le_sum
  intro n h
  obtain ⟨I,hI,he⟩ := mem_image.mp h
  have h0 : n ≠ 0 := fun h => hn I hI (Ideal.absNorm_eq_zero_iff.mp (he.trans h))
  rw [coeff, if_neg h0, div_eq_mul_inv, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by dsimp [f]; positivity)
  exact_mod_cast (show (S.filter (fun I => Ideal.absNorm I = n)).card ≤
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} by
    let F := S.filter (fun I => Ideal.absNorm I = n)
    letI : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOf_absNorm_eq (S:=𝓞 K) n).fintype
    let g (I : F) : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := ⟨I.val,(mem_filter.mp I.2).2⟩
    have hg : Function.Injective g := fun _ _ e => Subtype.ext
      (congrArg (fun x : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} => x.val) e)
    calc
      F.card = Nat.card F := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ _ := Nat.card_le_card_of_injective g hg)

private theorem squarefree_euler {s : ℝ} (hs : zeta K s ≠ 0) (X : ℕ) :
    ∏ P∈primes K X, (1+smooth K s P) ≤ zeta K s := by
  classical
  let T := primes K X
  let J (U : Finset (Ideal (𝓞 K))) := ∏ P∈U, P
  have nz {U : Finset (Ideal (𝓞 K))} (hU : U ⊆ T) : J U ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun P hP => ((mem_bounded K).mp (mem_filter.mp (hU hP)).1).2
  have fac (U : Finset (Ideal (𝓞 K))) (hU : U ⊆ T) : normalizedFactors (J U) = U.val := by
    induction U using Finset.induction_on with
    | empty => exact normalizedFactors_one
    | insert P U hP ih =>
      obtain ⟨hp,hu⟩ := Finset.insert_subset_iff.mp hU
      obtain ⟨hb,hpr⟩ := mem_filter.mp hp
      have h0 := ((mem_bounded K).mp hb).2
      have hprime := (Ideal.prime_iff_isPrime h0).mpr hpr
      rw [show J (insert P U) = P * J U from prod_insert hP,
        normalizedFactors_mul h0 (nz hu), normalizedFactors_irreducible hprime.irreducible, ih hu]
      simp [Finset.insert_val_of_notMem hP]
  have inj : Set.InjOn J (↑T.powerset) := by
    intro U hU V hV he
    apply Finset.val_injective
    rw [← fac U (mem_powerset.mp hU), ← fac V (mem_powerset.mp hV), he]
  calc
    _ = ∑ U∈T.powerset, ∏ P∈U, smooth K s P := prod_one_add _
    _ = ∑ U∈T.powerset, smooth K s (J U) := by
      apply sum_congr rfl
      intro U _
      simp only [smooth, J, map_prod, Nat.cast_prod, Finset.prod_inv_distrib,
        Real.finset_prod_rpow _ _ (fun P _ => Nat.cast_nonneg (Ideal.absNorm P))]
    _ = ∑ I∈T.powerset.image J, smooth K s I := (sum_image inj).symm
    _ ≤ _ := sum_smooth_le_zeta K hs _ (by
      intro I hI
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hI
      exact nz (mem_powerset.mp hU))

private theorem pole_bound {t : ℝ} (ht : 1 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      0 < zeta K (1+Real.log t / Real.log X) ∧
      zeta K (1+Real.log t / Real.log X) ≤ C * Real.log X := by
  let h (X : ℕ) := Real.log t / Real.log X
  have ht' := Real.log_pos ht
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero : Tendsto h atTop (𝓝 0) := hlim.const_div_atTop _
  have hpos : ∀ᶠ X : ℕ in atTop, 0 < h X := by
    filter_upwards [hlim.eventually_gt_atTop 0] with X hX
    exact div_pos ht' hX
  have ls : Tendsto (fun X : ℕ => 1+h X) atTop (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hzero,
      hpos.mono fun X hX => by simpa using hX⟩
  have lp : Tendsto (fun X => h X * zeta K (1+h X)) atTop (𝓝 (dedekindZeta_residue K)) := by
    have l := Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp ls)
    simpa [Function.comp_def, ← complex_zeta, Complex.mul_re] using l
  let R := dedekindZeta_residue K
  have hR : 0 < R := dedekindZeta_residue_pos K
  refine ⟨(R+1)/Real.log t, by positivity, ?_⟩
  filter_upwards [lp.eventually (lt_mem_nhds hR),
    lp.eventually (gt_mem_nhds (show R<R+1 by linarith)), hpos,
    hlim.eventually_gt_atTop 0] with X hl hu hp hx
  change 0 < h X * zeta K (1+h X) at hl
  change h X * zeta K (1+h X) < R+1 at hu
  refine ⟨pos_of_mul_pos_right hl hp.le, ?_⟩
  change zeta K (1+h X) ≤ _
  calc
    _ ≤ (R+1) / h X := (le_div_iff₀ hp).mpr (by linarith only [hu])
    _ = _ := by dsimp [h]; field_simp

private theorem weight_vs_smooth {X : ℕ} {t : ℝ} (ht : 1<t) (hx : 1<(X:ℝ))
    {P : Ideal (𝓞 K)} (hp : P ∈ primes K X) :
    weight K P ≤ t * (Real.log (1 + smooth K (1+Real.log t / Real.log X) P) + (weight K P)^2) := by
  classical
  obtain ⟨hn,h0⟩ := (mem_bounded K).mp (mem_filter.mp hp).1
  let N : ℝ := Ideal.absNorm P
  let h := Real.log t / Real.log X
  let v := smooth K (1+h) P
  have hN : (1:ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun hz => h0 (Ideal.absNorm_eq_zero_iff.mp hz))
  have hNp : 0 < N := by linarith
  have hXp : 0 < (X:ℝ) := by linarith
  have hh : 0 < h := div_pos (Real.log_pos ht) (Real.log_pos hx)
  have he : weight K P = N^h*v := by
    change N⁻¹ = N^h*(N^(1+h))⁻¹
    rw [Real.rpow_add hNp, Real.rpow_one]
    field_simp [hNp.ne', (Real.rpow_pos_of_pos hNp h).ne']
  have hl : 1 ≤ N^h := Real.one_le_rpow hN hh.le
  have hu : N^h ≤ t := calc
    _ ≤ (X:ℝ)^h := Real.rpow_le_rpow hNp.le (by dsimp [N]; exact_mod_cast hn) hh.le
    _ = t := by rw [Real.rpow_def_of_pos hXp, show Real.log X*h=Real.log t by
                  dsimp [h]; field_simp [(Real.log_pos hx).ne'], Real.exp_log (by linarith)]
  have hv : 0 ≤ v := by dsimp [v,smooth]; positivity
  have hvw : v ≤ weight K P := by rw [he]; nlinarith [mul_nonneg (sub_nonneg.mpr hl) hv]
  have hlog : v-v^2 ≤ Real.log (1+v) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (show 0<1+v by linarith))
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by linarith : 0<1+v)]
    nlinarith [mul_nonneg (sq_nonneg v) hv]
  change weight K P ≤ t * (Real.log (1+v) + _)
  calc
    _ = N^h*v := he
    _ ≤ t*v := mul_le_mul_of_nonneg_right hu hv
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_le_sq' (by linarith : -weight K P ≤ v) hvw])
      (by linarith)

/-- The prime-ideal reciprocal sum has upper logarithmic coefficient at most one. -/
theorem eventually_prime_ideal_harmonic_upper {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∑ P∈primes K X, weight K P ≤ (1+ε)*Real.log (Real.log X) := by
  classical
  let t := 1+ε/2
  have ht : 1<t := by dsimp [t]; linarith
  obtain ⟨C,hC,hpole⟩ := pole_bound K ht
  let D : ℝ := (Module.finrank ℚ K:ℝ)*(∑' p : ℕ, ((p:ℝ)^2)⁻¹)
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim2 := Real.tendsto_log_atTop.comp hlim
  have htpos : 0<t := by linarith
  filter_upwards [hpole, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 1,
    hlim2.eventually_ge_atTop (t*(Real.log C + D)/(ε/2))] with X hp hx hlarge
  let s := 1 + Real.log t / Real.log X
  let S := primes K X
  have hlog : ∑ P∈S, Real.log (1+smooth K s P) ≤ Real.log C + Real.log (Real.log X) := by
    have hw (P : Ideal (𝓞 K)) : 0 < 1+smooth K s P := by dsimp [smooth]; positivity
    rw [← Real.log_prod S _ (fun P _ => (hw P).ne'), ← Real.log_mul hC.ne' (Real.log_pos hx).ne']
    exact Real.log_le_log (prod_pos (fun P _ => hw P))
      ((squarefree_euler K hp.1.ne' X).trans hp.2)
  have hs : ∑ P∈S, (weight K P)^2 ≤ D := prime_ideal_squared_weights_le K X
  have hlarge' : t*(Real.log C+D) ≤ Real.log (Real.log X) * (ε/2) :=
    (div_le_iff₀ (by linarith : 0<ε/2)).mp hlarge
  calc
    _ ≤ ∑ P∈S, t*(Real.log (1+smooth K s P)+(weight K P)^2) :=
      sum_le_sum fun P hP => weight_vs_smooth K ht hx hP
    _ = t*((∑ P∈S, Real.log (1+smooth K s P))+∑ P∈S, (weight K P)^2) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ t*((Real.log C + Real.log (Real.log X))+D) :=
      mul_le_mul_of_nonneg_left (add_le_add hlog hs) htpos.le
    _ ≤ _ := by dsimp [t] at *; linarith only [hlarge']

#print axioms eventually_prime_ideal_harmonic_upper

end ErdosStraus.IdealPrimeHarmonic
