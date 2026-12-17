import ErdosStraus.BinomialDensity

namespace ErdosStraus.BinomialShift

open QuadraticDensity

theorem odd_polynomial_signs (P : Polynomial ℤ)
    (hodd : Odd P.natDegree) (hpos : 0 < P.leadingCoeff) :
    ∃ B : ℕ, ∀ x ≥ B, 0 < P.eval (x:ℤ) ∧ P.eval (-(x:ℤ)) < 0 := by
  let R := P.map (Int.castRingHom ℝ)
  have hd : 0 < P.natDegree := by obtain ⟨b,hb⟩ := hodd; omega
  have hdeg : R.natDegree=P.natDegree := by
    dsimp [R]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hl : 0 < R.leadingCoeff := by
    dsimp [R]; rw [Polynomial.leadingCoeff_map' Int.cast_injective]
    change (0:ℝ) < (P.leadingCoeff:ℝ)
    exact_mod_cast hpos
  have ht := (R.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hdeg ▸ hd)) hl.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  let N := R.comp (-Polynomial.X)
  have hnd : 0 < N.degree := by
    apply Polynomial.natDegree_pos_iff_degree_pos.mp
    simpa [N,Polynomial.natDegree_comp,hdeg] using hd
  have hnl : N.leadingCoeff ≤ 0 := by
    simpa [N,Polynomial.comp_neg_X_leadingCoeff_eq,hdeg,hodd.neg_one_pow] using hl.le
  have hb := (N.tendsto_atBot_of_leadingCoeff_nonpos hnd hnl).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ((ht.eventually (Filter.eventually_gt_atTop (0:ℝ))).and
    (hb.eventually (Filter.eventually_lt_atBot (0:ℝ))))
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨hp,hn⟩ := hB x hx
  change 0 < R.eval (x:ℝ) at hp
  change N.eval (x:ℝ) < 0 at hn
  have hcast (y : ℤ) : R.eval (y:ℝ) = ((P.eval y:ℤ):ℝ) := by
    simp [R,Polynomial.eval_map]
  have hp' : (0:ℝ) < ((P.eval (x:ℤ):ℤ):ℝ) := by rw [← hcast]; exact_mod_cast hp
  have hn' : ((P.eval (-(x:ℤ)):ℤ):ℝ) < 0 := by
    rw [← hcast]
    simpa [N,Polynomial.eval_comp] using hn
  exact ⟨by exact_mod_cast hp',by exact_mod_cast hn'⟩

/-- An eventually positive polynomial yields arbitrarily many increasing
triples in density if it takes a negative value on each residue class of
negative integers modulo the numerator. -/
theorem polynomial_density_of_negative_values (P : Polynomial ℤ) (k A M L : ℕ)
    (hk : 0 < k) (hM : 0 < M)
    (hpos : ∃ B : ℕ, ∀ x ≥ B, 0 < P.eval (x:ℤ))
    (hneg : ∀ i < k, ∃ S : ℕ, 0 < S ∧ k ∣ i+S ∧ P.eval (-(S:ℤ)) < 0) :
    DensityOne (fun j => ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
      ∀ z ∈ R, StrictRepresentation k (P.eval ((A+M*j:ℕ):ℤ)).toNat z) := by
  obtain ⟨B,hB⟩ := hpos
  let good (j : ℕ) := ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
    ∀ z ∈ R, StrictRepresentation k (P.eval ((A+M*j:ℕ):ℤ)).toNat z
  have each (i : ℕ) (hi : i ∈ Finset.range k) :
      DensityOne (fun j => (A+M*j) ≡ i [MOD k] → good j) := by
    obtain ⟨S,hS,hki,hnegS⟩ := hneg i (Finset.mem_range.mp hi)
    let c := (-(P.eval (-(S:ℤ)))).toNat
    have hc : 0 < c := by dsimp [c]; omega
    have he : P.eval (-(S:ℤ)) = -(c:ℤ) := by dsimp [c]; omega
    let T := max (max k (2*c)) (B+S)
    have hlocal : DensityOne (fun j => ∃ F : Finset ℕ, F.card=L+1 ∧ ∀ q ∈ F,
        q.Prime ∧ T<q ∧ c ∣ q+1 ∧ q ∣ A+M*j+S) := by
      apply density_one_many_local_witnesses _ c (c-1) (max T M) (L+1) hc (by omega)
        ((Nat.coprime_self_sub_left hc).mpr (by simp))
      intro q hq hcq hlarge
      have hcong : q ≡ c-1 [MOD c] := hcq.trans (Nat.mod_eq_of_lt (by omega)).symm
      have hd := hcong.add_right 1
      rw [Nat.sub_add_cancel hc] at hd
      have hdiv := Nat.modEq_zero_iff_dvd.mp (hd.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl c)))
      obtain ⟨w,hw⟩ := index_attains hq (A+S) M hM ((le_max_right ..).trans_lt hlarge) 0
      refine ⟨w,fun j hj => ⟨hq,(le_max_left ..).trans_lt hlarge,hdiv,?_⟩⟩
      rw [show A+M*j+S=(A+S)+M*j by omega]
      exact (ZMod.natCast_eq_zero_iff ..).mp (hw j hj)
    apply hlocal.mono
    rintro j ⟨F,hF,hhits⟩ hx
    let x := A+M*j
    have hnon : F.Nonempty := Finset.card_pos.mp (by omega)
    have hh := hhits hnon.choose hnon.choose_spec
    have hlarge := (le_max_right (max k (2*c)) (B+S)).trans_lt hh.2.1
    have hle : hnon.choose ≤ x+S := Nat.le_of_dvd (by dsimp [x]; omega) hh.2.2.2
    have hxpos : 0 < P.eval (x:ℤ) := hB x (by omega)
    let n := (P.eval (x:ℤ)).toNat
    have hn : 0 < n := by dsimp [n]; omega
    have hncast : P.eval (x:ℤ) = (n:ℤ) := by dsimp [n]; omega
    have hfac : x+S ∣ n+c := by
      have hf := Polynomial.sub_dvd_eval_sub (x:ℤ) (-(S:ℤ)) P
      rw [hncast,he,sub_neg_eq_add,sub_neg_eq_add] at hf
      exact_mod_cast hf
    have hkdiv : k ∣ x+S := ((hx.add_right S).dvd_iff (dvd_refl k)).mpr hki
    apply strict_triples_of_divisor_hits hk hn (hkdiv.trans hfac) hF
    intro q hq
    have hp := hhits q hq
    exact ⟨hp.1,(le_max_left ..).trans_lt hp.2.1,hp.2.2.1,hp.2.2.2.trans hfac⟩
  apply (DensityOne.finset_forall (Finset.range k) each).mono
  intro j hj
  exact hj ((A+M*j)%k) (Finset.mem_range.mpr (Nat.mod_lt _ hk)) (Nat.mod_modEq ..).symm

/-- Every odd-degree integer polynomial with positive leading coefficient
has arbitrarily many strictly increasing three-term representations of
k/P(x) for a density-one set of x on each arithmetic progression. -/
theorem odd_integer_polynomial_density_one_strict_triples (P : Polynomial ℤ) (k A M L : ℕ)
    (hk : 0 < k) (hM : 0 < M) (hodd : Odd P.natDegree) (hl : 0 < P.leadingCoeff) :
    DensityOne (fun j => ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
      ∀ z ∈ R, StrictRepresentation k (P.eval ((A+M*j:ℕ):ℤ)).toNat z) := by
  obtain ⟨B,hB⟩ := odd_polynomial_signs P hodd hl
  apply polynomial_density_of_negative_values P k A M L hk hM ⟨B,fun x hx => (hB x hx).1⟩
  intro i _
  let S := k*(B+i+1)-i
  have hle := Nat.le_mul_of_pos_left (B+i+1) hk
  have he : i+S=k*(B+i+1) := by dsimp [S]; omega
  exact ⟨S,by dsimp [S]; omega,⟨B+i+1,he⟩,(hB S (by dsimp [S]; omega)).2⟩

#print axioms polynomial_density_of_negative_values
#print axioms odd_integer_polynomial_density_one_strict_triples

end ErdosStraus.BinomialShift
