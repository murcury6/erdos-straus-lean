import ErdosStraus.PolynomialDensityExtension
import ErdosStraus.QuantitativeBinomial

namespace ErdosStraus.BinomialShift

open Filter

/-- Lower bounds for counts of strictly ordered triples transport the
exception estimate, with the same exponents and implied constant. -/
theorem logRich_of_triple_transfer {k t : ℕ} {f g : ℕ → ℕ} {H : ℝ}
    (h : LogRich k f H)
    (lift : ∀ j T, ManyStrict k (f j) T → ManyStrict t (g j) T) : LogRich t g H := by
  obtain ⟨ε,hε,C,hC,hb⟩ := h
  refine ⟨ε,hε,C,hC,?_⟩
  filter_upwards [hb] with X hX
  apply le_trans _ hX
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard
  · rintro j ⟨hj,hbad⟩
    refine ⟨hj,fun ⟨W,hWt,hw⟩ => ?_⟩
    obtain ⟨V,hV,hv⟩ := lift j W.card ⟨W,le_rfl,hw⟩
    exact hbad ⟨V,hWt.trans (by exact_mod_cast hV),hv⟩
  · exact (Finset.range X).finite_toSet.subset fun j hj => Finset.mem_range.mpr hj.1

/-- A pure power can use the many triples at its linear factor, including
when the initial progression has offset zero. -/
theorem logRich_pure_power (k a r A M : ℕ) {H : ℝ}
    (ha : 0<a) (hr : 0<r) (hM : 0<M)
    (hlin : ∀ B : ℕ, LogRich k (fun j => B+M*j+1) H) :
    LogRich k (fun j => a*(A+M*j)^r) H := by
  apply logRich_of_tail (J:=1)
  apply logRich_of_triple_transfer (hlin (A+M-1))
  intro j T hw
  have he : A+M-1+M*j+1 = A+M*(1+j) := by rw [Nat.mul_add]; omega
  rw [he] at hw
  apply manyStrict_of_dvd _ (dvd_mul_of_dvd_right (dvd_pow_self _ hr.ne') a) hw
  exact Nat.mul_pos ha (pow_pos (by rw [Nat.mul_add]; omega) _)

/-- Clear a constant rational normalization and change the powered argument
by an arbitrary integral affine form of positive slope. -/
theorem logRich_of_power_identity (P F : Polynomial ℤ) (k r s u A M : ℕ) (v : ℤ) (H : ℝ)
    (hs : 0<s) (hu : 0<u) (hM : 0<M)
    (hbin : ∀ B N : ℕ, 0<N → LogRich (s*k) (fun j => (F.eval (((B+N*j:ℕ):ℤ)^r)).toNat) H)
    (heval : ∀ x : ℤ, (s:ℤ)*P.eval x=F.eval (((u:ℤ)*x+v)^r)) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  let D := v.natAbs+1
  let U := (u:ℤ)*((A+M*D:ℕ):ℤ)+v
  have hD : D ≤ u*(A+M*D) := (Nat.le_mul_of_pos_left D hM).trans
    ((Nat.le_add_left (M*D) A).trans (Nat.le_mul_of_pos_left _ hu))
  have hU : 0≤U := by
    have hx : (D:ℤ)≤(u:ℤ)*((A+M*D:ℕ):ℤ) := by exact_mod_cast hD
    dsimp [U,D] at *
    omega
  apply logRich_of_tail (J:=D)
  apply logRich_of_triple_transfer (hbin U.toNat (u*M) (Nat.mul_pos hu hM))
  intro j T hj
  let x := A+M*(D+j)
  have he : ((U.toNat+(u*M)*j:ℕ):ℤ) = (u:ℤ)*(x:ℤ)+v := by
    push_cast; rw [Int.toNat_of_nonneg hU]
    dsimp [x,U]; ring
  rw [he,← heval,scale_toNat] at hj
  exact (manyStrict_cancel s k _ _ hs).mp hj

/-- Completing the square transports signed binomial exceptional-set bounds
to every integer quadratic of positive leading coefficient. The zero
discriminant case uses a linear factor of the resulting square. -/
theorem quadratic_logRich_of_signed_binomials (P : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hk : 0<k) (hM : 0<M) (hdeg : P.natDegree=2) (hl : 0<P.leadingCoeff)
    (hbin : ∀ t r B N : ℕ, ∀ b : ℤ, 0<t → 0<r → 0<N → b≠0 →
      LogRich t (fun j => (((B+N*j:ℕ):ℤ)^r+b).toNat) H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  let a := (P.coeff 2).toNat
  let b := P.coeff 1
  let c := P.coeff 0
  have ha : 0<P.coeff 2 := by simpa [Polynomial.leadingCoeff,hdeg] using hl
  have he : (a:ℤ) = P.coeff 2 := Int.toNat_of_nonneg ha.le
  have hap : 0<a := by dsimp [a]; omega
  let δ := 4*(a:ℤ)*c-b^2
  let F : Polynomial ℤ := Polynomial.X + Polynomial.C δ
  apply logRich_of_power_identity P F k 2 (4*a) (2*a) A M b H (by positivity)
    (by positivity) hM
  · intro B N hN
    by_cases hz : δ=0
    · have hlin (D : ℕ) : LogRich (4*a*k) (fun j => D+N*j+1) H := by
        simpa using hbin (4*a*k) 1 D N 1 (by positivity) (by decide) hN (by decide)
      simpa [F,hz] using logRich_pure_power (4*a*k) 1 2 B N (by decide) (by decide) hN hlin
    · simpa [F] using hbin (4*a*k) 2 B N δ (by positivity) (by decide) hN hz
  · intro x
    rw [Polynomial.eval_eq_sum_range' (n:=3) (p:=P) (by omega)]
    simp [F,δ,Finset.sum_range_succ,b,c,he]
    ring

#print axioms quadratic_logRich_of_signed_binomials

/-- The power-of-log multiplicity and exceptional bounds hold for signed
binomials with every integral constant term, including zero. -/
theorem all_signed_binomial_logRich (k a r A M : ℕ) (b : ℤ) (hk : 0<k)
    (ha : 0<a) (hr : 0<r) (hM : 0<M) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H := by
  by_cases hb : b=0
  · have hlin (B : ℕ) : LogRich k (fun j => B+M*j+1) H := by
      simpa using signed_binomial_logRich k 1 1 B M 1 hk (by decide) (by decide) hM (by decide) H hH
    simpa only [hb,add_zero,Int.toNat_natCast] using logRich_pure_power k a r A M ha hr hM hlin
  exact signed_binomial_logRich k a r A M b hk ha hr hM hb H hH

/-- Every positive-leading integral quadratic on every positive-step
progression has polylogarithmically many distinct strict representations
apart from O(X / log(X)^H) indices, for each real H>0. -/
theorem quadratic_polynomial_logRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hdeg : P.natDegree=2) (hl : 0<P.leadingCoeff)
    (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  apply quadratic_logRich_of_signed_binomials P k A M H hk hM hdeg hl
  intro t r B N b ht hr hN hb
  simpa using signed_binomial_logRich t 1 r B N b ht (by decide) hr hN hb H hH

/-- Uniform formulation of the linear and quadratic cases. -/
theorem low_degree_polynomial_logRich (P : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hpos : 0<P.natDegree) (hdeg : P.natDegree≤2)
    (hl : 0<P.leadingCoeff) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  by_cases htwo : P.natDegree=2
  · exact quadratic_polynomial_logRich P k A M hk hM htwo hl H hH
  have hone : P.natDegree=1 := by omega
  have ha : 0<P.coeff 1 := by simpa [Polynomial.leadingCoeff,hone] using hl
  have hnat : 0<(P.coeff 1).toNat := Int.pos_iff_toNat_pos.mp ha
  have he (x : ℕ) : (P.eval (x:ℤ)).toNat = ((((P.coeff 1).toNat*x^1:ℕ):ℤ)+P.coeff 0).toNat := by
    rw [Polynomial.eval_eq_sum_range' (n:=2) (p:=P) (by omega)]
    simp [Finset.sum_range_succ,Int.toNat_of_nonneg ha.le,add_comm]
  simp_rw [he]
  exact all_signed_binomial_logRich k _ 1 A M _ hk hnat (by decide) hM H hH

#print axioms all_signed_binomial_logRich
#print axioms quadratic_polynomial_logRich

/-- Eventual positive multiples inherit the original power of log X of
representations. The finitely many early indices only affect the constant. -/
theorem logRich_of_eventual_multiples {k : ℕ} {f g : ℕ → ℕ} {H : ℝ}
    (hf : LogRich k f H) (hdiv : ∀ᶠ j : ℕ in atTop, 0<g j ∧ f j ∣ g j) : LogRich k g H := by
  obtain ⟨ε,hε,C,hC,hb⟩ := hf
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hdiv
  refine ⟨ε,hε,C+J,by positivity,?_⟩
  filter_upwards [hb,eventually_interval_scale H] with X hX hscale
  let bad (u : ℕ → ℕ) : Set ℕ := {j | j<X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ),
    (Real.log X)^ε ≤ (W.card:ℝ) ∧ ∀ r ∈ W, StrictRepresentation k (u j) r}
  have hfin : (bad f).Finite := (Finset.range X).finite_toSet.subset fun _ hj => Finset.mem_range.mpr hj.1
  have sub : bad g ⊆ (Finset.range J : Set ℕ) ∪ bad f := by
    rintro j ⟨hj,hfail⟩
    by_cases h : j<J
    · exact Or.inl (Finset.mem_range.mpr h)
    refine Or.inr ⟨hj,fun ⟨W,hW,hw⟩ => ?_⟩
    obtain ⟨hp,hd⟩ := hJ j (by omega)
    obtain ⟨V,hV,hv⟩ := manyStrict_of_dvd hp hd (show ManyStrict k (f j) W.card from ⟨W,le_rfl,hw⟩)
    exact hfail ⟨V,hW.trans (by exact_mod_cast hV),hv⟩
  have hcard := (Set.ncard_le_ncard sub ((Finset.range J).finite_toSet.union hfin)).trans
    (Set.ncard_union_le ..)
  rw [Set.ncard_coe_finset,Finset.card_range] at hcard
  have hc : ((bad g).ncard : ℝ) ≤ J + (bad f).ncard := by exact_mod_cast hcard
  change ((bad g).ncard:ℝ) ≤ _
  change ((bad f).ncard:ℝ) ≤ _ at hX
  have hsmall := mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α:=ℝ) J)
  nlinarith only [hc,hX,hsmall]

/-- A fixed positive-leading integer polynomial is positive at sufficiently
large natural arguments, also for a constant positive cofactor. -/
theorem eventually_pos_polynomial (P : Polynomial ℤ) (hp : 0<P.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0<P.eval (n:ℤ) := by
  by_cases hdeg : P.natDegree=0
  · have hc : 0<P.coeff 0 := by simpa [Polynomial.leadingCoeff,hdeg] using hp
    filter_upwards with n
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simpa
  let Q := P.map (Int.castRingHom ℝ)
  have hd : 0<Q.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; omega
  have hq : 0<Q.leadingCoeff := by
    dsimp [Q]; rw [Polynomial.leadingCoeff_map' Int.cast_injective]
    change (0:ℝ)<(P.leadingCoeff:ℝ)
    exact_mod_cast hp
  have ht := (Q.tendsto_atTop_of_leadingCoeff_nonneg
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd) hq.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ))] with n hn
  have he : Q.eval (n:ℝ) = ((P.eval (n:ℤ):ℤ):ℝ) := by simp [Q,Polynomial.eval_map]
  change 0<Q.eval (n:ℝ) at hn
  rw [he] at hn
  exact_mod_cast hn

/-- A polynomial factor with the logarithmic bound supplies that bound
for its product with any positive-leading integer polynomial. -/
theorem polynomial_factor_logRich (Q R : Polynomial ℤ) (k A M : ℕ) (H : ℝ)
    (hQ : 0<Q.leadingCoeff) (hR : 0<R.leadingCoeff) (hM : 0<M)
    (hf : LogRich k (fun j => (Q.eval ((A+M*j:ℕ):ℤ)).toNat) H) :
    LogRich k (fun j => ((Q*R).eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  apply logRich_of_eventual_multiples hf
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((eventually_pos_polynomial Q hQ).and
    (eventually_pos_polynomial R hR))
  filter_upwards [eventually_ge_atTop D] with j hj
  have hjx : j≤A+M*j := (Nat.le_mul_of_pos_left _ hM).trans (by omega)
  obtain ⟨hq,hr⟩ := hD (A+M*j) (hj.trans hjx)
  let x : ℤ := (A+M*j:ℕ)
  have hfac : ((Q*R).eval x).toNat = (Q.eval x).toNat*(R.eval x).toNat := by
    apply Int.ofNat_inj.mp
    rw [Polynomial.eval_mul,Int.toNat_of_nonneg (mul_pos hq hr).le,Nat.cast_mul,
      Int.toNat_of_nonneg hq.le,Int.toNat_of_nonneg hr.le]
  rw [hfac]
  exact ⟨Nat.mul_pos (Int.pos_iff_toNat_pos.mp hq) (Int.pos_iff_toNat_pos.mp hr),dvd_mul_right ..⟩

#print axioms polynomial_factor_logRich

/-- Bounds for all nonconstant factors of degree at most d extend to
nontrivial factorizations of total degree at most 2d+1. -/
theorem reducible_logRich_of_low_degree (Q R : Polynomial ℤ) (d k A M : ℕ) (H : ℝ)
    (hM : 0<M) (hQ : 0<Q.natDegree) (hR : 0<R.natDegree)
    (hdeg : (Q*R).natDegree≤2*d+1) (hp : 0<(Q*R).leadingCoeff)
    (hbase : ∀ P : Polynomial ℤ, 0<P.natDegree → P.natDegree≤d → 0<P.leadingCoeff →
      LogRich k (fun j => (P.eval ((A+M*j:ℕ):ℤ)).toNat) H) :
    LogRich k (fun j => ((Q*R).eval ((A+M*j:ℕ):ℤ)).toNat) H := by
  have hproof (U V : Polynomial ℤ) (hu : 0<U.leadingCoeff) (hv : 0<V.leadingCoeff)
      (hc : 0<U.natDegree) (hd : 0<V.natDegree) (ht : (U*V).natDegree≤2*d+1) :
      LogRich k (fun j => ((U*V).eval ((A+M*j:ℕ):ℤ)).toNat) H := by
    have hun : U ≠ 0 := by rintro rfl; simp at hu
    have hvn : V ≠ 0 := by rintro rfl; simp at hv
    rw [Polynomial.natDegree_mul hun hvn] at ht
    by_cases hlow : U.natDegree≤d
    · exact polynomial_factor_logRich U V k A M H hu hv hM
        (hbase U hc hlow hu)
    rw [mul_comm U V]
    exact polynomial_factor_logRich V U k A M H hv hu hM
      (hbase V hd (by omega) hv)
  rw [Polynomial.leadingCoeff_mul] at hp
  rcases (mul_pos_iff.mp hp) with h|h
  · exact hproof Q R h.1 h.2 hQ hR hdeg
  · simpa using hproof (-Q) (-R) (by simpa using h.1) (by simpa using h.2)
      (by simpa using hQ) (by simpa using hR) (by simpa using hdeg)

/-- A nontrivial factorization in total degree at most five always has
a linear or quadratic factor and therefore inherits the same bounds. -/
theorem reducible_degree_le_five_logRich (Q R : Polynomial ℤ) (k A M : ℕ)
    (hk : 0<k) (hM : 0<M) (hQ : 0<Q.natDegree) (hR : 0<R.natDegree)
    (hdeg : (Q*R).natDegree≤5) (hp : 0<(Q*R).leadingCoeff) (H : ℝ) (hH : 0<H) :
    LogRich k (fun j => ((Q*R).eval ((A+M*j:ℕ):ℤ)).toNat) H :=
  reducible_logRich_of_low_degree Q R 2 k A M H hM hQ hR hdeg hp
    (fun P hc hd hl => low_degree_polynomial_logRich P k A M hk hM hc hd hl H hH)

#print axioms reducible_degree_le_five_logRich

end ErdosStraus.BinomialShift
