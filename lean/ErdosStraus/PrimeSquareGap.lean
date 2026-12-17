import ErdosStraus.RatioClusterGeometry
import ErdosStraus.CompositeShiftFrontier
import ErdosStraus.SquareShiftObstruction
import ErdosStraus.PolynomialDensityExtension

namespace ErdosStraus.BinomialShift

theorem jacobi_one_of_prime_support (h m : ℕ) (hm : 0<m)
    (pr : ∀ q, q.Prime → q∣m → jacobiSym (q:ℤ) h=1) : jacobiSym (m:ℤ) h=1 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime q hq => exact pr q hq dvd_rfl
  | mul a b ha hb =>
    rw [Nat.cast_mul,jacobiSym.mul_left,
      ha (Nat.pos_of_mul_pos_right hm) (fun q hq hd => pr q hq (dvd_mul_of_dvd_left hd b)),
      hb (Nat.pos_of_mul_pos_left hm) (fun q hq hd => pr q hq (dvd_mul_of_dvd_right hd a)),one_mul]

private theorem jacobi_one_of_prime_dvd_square_shift {k p h T q : ℕ}
    (hk : 4∣k) (hs : p^2%8=1) (hpt : p.Coprime T) (he : k*T=p^2+h)
    (hq : q.Prime) (hqt : q∣T) : jacobiSym (q:ℤ) h=1 := by
  obtain ⟨v,hv⟩ := hk
  have he4 : 4*(v*T)=p^2+h := by simpa [hv,Nat.mul_assoc] using he
  have hmod : h%4=3 := by omega
  have hodd : Odd h := Nat.odd_iff.mpr (by omega)
  by_cases ht : q=2
  · subst q
    have hh8 : h%8=7 := by
      obtain ⟨w,hw⟩ := hqt
      have he8 : 8*(v*w)=p^2+h := by rw [← he4,hw]; ring
      omega
    change jacobiSym 2 h=1
    rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hh8,Nat.odd_iff.mp hodd]
  have hqo := hq.odd_of_ne_two ht
  have hc : (p:ℤ)^2 ≡ -(h:ℤ) [ZMOD (q:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hd : q∣p^2+h := he ▸ dvd_mul_of_dvd_right hqt k
    have hd' : (q:ℤ)∣((p^2+h:ℕ):ℤ) := by exact_mod_cast hd
    convert dvd_neg.mpr hd' using 1
    push_cast
    ring
  have hg : (p:ℤ).gcd q=1 := hpt.coprime_dvd_right hqt
  have hj : jacobiSym (-(h:ℤ)) q=1 := (jacobiSym.mod_left' hc).symm.trans (jacobiSym.sq_one' hg)
  rw [jacobiSym.neg _ hqo] at hj
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo) with hq1 | hq3
  · simpa [ZMod.χ₄_nat_one_mod_four hq1,jacobiSym.quadratic_reciprocity_one_mod_four' hodd hq1] using hj
  · simpa [ZMod.χ₄_nat_three_mod_four hq3,jacobiSym.quadratic_reciprocity_three_mod_four hmod hq3] using hj

/-- If p is one modulo the positive gap h and modulo eight, the
candidate first term T cannot be completed, even without restrictions
on the divisibility or relative sizes of the other two denominators. -/
theorem no_first_term_on_prime_square_of_four_dvd {k p h T : ℕ} (hk : 4∣k) (hp : p.Prime)
    (hp8 : p ≡ 1 [MOD 8]) (hres : p ≡ 1 [MOD h]) (hsmall : h<p)
    (he : k*T=p^2+h) : ¬CompositeShift.WithFirst k (p^2) T := by
  have hs : p^2%8=1 := by simpa [Nat.ModEq] using hp8.pow 2
  obtain ⟨v,hv⟩ := hk
  have he4 : 4*(v*T)=p^2+h := by simpa [hv,Nat.mul_assoc] using he
  have hmod : h%4=3 := by omega
  have hpos : 0<h := by omega
  have hodd : Odd h := Nat.odd_iff.mpr (by omega)
  have hT : 0<T := by by_contra! h; simp [show T=0 by omega] at he; omega
  have hpc : p.Coprime h := hp.coprime_iff_not_dvd.mpr (fun hv => hsmall.not_ge (Nat.le_of_dvd hpos hv))
  have htc : T.Coprime h := (Nat.coprime_add_self_left.mpr (hpc.pow_left 2)).coprime_dvd_left
    (show T∣p^2+h by rw [←he]; exact dvd_mul_left ..)
  have hpt : p.Coprime T := hp.coprime_iff_not_dvd.mpr (by
    intro hv
    have hd : p∣p^2+h := by rw [←he]; exact dvd_mul_of_dvd_right hv k
    exact (hp.coprime_iff_not_dvd.mp hpc) ((Nat.dvd_add_right (dvd_pow_self p (by decide : 2≠0))).mp hd))
  let N := p^2*T
  have hN : 0<N := Nat.mul_pos (pow_pos hp.pos _) hT
  have hNc : N.Coprime h := Nat.coprime_mul_iff_left.mpr ⟨hpc.pow_left 2,htc⟩
  have pr (q : ℕ) (hq : q.Prime) (hd : q∣N) : jacobiSym (q:ℤ) h=1 := by
    rcases hq.dvd_mul.mp hd with hqp | hqt
    · have heqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
      subst q
      have hc : (p:ℤ) ≡ 1 [ZMOD (h:ℤ)] := by exact_mod_cast hres
      rw [jacobiSym.mod_left' hc,jacobiSym.one_left]
    · exact jacobi_one_of_prime_dvd_square_shift ⟨v,hv⟩ hs hpt he hq hqt
  have hfrac : (k:ℚ)/(p^2:ℕ)=1/(T:ℚ)+(h:ℚ)/N := by
    have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have htq : (T:ℚ)≠0 := by positivity
    have heq : (k:ℚ)*T=p^2+h := by exact_mod_cast he
    dsimp [N]; push_cast; field_simp; linarith only [heq]
  intro hf
  obtain ⟨e,hediv,hemod⟩ := (CompositeShift.binary_iff_divisor hpos hN hNc).mp
    ((CompositeShift.withFirst_iff_binary hfrac).mp hf)
  have hepos := Nat.pos_of_dvd_of_pos hediv (pow_pos hN 2)
  have hegood := jacobi_one_of_prime_support h e hepos
    (fun q hq hd => pr q hq (hq.dvd_of_dvd_pow (hd.trans hediv)))
  have hec : (e:ℤ) ≡ -(N:ℤ) [ZMOD (h:ℤ)] := (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using hemod)
  rw [jacobiSym.mod_left' hec,jacobiSym.neg _ hodd,ZMod.χ₄_nat_three_mod_four hmod,
    jacobi_one_of_prime_support h N hN pr] at hegood
  norm_num at hegood

/-- Classical numerator-four instance of the pointwise obstruction. -/
theorem no_first_term_on_prime_square {p h T : ℕ} (hp : p.Prime)
    (hp8 : p ≡ 1 [MOD 8]) (hres : p ≡ 1 [MOD h]) (hsmall : h<p)
    (he : 4*T=p^2+h) : ¬CompositeShift.WithFirst 4 (p^2) T :=
  no_first_term_on_prime_square_of_four_dvd (dvd_refl _) hp hp8 hres hsmall he

/-- Every prime in the indicated progression beyond B excludes every
positive first term in the entire gap window, for all numerators divisible by four. -/
theorem prime_square_gap_of_progression {k p B T : ℕ} (hk : 4∣k) (hp : p.Prime)
    (hlarge : B<p) (hcon : p ≡ 1 [MOD 8*B.factorial]) (hTpos : 0<T)
    (hf : CompositeShift.WithFirst k (p^2) T) : p^2+B<k*T := by
  have hlow : p^2<k*T := by
    obtain ⟨ds,hlen,hds,hfrac⟩ := hf
    obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp hlen
    have hy := hds y (by simp)
    have hz := hds z (by simp)
    have hval : (1:ℚ)/T < (k:ℚ)/(p^2:ℕ) := by
      simp only [unitSum_cons,unitSum_nil,add_zero] at hfrac
      rw [hfrac]
      have : (0:ℚ)<1/y+1/z := by positivity
      linarith
    have hh := (div_lt_div_iff₀ (by positivity : (0:ℚ)<T)
      (by exact_mod_cast (pow_pos hp.pos 2))).mp hval
    rw [one_mul] at hh
    exact_mod_cast hh
  by_contra! hbound
  let h := k*T-p^2
  have hh : k*T=p^2+h := by dsimp [h]; omega
  have hpos : 0<h := by omega
  have hcap : h≤B := by omega
  have hd : h∣8*B.factorial := (Nat.dvd_factorial hpos hcap).trans (dvd_mul_left ..)
  exact no_first_term_on_prime_square_of_four_dvd hk hp (hcon.of_dvd (dvd_mul_right ..)) (hcon.of_dvd hd)
    (hcap.trans_lt hlarge) hh hf

/-- For every fixed first-denominator gap bound, there are arbitrarily
large prime squares admitting a growing number of strict triples for all
k ≤ K, while every triple for every numerator divisible by four has larger gap. -/
theorem simultaneous_prime_squares_escape_every_gap (K : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ B A : ℕ, ∃ p : ℕ, p.Prime ∧ A<p ∧
      (∀ k, 0<k → k≤K → ∃ W : Finset (ℕ × ℕ × ℕ), (Real.log p)^ε≤(W.card:ℝ) ∧
        ∀ r∈W, StrictRepresentation k (p^2) r) ∧
      ∀ k, 4∣k → ∀ T : ℕ, 0<T → CompositeShift.WithFirst k (p^2) T → p^2+B<k*T := by
  obtain ⟨G,e,he,hpr⟩ := prime_ratio_clusters K
  refine ⟨e,he,?_⟩
  intro B A
  let Q := 8*B.factorial
  have hQ : 1<Q := by dsimp [Q]; have := Nat.factorial_pos B; omega
  obtain ⟨p,hp,hlarge,hr,hw⟩ := hpr Q 1 (max A B) (by omega) hQ (Nat.coprime_one_left _)
  have hcon : p ≡ 1 [MOD Q] := hr.trans (Nat.mod_eq_of_lt hQ).symm
  refine ⟨p,hp,(le_max_left ..).trans_lt hlarge,?_,?_⟩
  · intro k hk hkK
    obtain ⟨W,hW,hrep⟩ := (hw k hk hkK).strict
    obtain ⟨V,hV,hv⟩ := manyStrict_of_dvd (k:=k) (pow_pos hp.pos 2) (dvd_pow_self p (by decide : 2≠0))
      (show ManyStrict k p W.card from ⟨W,le_rfl,hrep⟩)
    exact ⟨V,hW.trans (by exact_mod_cast hV),hv⟩
  exact fun k hk T hTpos hf => prime_square_gap_of_progression hk hp
    ((le_max_right ..).trans_lt hlarge) hcon hTpos hf

/-- Numerator four alone already has unbounded first-denominator excess on
solvable prime squares, with one multiplicity exponent for every gap bound. -/
theorem solvable_prime_squares_escape_every_gap :
    ∃ ε : ℝ, 0<ε ∧ ∀ B A : ℕ, ∃ p : ℕ, p.Prime ∧ A<p ∧
      (∃ W : Finset (ℕ × ℕ × ℕ), (Real.log p)^ε≤(W.card:ℝ) ∧
        ∀ r∈W, StrictRepresentation 4 (p^2) r) ∧
      ∀ T : ℕ, 0<T → CompositeShift.WithFirst 4 (p^2) T → p^2+B<4*T := by
  obtain ⟨e,he,h⟩ := simultaneous_prime_squares_escape_every_gap 4
  refine ⟨e,he,?_⟩
  intro B A
  obtain ⟨p,hp,hA,hm,hgap⟩ := h B A
  exact ⟨p,hp,hA,hm 4 (by decide) le_rfl,hgap 4 (dvd_refl _)⟩

/-- For every positive multiplicity threshold, all odd indices coprime
to B! exclude bounded-gap ratio clusters for numerators divisible by four. -/
theorem no_ratio_cluster_on_coprime_squares {k x B : ℕ} {t : ℝ}
    (hk : 4∣k) (hcop : x.Coprime (2*B.factorial)) (ht : 0<t) :
    ¬HasRatioCluster k (x^2) B t := by
  intro ⟨T,hlo,hhi,D,hcard,hD⟩
  have hodd := (hcop.coprime_dvd_right (dvd_mul_right ..)).odd_of_right
  have hx : 0<x := by have := Nat.odd_iff.mp hodd; omega
  have hs : x^2%8=1 := by
    let r := x%8
    have hr : r<8 := Nat.mod_lt _ (by decide)
    have hpar : r%2=1 := by
      dsimp [r]; rw [Nat.mod_mod_of_dvd _ (by decide : 2∣8)]; exact Nat.odd_iff.mp hodd
    have hh : x^2 ≡ r^2 [MOD 8] := (Nat.mod_modEq _ _).symm.pow 2
    change x^2%8=r^2%8 at hh
    rw [hh]
    interval_cases r <;> norm_num at *
  let h := k*T-x^2
  have he : k*T=x^2+h := by dsimp [h]; omega
  have hpos : 0<h := by omega
  have hb : h≤B := by omega
  have he4 : 4∣x^2+h := he ▸ hk.trans (dvd_mul_right ..)
  have hm : h%4=3 := by omega
  have ho : Odd h := Nat.odd_iff.mpr (by omega)
  have hc : x.Coprime h := hcop.coprime_dvd_right ((Nat.dvd_factorial hpos hb).trans (dvd_mul_left ..))
  have htc : T.Coprime h := (Nat.coprime_add_self_left.mpr (hc.pow_left 2)).coprime_dvd_left
    (he ▸ dvd_mul_left ..)
  have hxt : x.Coprime T := by
    have ha : x.Coprime (x^2+h) := by
      rw [Nat.add_comm,pow_two,Nat.coprime_add_mul_left_right]; exact hc
    exact ha.coprime_dvd_right (he ▸ dvd_mul_left ..)
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by exact_mod_cast ht.trans_le hcard)
  obtain ⟨hdp,_,hdt,y,hy⟩ := hD d hd
  have hi := (ratio_cluster_size_identity (pow_pos hx 2) he hdp hy).1
  have hdvd : h∣d+1 := ((hc.pow_left 2).mul_left htc).symm.dvd_of_dvd_mul_left
    (hi ▸ dvd_mul_of_dvd_left (dvd_mul_right ..) d)
  have hj := jacobi_one_of_prime_support h d (by omega)
    (fun q hq hdq => jacobi_one_of_prime_dvd_square_shift hk hs hxt he hq (hdq.trans hdt))
  have hh : (d:ℤ) ≡ -1 [ZMOD (h:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have hdi : (h:ℤ)∣((d+1:ℕ):ℤ) := by exact_mod_cast hdvd
    convert dvd_neg.mpr hdi using 1
    push_cast
    ring
  rw [jacobiSym.mod_left' hh,jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four hm] at hj
  norm_num at hj

/-- The structured quantitative conclusion for nondegenerate quadratics
fails for pure squares for every positive saving in the exceptional set. -/
theorem squares_not_logRatioRich_of_pos {k : ℕ} {H : ℝ} (hk : 4∣k) (hH : 0<H) :
    ¬LogRatioRich k (fun j => j^2) H := by
  classical
  rintro ⟨B,e,he,C,hC,hbound⟩
  let Q := 2*B.factorial
  have hQ : 1<Q := by dsimp [Q]; have := Nat.factorial_pos B; omega
  have hQr : 0<(Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  have hlim : Filter.Tendsto (fun X:ℕ => C*(Real.log X)^(-H)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul ((tendsto_rpow_neg_atTop hH).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (hbound.and (hlim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(Q:ℝ)))))
  let L := N+2
  let X := Q*L
  have hL : N<L := by dsimp [L]; omega
  have hX : L≤X := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨hcard,hsmall⟩ := hN X (hL.le.trans hX)
  let E : Set ℕ := {j | j<X ∧ ¬HasRatioCluster k (j^2) B ((Real.log X)^e)}
  let S := (Finset.range L).image (fun i => 1+Q*i)
  have hS : S.card=L := by
    rw [Finset.card_image_of_injective _ (by
      intro i j heq; dsimp at heq; exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel heq)),
      Finset.card_range]
  have hsub : (S : Set ℕ)⊆E := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hiL := Finset.mem_range.mp hi
    constructor
    · calc
        1+Q*i < Q+Q*i := Nat.add_lt_add_right hQ _
        _ = Q*(i+1) := by ring
        _ ≤ X := Nat.mul_le_mul_left _ hiL
    · have hc : (1+Q*i).Coprime Q := by rw [Nat.coprime_add_mul_left_left]; exact Nat.coprime_one_left _
      exact no_ratio_cluster_on_coprime_squares hk hc (Real.rpow_pos_of_pos
        (Real.log_pos (by exact_mod_cast (by dsimp [L] at hX; omega : 1<X))) _)
  have hl : L≤E.ncard := by
    simpa only [Set.ncard_coe_finset,hS] using Set.ncard_le_ncard hsub
      ((Finset.range X).finite_toSet.subset fun j hj => Finset.mem_range.mpr hj.1)
  have hc : (L:ℝ)≤C*X*(Real.log X)^(-H) := (Nat.cast_le.mpr hl).trans hcard
  have ht : C*(Real.log X)^(-H)<1/(Q:ℝ) := hsmall
  have hXpos : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hcontr := mul_lt_mul_of_pos_right ht hXpos
  have hdiv : (1/(Q:ℝ))*(X:ℝ)=L := by dsimp [X]; push_cast; field_simp
  rw [hdiv] at hcontr
  linarith only [hc,hcontr]

theorem squares_not_logRatioRich {k : ℕ} (hk : 4∣k) :
    ¬LogRatioRich k (fun j => j^2) 2 :=
  squares_not_logRatioRich_of_pos hk (by norm_num)

#print axioms no_ratio_cluster_on_coprime_squares
#print axioms squares_not_logRatioRich_of_pos
#print axioms squares_not_logRatioRich
#print axioms no_first_term_on_prime_square_of_four_dvd
#print axioms simultaneous_prime_squares_escape_every_gap
#print axioms no_first_term_on_prime_square
#print axioms solvable_prime_squares_escape_every_gap

end ErdosStraus.BinomialShift
