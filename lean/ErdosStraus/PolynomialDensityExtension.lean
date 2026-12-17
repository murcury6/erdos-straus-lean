import ErdosStraus.OddPolynomialDensity
import ErdosStraus.ProgressionDensity

namespace ErdosStraus.BinomialShift

open QuadraticDensity

/-- At least H distinct triples in strictly increasing order. -/
def ManyStrict (k n H : ℕ) : Prop :=
  ∃ R : Finset (ℕ × ℕ × ℕ), H ≤ R.card ∧ ∀ z ∈ R, StrictRepresentation k n z

/-- Multiplying each of the three denominators by the cofactor gives an
injection from the triples for k/n to those for k/(dn). -/
theorem manyStrict_of_dvd {k n m H : ℕ} (hm : 0<m)
    (hd : n ∣ m) (h : ManyStrict k n H) : ManyStrict k m H := by
  obtain ⟨d,rfl⟩ := hd
  have hp : 0<d := Nat.pos_of_mul_pos_left hm
  let e : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    ⟨fun z => (d*z.1,d*z.2.1,d*z.2.2), by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ he
      simpa [Prod.mk.injEq,hp.ne'] using he⟩
  obtain ⟨F,hF,hrep⟩ := h
  refine ⟨F.map e,by simpa using hF,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hw₁,hw₂,hw₃,hwe⟩ := hrep w hw
  refine ⟨Nat.mul_pos hp hw₁,Nat.mul_lt_mul_of_pos_left hw₂ hp,
    Nat.mul_lt_mul_of_pos_left hw₃ hp,?_⟩
  change (k:ℚ)/(n*d:ℕ) = unitSum ([w.1,w.2.1,w.2.2].map (d*·))
  rw [unitSum_scale,← hwe,Nat.cast_mul]
  ring

private theorem density_inter {P Q : ℕ → Prop} (p : DensityOne P) (q : DensityOne Q) :
    DensityOne (fun j => P j ∧ Q j) := by
  intro ε hε
  simpa only [add_halves] using (p (ε/2) (half_pos hε)).inter (q (ε/2) (half_pos hε))

/-- Removing finitely many initial indices preserves density one. -/
theorem density_one_of_shift {P : ℕ → Prop} (D : ℕ) (h : DensityOne (fun j => P (D+j))) :
    DensityOne P := by
  classical
  intro ε hε
  obtain ⟨C,hC⟩ := h (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := exists_nat_ge ((D:ℝ)/(ε/2))
  refine ⟨max C N,fun X hX => ?_⟩
  let bad (j : ℕ) := ¬ P (D+j)
  have sub : ((Finset.range X).filter (fun j => ¬ P j)) ⊆
      Finset.range D ∪ (((Finset.range X).filter bad).image (D+·)) := by
    intro j hj
    obtain ⟨hXj,hj⟩ := Finset.mem_filter.mp hj
    by_cases hd : j<D
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hd)
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    have he : D+(j-D)=j := by omega
    exact ⟨j-D,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.sub_le ..).trans_lt (Finset.mem_range.mp hXj)),by simpa [bad,he] using hj⟩,he⟩
  have hc : countWhere (fun j => ¬ P j) X ≤ D + countWhere bad X := by
    rw [countWhere_eq,countWhere_eq]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by
      rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _))
  have hD : (D:ℝ) ≤ ε/2*X := by
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos hε)).mp (hN.trans (by exact_mod_cast (le_max_right C N).trans hX))
  calc
    _ ≤ (D:ℝ) + countWhere bad X := by exact_mod_cast hc
    _ ≤ ε/2*X + ε/2*X := add_le_add hD (hC X ((le_max_left C N).trans hX))
    _ = _ := by ring

private theorem linear_factor_density (k A M L : ℕ) (hk : 0<k) (hM : 0<M) :
    DensityOne (fun j => ManyStrict k (A+M*j) (2^L)) := by
  simpa [ManyStrict] using odd_integer_polynomial_density_one_strict_triples
    (Polynomial.X : Polynomial ℤ) k A M L hk hM (by simp) (by simp)

/-- Choose a negative evaluation whose absolute value is coprime to the
auxiliary shift prime, while fixing that prime modulo the numerator. -/
theorem negative_coprime_shift (P : Polynomial ℤ) (k r t B : ℕ)
    (hk : 0<k) (hr : 0<r) (ht : 0<t) (h0 : P.eval 0 ≠ 0)
    (hB : ∀ x ≥ B, 0 < P.eval (x:ℤ) ∧ P.eval (-(x:ℤ)) < 0) :
    ∃ ℓ c : ℕ, ℓ.Prime ∧ ℓ≡1 [MOD 4*k] ∧ 0<c ∧ ℓ.Coprime (8*r*t*c) ∧
      P.eval (-(t*ℓ:ℕ):ℤ) = -(c:ℤ) := by
  obtain ⟨ℓ,hℓ,hbig,hclass⟩ := Nat.exists_prime_gt_modEq_one
    (max (max B (P.eval 0).natAbs) (8*r*t)) (by positivity : 4*k≠0)
  have hbt := (le_max_right ..).trans_lt hbig
  have hbℓ := (le_max_left B _).trans ((le_max_left ..).trans hbig.le)
  have hconst := (le_max_right B _).trans_lt ((le_max_left ..).trans_lt hbig)
  have hneg := (hB (t*ℓ) (hbℓ.trans (Nat.le_mul_of_pos_left _ ht))).2
  let c := (-(P.eval (-(t*ℓ:ℕ):ℤ))).toNat
  have hc : 0<c := Int.pos_iff_toNat_pos.mp (neg_pos.mpr hneg)
  have hce' : (c:ℤ) = -P.eval (-(t*ℓ:ℕ):ℤ) := Int.toNat_of_nonneg (neg_nonneg.mpr hneg.le)
  have hce : P.eval (-(t*ℓ:ℕ):ℤ) = -(c:ℤ) := by rw [hce',neg_neg]
  have hco : ℓ.Coprime (8*r*t*c) := by
    rw [hℓ.coprime_iff_not_dvd]
    intro hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact (not_le_of_gt hbt) (Nat.le_of_dvd (by positivity) h)
    · have hℤ : (ℓ:ℤ) ∣ P.eval (-(t*ℓ:ℕ):ℤ) := by rw [hce]; exact dvd_neg.mpr (by exact_mod_cast h)
      have dif := Polynomial.sub_dvd_eval_sub (-(t*ℓ:ℕ):ℤ) 0 P
      rw [sub_zero] at dif
      have hd₁ : (ℓ:ℤ) ∣ P.eval (-(t*ℓ:ℕ):ℤ) - P.eval 0 :=
        (dvd_neg.mpr (by exact_mod_cast (dvd_mul_left ℓ t))).trans dif
      have hd₀ := (dvd_sub_right hℤ).mp hd₁
      have hnat : ℓ ∣ (P.eval 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd₀
      exact (not_le_of_gt hconst) (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) hnat)
  exact ⟨ℓ,c,hℓ,hclass,hc,hco,hce⟩

/-- A fixed r-th power substitution into any odd-degree integer polynomial
preserves unbounded strict ternary multiplicity in density. The argument
uses only primes in arithmetic progressions and quadratic reciprocity. -/
theorem odd_polynomial_on_powers_density (P : Polynomial ℤ) (k r A M L : ℕ)
    (hk : 0<k) (hr : 0<r) (hM : 0<M) (hodd : Odd P.natDegree) (hl : 0<P.leadingCoeff) :
    DensityOne (fun j => ManyStrict k (P.eval (((A+M*j:ℕ):ℤ)^r)).toNat (2^L)) := by
  obtain ⟨B,hB⟩ := odd_polynomial_signs P hodd hl
  have hlarge : DensityOne (fun j => 0<A+M*j ∧ B ≤ (A+M*j)^r) := by
    apply density_one_eventually (b:=B+1)
    intro j hj
    have hx : j≤A+M*j := le_trans (Nat.le_mul_of_pos_left _ hM) (by omega)
    have hpow := Nat.le_self_pow hr.ne' (A+M*j)
    omega
  by_cases h0 : P.eval 0 = 0
  · apply (density_inter hlarge (linear_factor_density k A M L hk hM)).mono
    rintro j ⟨⟨hpos,hbig⟩,hrep⟩
    let x := A+M*j
    have hn : 0<P.eval ((x:ℤ)^r) := by exact_mod_cast (hB (x^r) hbig).1
    apply manyStrict_of_dvd (Int.pos_iff_toNat_pos.mp hn) _ hrep
    have hd := Polynomial.sub_dvd_eval_sub ((x:ℤ)^r) 0 P
    rw [h0,sub_zero,sub_zero] at hd
    have hd' : (x:ℤ) ∣ ((P.eval ((x:ℤ)^r)).toNat:ℤ) := by
      rw [Int.toNat_of_nonneg hn.le]
      exact (dvd_pow_self _ hr.ne').trans hd
    exact_mod_cast hd'
  let good (j : ℕ) := ManyStrict k (P.eval (((A+M*j:ℕ):ℤ)^r)).toNat (2^L)
  have each (i : ℕ) (_ : i ∈ Finset.range k) : DensityOne (fun j => (A+M*j) ≡ i [MOD k] → good j) := by
    let t := k-(i^r%k)
    have hrem := Nat.mod_lt (i^r) hk
    have ht : 0<t := by dsimp [t]; omega
    obtain ⟨ℓ,c,hℓ,hclass,hc,hco,hce⟩ := negative_coprime_shift P k r t B hk hr ht h0 hB
    have hits := density_one_power_root_hits r t ℓ c A M (L+1) (max k (2*c)) hr ht hℓ
      (hclass.of_mul_right k) hc hco hM
    apply (density_inter hlarge hits).mono
    rintro j ⟨⟨_,hlargej⟩,S,hS,hq⟩ hx
    let x := A+M*j
    let n := (P.eval ((x:ℤ)^r)).toNat
    have hn₀ : 0<P.eval ((x:ℤ)^r) := by exact_mod_cast (hB (x^r) hlargej).1
    have hn : 0<n := by dsimp [n]; omega
    have hne : P.eval ((x:ℤ)^r) = (n:ℤ) := by dsimp [n]; omega
    have hf : x^r+t*ℓ ∣ n+c := by
      have h := Polynomial.sub_dvd_eval_sub ((x:ℤ)^r) (-(t*ℓ:ℕ):ℤ) P
      rw [hce,hne,sub_neg_eq_add,sub_neg_eq_add] at h
      exact_mod_cast h
    have hx' : x^r ≡ i^r%k [MOD k] := (hx.pow r).trans (Nat.mod_modEq ..).symm
    have ht' : t*ℓ ≡ t [MOD k] := by simpa using (hclass.of_mul_left 4).mul_left t
    have hkd : k ∣ x^r+t*ℓ := by
      have h := hx'.add ht'
      rw [show i^r%k+t=k by dsimp [t]; omega] at h
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)))
    apply strict_triples_of_divisor_hits hk hn (hkd.trans hf) hS
    intro q h
    obtain ⟨hp,hb,hd,hxq⟩ := hq q h
    exact ⟨hp,hb,hd,hxq.trans hf⟩
  apply (DensityOne.finset_forall (Finset.range k) each).mono
  intro j hj
  exact hj ((A+M*j)%k) (Finset.mem_range.mpr (Nat.mod_lt _ hk)) (Nat.mod_modEq ..).symm

theorem scale_toNat (s : ℕ) (z : ℤ) : ((s:ℤ)*z).toNat = s*z.toNat := by
  by_cases h : 0≤z
  · apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) h),Nat.cast_mul,
      Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (by omega)),
      Int.toNat_of_nonpos (by omega : z≤0),Nat.mul_zero]

theorem manyStrict_cancel (s k n H : ℕ) (hs : 0<s) :
    ManyStrict (s*k) (s*n) H ↔ ManyStrict k n H := by
  have he : ((s*k:ℕ):ℚ)/(s*n:ℕ) = (k:ℚ)/n := by
    push_cast; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hs.ne')
  simp only [ManyStrict,StrictRepresentation,he]

/-- An affine change of the powered parameter and a constant rational
normalization preserve the density conclusion, including negative offsets. -/
theorem polynomial_density_of_power_identity (P F : Polynomial ℤ) (k r s u A M L : ℕ) (v : ℤ)
    (hk : 0<k) (hr : 0<r) (hs : 0<s) (hu : 0<u) (hM : 0<M)
    (hodd : Odd F.natDegree) (hl : 0<F.leadingCoeff)
    (hident : ∀ x : ℤ, (s:ℤ)*P.eval x = F.eval (((u:ℤ)*x+v)^r)) :
    DensityOne (fun j => ManyStrict k (P.eval ((A+M*j:ℕ):ℤ)).toNat (2^L)) := by
  let D := v.natAbs+1
  let U := (u:ℤ)*((A+M*D:ℕ):ℤ)+v
  have hD : D ≤ u*(A+M*D) := (Nat.le_mul_of_pos_left D hM).trans
    ((Nat.le_add_left (M*D) A).trans (Nat.le_mul_of_pos_left _ hu))
  have hU : 0≤U := by
    have hx : (D:ℤ)≤(u:ℤ)*((A+M*D:ℕ):ℤ) := by exact_mod_cast hD
    dsimp [U,D] at *
    omega
  apply density_one_of_shift D
  apply (odd_polynomial_on_powers_density F (s*k) r U.toNat (u*M) L
    (Nat.mul_pos hs hk) hr (Nat.mul_pos hu hM) hodd hl).mono
  intro j hj
  let x := A+M*(D+j)
  have he : ((U.toNat+(u*M)*j:ℕ):ℤ) = (u:ℤ)*(x:ℤ)+v := by
    push_cast; rw [Int.toNat_of_nonneg hU]
    dsimp [x,U]; ring
  rw [he,← hident,scale_toNat] at hj
  exact (manyStrict_cancel s k _ _ hs).mp hj

/-- All integral quadratics, regardless of discriminant, have arbitrarily
many strictly ordered ternary representations in density on every input
progression. Completing the square reduces to a linear polynomial of y². -/
theorem quadratic_integer_polynomial_density_one (P : Polynomial ℤ) (k A M L : ℕ)
    (hk : 0<k) (hM : 0<M) (hdeg : P.natDegree=2) (hl : 0<P.leadingCoeff) :
    DensityOne (fun j => ManyStrict k (P.eval ((A+M*j:ℕ):ℤ)).toNat (2^L)) := by
  let a := (P.coeff 2).toNat
  let b := P.coeff 1
  let c := P.coeff 0
  have ha : 0<P.coeff 2 := by simpa [Polynomial.leadingCoeff,hdeg] using hl
  have he : (a:ℤ) = P.coeff 2 := Int.toNat_of_nonneg ha.le
  have hap : 0<a := by dsimp [a]; omega
  let F : Polynomial ℤ := Polynomial.X + Polynomial.C (4*(a:ℤ)*c-b^2)
  have hd : F.natDegree = 1 := Polynomial.natDegree_X_add_C _
  apply polynomial_density_of_power_identity P F k 2 (4*a) (2*a) A M L b hk (by decide)
    (by positivity) (by positivity) hM (by simp [hd])
    (by simpa only [F,Polynomial.leadingCoeff_X_add_C] using (show (0:ℤ)<1 by decide))
  intro x
  rw [Polynomial.eval_eq_sum_range' (n:=3) (p:=P) (by omega)]
  simp [F,Finset.sum_range_succ,b,c,he]
  ring

#print axioms odd_polynomial_on_powers_density
#print axioms polynomial_density_of_power_identity
#print axioms quadratic_integer_polynomial_density_one

end ErdosStraus.BinomialShift
