import ErdosStraus.ShiftedPrimeFactors
import ErdosStraus.FourPrimeDivisorFibers

namespace ErdosStraus.FourPrimeTypeIDensity

open Finset Filter SieveCutoff PrimeHarmonic PrimeGapSieve

def marked (p h M a B : ℕ) : Finset ℕ :=
  (p+h).primeFactors.filter (fun q => B<q ∧ q%M=a)

private def candidates (B Z : ℕ) := (range (Z+1)).filter (fun q => q.Prime ∧ B<q)
private def roots (h M a q : ℕ) : Finset ℕ := if q%M=a then {0,q-h} else {0}

private theorem roots_card {h M a q : ℕ} (hbig : h<q) :
    (roots h M a q).card = 1+(if q%M=a then 1 else 0) := by
  have hne : (0:ℕ)≠q-h := by omega
  by_cases hc : q%M=a <;> simp [roots,hc,hne]

private def classMarks (h M a B : ℕ) (hh : 0<h) (hB : h≤B) : PrimeMarks where
  primes := candidates B
  residues := roots h M a
  count p := (marked p h M a B).card
  prime := fun _ _ hq => (mem_filter.mp hq).2.1
  bound := fun _ => filter_subset ..
  reduced := by
    intro Z q hq t ht
    have hbig := (mem_filter.mp hq).2.2
    simp only [roots] at ht
    split at ht <;> simp_all <;> omega
  size := by
    intro Z q hq
    rw [roots_card (hB.trans_lt (mem_filter.mp hq).2.2)]
    split <;> decide
  count_prime := by
    classical
    intro Z p hp s hs
    have sub : (s.filter (fun q => p%q ∈ roots h M a q)) ⊆ insert p (marked p h M a B) := by
      intro q hq
      obtain ⟨hq,hr⟩ := mem_filter.mp hq
      obtain ⟨_,hprime,hbig⟩ := mem_filter.mp (hs hq)
      by_cases hz : p%q=0
      · exact mem_insert.mpr (Or.inl
          (((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)).resolve_left hprime.ne_one))
      · by_cases ha : q%M=a
        · have he : p%q=q-h := by simpa [roots,ha,hz] using hr
          have hd : q∣p+h := Nat.dvd_of_mod_eq_zero (by
            rw [Nat.add_mod,he,Nat.mod_eq_of_lt (hB.trans_lt hbig),
              Nat.sub_add_cancel (hB.trans hbig.le),Nat.mod_self])
          exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
            ⟨hprime,hd,by omega⟩,hbig,ha⟩)
        · simp [roots,ha,hz] at hr
    exact (card_le_card sub).trans (card_insert_le ..)

private theorem mass_identity {h M a B : ℕ} (hh : 0<h) (hB : h≤B) (Z : ℕ) :
    (∑ q∈(classMarks h M a B hh hB).primes Z,
      ((classMarks h M a B hh hB).residues q).card/(q:ℝ)) =
        (∑ q∈candidates B Z,(q:ℝ)⁻¹) + classReciprocal M a B Z := by
  change (∑ q∈candidates B Z,(roots h M a q).card/(q:ℝ))=_
  unfold candidates classReciprocal
  rw [sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  by_cases hq : q.Prime ∧ B<q
  · obtain ⟨hp,hn⟩ := hq
    rw [if_pos ⟨hp,hn⟩,if_pos ⟨hp,hn⟩,roots_card (hB.trans_lt hn)]
    by_cases he : q%M=a <;> simp [hp,hn,he,one_div]
    ring
  · have hn : ¬(q.Prime ∧ B<q ∧ q%M=a) := fun he => hq ⟨he.1,he.2.1⟩
    simp [hq,hn]

/-- For every fixed positive shift and reduced class modulo an independent
modulus, almost every prime p supplies many prime factors in that class.
A fixed initial segment of small factors can be discarded. -/
theorem few_shifted_factors_in_class (h M a B : ℕ) (hh : 0<h) (hB : h≤B)
    (hM : 0<M) (ha : a<M) (hu : a.Coprime M) (δ : ℝ)
    (hδ : 0<δ) (hsmall : δ<1/(32*(M.totient:ℝ))) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧
        ((marked p h M a B).card:ℝ)≤c*logLog X} : ℝ) ≤
        3*X*(Real.log X)^(-(1+δ)) := by
  let γ : ℝ := 1/(32*(M.totient:ℝ))
  let μ := 1+(δ+γ)/2
  have hd : δ<γ := hsmall
  obtain ⟨C,hC⟩ := rational_prime_lower_above B
  have hε : 0<(γ-δ)/2 := by linarith
  apply exceptions_of_prime_marks (classMarks h M a B hh hB) (μ:=μ) (H:=1+δ)
    (by positivity) (by dsimp [μ]; linarith)
  filter_upwards [hC,eventually_classReciprocal_totient M a B hM ha hu,
      logLog_tendsto.eventually_ge_atTop (C/((γ-δ)/2))] with Z hr hs hlarge
  rw [mass_identity]
  have hcost := (div_le_iff₀ hε).mp hlarge
  change logLog Z-C≤∑ q∈candidates B Z,(q:ℝ)⁻¹ at hr
  have hclass : γ*logLog Z≤classReciprocal M a B Z := by
    simpa [γ,div_eq_mul_inv,mul_comm] using hs
  dsimp only [μ]
  nlinarith only [hcost,hr,hclass]

/-- The actual first and second denominators identify a strict Type I
solution with prescribed x and p dividing exactly the largest denominator. -/
def IsTypeI (k p x y z : ℕ) : Prop :=
  x<y ∧ y<z ∧ ¬p∣y ∧ p∣z ∧ (k:ℚ)/p = 1/x + 1/y + 1/z

def ManyTypeI (k p x : ℕ) (t : ℝ) : Prop :=
  ∃ Y : Finset ℕ, t≤Y.card ∧ ∀ y∈Y, ∃ z, IsTypeI k p x y z

/-- The twisted residue needed for a complementary squarefree divisor is
minus the multiplicative inverse of the numerator. -/
noncomputable def twist (k h : ℕ) (hu : k.Coprime h) : (ZMod h)ˣ :=
  -(ZMod.unitOfCoprime k hu)⁻¹

private theorem twist_mul (k h : ℕ) (hu : k.Coprime h) :
    (k:ZMod h) * (twist k h hu : ZMod h) = -1 := by
  let u := ZMod.unitOfCoprime k hu
  change (u : ZMod h) * (↑(-u⁻¹) : ZMod h) = -1
  simp

/-- The twisted class of a divisor A of x gives a Type I solution uniquely
recovering the complement x²/A from its second denominator. -/
theorem typeI_of_complement {k p h x A : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hsmall : h<p) (he : k*x=p+h) (hd : A∣x)
    (hA : (k:ZMod h)*A = -1) :
    ∃ y z : ℕ, IsTypeI k p x y z ∧ h*y=p*x+x*(x/A) := by
  obtain ⟨y,z,hxy,hyz,hpy,hpz,hy,eqn⟩ :=
    FourPrimeDivisorFibers.typeI_of_twisted_divisor hp hk hh hsmall he hd hA
  exact ⟨y,z,⟨hxy,hyz,hpy,hpz,eqn⟩,by simpa only [pow_two,Nat.mul_div_assoc x hd] using hy⟩

/-- Mapping a family of twisted divisors to actual second denominators
preserves cardinality. -/
theorem many_typeI_of_complements {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hsmall : h<p) (he : k*x=p+h) (S : Finset ℕ)
    (good : ∀ A∈S, A∣x ∧ (k:ZMod h)*A = -1) :
    ManyTypeI k p x S.card := by
  classical
  have hx : 0<x := by by_contra! h; simp [show x=0 by omega] at he; omega
  let f (A : ℕ) := (p*x+x*(x/A))/h
  have spec (A : ℕ) (hA : A∈S) : ∃ z, IsTypeI k p x (f A) z := by
    obtain ⟨y,z,hy,heq⟩ := typeI_of_complement hp hk hh hsmall he (good A hA).1 (good A hA).2
    have heq' : f A=y := by dsimp [f]; rw [← heq,Nat.mul_div_cancel_left _ hh]
    exact ⟨z,heq' ▸ hy⟩
  have hs (A : ℕ) (hA : A∈S) : h*f A=p*x+x*(x/A) := by
    obtain ⟨y,z,_,heq⟩ := typeI_of_complement hp hk hh hsmall he (good A hA).1 (good A hA).2
    dsimp [f]
    rw [←heq,Nat.mul_div_cancel_left _ hh]
  have inj : Set.InjOn f S := by
    intro a ha b hb hab
    have eqn := (hs a ha).symm.trans ((congrArg (h*·) hab).trans (hs b hb))
    have hc : x/a=x/b := Nat.eq_of_mul_eq_mul_left hx (Nat.add_left_cancel eqn)
    have hab' : x/a*a=x/b*b := (Nat.div_mul_cancel (good a ha).1).trans
      (Nat.div_mul_cancel (good b hb).1).symm
    rw [hc] at hab'
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos
      (Nat.le_of_dvd hx (good b hb).1) (Nat.pos_of_dvd_of_pos (good b hb).1 hx)) hab'
  refine ⟨S.image f,by rw [card_image_of_injOn inj],?_⟩
  rintro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact spec a ha

private theorem marked_good {p h k x : ℕ} [NeZero h] (hk : 2≤k)
    (he : k*x=p+h) (hu : k.Coprime h) {q : ℕ}
    (hq : q∈marked p h h (twist k h hu : ZMod h).val (max h k)) :
    q∣x ∧ (k:ZMod h)*q = -1 := by
  obtain ⟨hf,hbig,hm⟩ := mem_filter.mp hq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hf
  rw [←he] at hd
  have hqk : k<q := (le_max_right h k).trans_lt hbig
  have hx := (hprime.dvd_mul.mp hd).resolve_left (fun h => hqk.not_ge (Nat.le_of_dvd (by omega) h))
  have hqZ : (q:ZMod h) = (twist k h hu : ZMod h) :=
    ZMod.val_injective h (by simpa [ZMod.val_natCast] using hm)
  exact ⟨hx,by rw [hqZ,twist_mul]⟩

/-- At any fixed admissible shift, strict Type I multiplicity reaches a
positive multiple of log log X at all but a logarithmically sparse set of
primes. The numerator can be any fixed k≥2. -/
theorem typeI_shifted_primes (k h : ℕ) (hk : 2≤k) (hh : 0<h) (hu : k.Coprime h)
    (δ : ℝ) (hδ : 0<δ) (hsmall : δ<1/(32*(h.totient:ℝ))) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ h<p ∧ k∣p+h ∧
        ¬ManyTypeI k p ((p+h)/k) (c*logLog X)} : ℝ) ≤
        3*X*(Real.log X)^(-(1+δ)) := by
  letI : NeZero h := ⟨hh.ne'⟩
  let a := (twist k h hu : ZMod h).val
  have hres : ((a:ℕ):ZMod h) = (twist k h hu : ZMod h) := ZMod.natCast_zmod_val _
  have ha : a.Coprime h := (ZMod.isUnit_iff_coprime a h).mp (hres ▸ (twist k h hu).isUnit)
  obtain ⟨c,hc,hs⟩ := few_shifted_factors_in_class h h a (max h k) hh (le_max_left ..)
    hh (ZMod.val_lt _) ha δ hδ hsmall
  refine ⟨c,hc,?_⟩
  filter_upwards [hs] with X he
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hph,hkdiv,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! hmany
  let x := (p+h)/k
  have hx : k*x=p+h := Nat.mul_div_cancel' hkdiv
  obtain ⟨Y,hY,hsol⟩ := many_typeI_of_complements hp hk hh hph hx
    (marked p h h a (max h k)) (fun _ hq => marked_good hk hx hu hq)
  exact hbad ⟨Y,hmany.le.trans hY,hsol⟩

private theorem many_of_marked {k p h x X : ℕ} [NeZero h] {c : ℝ} (hp : p.Prime)
    (hk : 2≤k) (hh : 0<h) (hu : k.Coprime h) (hph : h<p) (he : k*x=p+h)
    (hX : 0<Real.log X) (hsize : 2*((h.totient:ℝ)+1)≤c*logLog X)
    (hmass : c*logLog X < ((marked p h h (twist k h hu : ZMod h).val (max h k)).card:ℝ)) :
    ManyTypeI k p x ((Real.log X)^(c*Real.log 2/2)) := by
  classical
  let S := marked p h h (twist k h hu : ZMod h).val (max h k)
  change c*logLog X < (S.card:ℝ) at hmass
  have hx : 0<x := by by_contra! hz; simp [show x=0 by omega] at he; omega
  have hSn : 0<S.card := by exact_mod_cast (show (0:ℝ)<S.card by linarith [Nat.cast_nonneg (α:=ℝ) h.totient])
  obtain ⟨q,hq⟩ := card_pos.mp hSn
  have Zq (r : ℕ) (hr : r∈S) : (r:ZMod h)=(twist k h hu:ZMod h) :=
    ZMod.val_injective h (by simpa [ZMod.val_natCast] using (mem_filter.mp hr).2.2)
  obtain ⟨Y,hcard,hsol⟩ := FourPrimeDivisorFibers.many_typeI_of_residue_seed hp hk hh hph he
    (twist k h hu) (twist_mul k h hu) (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).squarefree
    (marked_good hk he hu hq).1 (Zq q hq)
  have sub : S ⊆ x.primeFactors\h.primeFactors := by
    intro r hr
    have big : h<r := (le_max_left h k).trans_lt (mem_filter.mp hr).2.1
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1,(marked_good hk he hu hr).1,hx.ne'⟩,
      fun hf => big.not_ge (Nat.le_of_mem_primeFactors hf)⟩
  have hm : h.totient≤S.card := by
    exact_mod_cast (show (h.totient:ℝ)≤S.card by linarith [Nat.cast_nonneg (α:=ℝ) h.totient])
  let L := S.card-h.totient
  have hL : (L:ℝ)=(S.card:ℝ)-h.totient := Nat.cast_sub hm
  have hY : 2^L ≤ Y.card := by
    apply Nat.le_of_mul_le_mul_right (c:=2^h.totient) _ (by positivity)
    rw [←pow_add,show L+h.totient=S.card from Nat.sub_add_cancel hm]
    exact (Nat.pow_le_pow_right (by decide : 0<2) ((card_le_card sub).trans (Nat.le_succ _))).trans hcard
  refine ⟨Y,le_trans ?_ (Nat.cast_le.mpr hY),hsol⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast (2:ℝ) L,Real.rpow_def_of_pos hX,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),Real.exp_le_exp,hL]
  change logLog X*(c*Real.log 2/2)≤_
  have hlow : c*logLog X/2 ≤ (S.card:ℝ)-h.totient := by linarith
  linarith only [mul_le_mul_of_nonneg_left hlow (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

/-- For any prescribed admissible shift and any fixed numerator, almost
every prime has a positive power of log X distinct strict Type I completions.
The exceptional count has a power saving over the prime count. -/
theorem typeI_shifted_primes_power (k h : ℕ) (hk : 2≤k) (hh : 0<h) (hu : k.Coprime h)
    (δ : ℝ) (hδ : 0<δ) (hsmall : δ<1/(32*(h.totient:ℝ))) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ X : ℕ in atTop,
      (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ h<p ∧ k∣p+h ∧
        ¬ManyTypeI k p ((p+h)/k) ((Real.log X)^ε)} : ℝ) ≤
        3*X*(Real.log X)^(-(1+δ)) := by
  letI : NeZero h := ⟨hh.ne'⟩
  let a := (twist k h hu : ZMod h).val
  have hres : ((a:ℕ):ZMod h) = (twist k h hu : ZMod h) := ZMod.natCast_zmod_val _
  have ha : a.Coprime h := (ZMod.isUnit_iff_coprime a h).mp (hres ▸ (twist k h hu).isUnit)
  obtain ⟨c,hc,hs⟩ := few_shifted_factors_in_class h h a (max h k) hh (le_max_left ..)
    hh (ZMod.val_lt _) ha δ hδ hsmall
  refine ⟨c*Real.log 2/2,div_pos (mul_pos hc (Real.log_pos (by norm_num))) (by norm_num),?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs,hlog.eventually_gt_atTop 0,
    (logLog_tendsto.const_mul_atTop hc).eventually_ge_atTop (2*((h.totient:ℝ)+1))] with X he hX hsize
  apply le_trans _ he
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hph,hdiv,hbad⟩
  refine ⟨hpX,hp,?_⟩
  by_contra! hmass
  exact hbad (many_of_marked hp hk hh hu hph (Nat.mul_div_cancel' hdiv) hX hsize hmass)

#print axioms few_shifted_factors_in_class
#print axioms typeI_shifted_primes
#print axioms typeI_shifted_primes_power

end ErdosStraus.FourPrimeTypeIDensity
