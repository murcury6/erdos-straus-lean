import ErdosStraus.PrimePositionCounts

namespace ErdosStraus.PrimePositionScaleCounts

open FourPrimeTypeIDensity PrimePositionCounts

abbrev OneDivisible (k p x : ℕ) :=
  {r : ℕ × ℕ // IsTypeI k p x r.1 r.2}

abbrev TwoDivisible (k p x : ℕ) :=
  {r : ℕ × ℕ // x<r.1 ∧ r.1<r.2 ∧ p∣r.1 ∧ p∣r.2 ∧
    (k:ℚ)/p=1/x+1/r.1+1/r.2}

/-- The smaller trailing denominator is bounded by twice the reciprocal
of the positive residual. Once it is known, the final denominator is unique. -/
instance typeI_finite (k p x : ℕ) : Finite (OneDivisible k p x) := by
  let d : ℚ := (k:ℚ)/p-1/x
  obtain ⟨N,hN⟩ := exists_nat_ge (2/d)
  have bound (r : OneDivisible k p x) : r.val.1 < N+1 := by
    obtain ⟨⟨y,z⟩,xy,yz,_,_,eqn⟩ := r
    have yp : (0:ℚ)<y := by exact_mod_cast (show 0<y by omega)
    have zp : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
    have eq : d = 1/(y:ℚ)+1/z := by dsimp [d]; linarith
    have dp : 0<d := by rw [eq]; positivity
    have le : d ≤ 2/(y:ℚ) := by
      have h := one_div_le_one_div_of_le yp (show (y:ℚ)≤z by exact_mod_cast yz.le)
      rw [eq,show (2:ℚ)/y = 1/y+1/y by ring]
      exact add_le_add_left h _
    have yN : (y:ℚ) ≤ N := (le_div_iff₀ dp).mpr
      (by simpa [mul_comm] using (le_div_iff₀ yp).mp le) |>.trans hN
    exact Nat.lt_succ_of_le (by exact_mod_cast yN)
  let f (r : OneDivisible k p x) : Fin (N+1) := ⟨r.val.1,bound r⟩
  apply Finite.of_injective f
  intro r t h
  have h1 : r.val.1=t.val.1 := congrArg Fin.val h
  apply Subtype.ext
  refine Prod.ext h1 ?_
  have e := r.property.2.2.2.2.symm.trans t.property.2.2.2.2
  rw [h1] at e
  have e2 := add_left_cancel e
  exact_mod_cast (inv_injective (by simpa only [one_div] using e2) :
    (r.val.2:ℚ)=(t.val.2:ℚ))

private theorem scale_equation {k p x y z s : ℕ} (hs : 0<s) :
    ((k:ℚ)/(s*p:ℕ)=1/(s*x:ℕ)+1/(s*y:ℕ)+1/(s*z:ℕ)) ↔
    ((k:ℚ)/p=1/x+1/y+1/z) := by
  push_cast
  have ed (a b : ℚ) : a/(s*b)=(a/b)/s := by ring
  rw [ed,ed,ed,ed,←add_div,←add_div]
  exact div_left_inj' (by exact_mod_cast hs.ne')

/-- Scaling both coordinates identifies two predicates when the target
forces divisibility in both coordinates and the scaled predicates agree. -/
noncomputable def pairScaleEquiv {P Q : ℕ × ℕ → Prop} {s : ℕ} (hs : 0<s)
    (scale : ∀ y z, Q (s*y,s*z) ↔ P (y,z))
    (desc : ∀ r, Q r → s∣r.1 ∧ s∣r.2) : Subtype P ≃ Subtype Q := by
  let f (r : Subtype P) : Subtype Q := ⟨(s*r.val.1,s*r.val.2),(scale _ _).mpr r.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro r t h
    have e := congrArg Subtype.val h
    apply Subtype.ext
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst e))
      (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.snd e))
  · rintro ⟨⟨y,z⟩,h⟩
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := desc (y,z) h
    change y=s*b at hb
    change z=s*c at hc
    subst y z
    exact ⟨⟨(b,c),(scale b c).mp h⟩,rfl⟩

/-- Both trailing denominators of every scaled two-divisible pair are
multiples of s, so simultaneous multiplication gives an exact bijection. -/
noncomputable def typeIIScaleEquiv {k p x s : ℕ} (hs : 0<s) :
    TwoDivisible k p x ≃ TwoDivisible k (s*p) (s*x) := by
  apply pairScaleEquiv hs
  · intro y z
    simp only [Nat.mul_lt_mul_left hs,Nat.mul_dvd_mul_iff_left hs,scale_equation hs]
  · intro r h
    exact ⟨(dvd_mul_right s p).trans h.2.2.1,(dvd_mul_right s p).trans h.2.2.2.1⟩

theorem typeII_scale {k p x s : ℕ} (hs : 0<s) :
    typeIICount k (s*p) (s*x) = typeIICount k p x :=
  Nat.card_congr (typeIIScaleEquiv hs).symm

/-- A scaled one-divisible pair descends exactly when s divides its
middle denominator. Divisibility of the last denominator is automatic. -/
theorem isTypeI_scale_iff {k p x y z s : ℕ} (hs : 0<s) :
    IsTypeI k (s*p) (s*x) (s*y) (s*z) ↔ IsTypeI k p x y z := by
  simp only [IsTypeI,Nat.mul_lt_mul_left hs,Nat.mul_dvd_mul_iff_left hs,scale_equation hs]

/-- Scaling identifies the base pairs with the divisible-middle subtype. -/
noncomputable def typeIScaleEquiv {k p x s : ℕ} (hs : 0<s) :
    OneDivisible k p x ≃ {r : OneDivisible k (s*p) (s*x) // s∣r.val.1} := by
  refine Equiv.trans ?_ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun r : ℕ × ℕ => IsTypeI k (s*p) (s*x) r.1 r.2)
    (fun r : ℕ × ℕ => s∣r.1)).symm
  apply pairScaleEquiv hs
  · intro y z
    simp only [isTypeI_scale_iff hs,dvd_mul_right,and_true]
  · intro r h
    exact ⟨h.2,(dvd_mul_right s p).trans h.1.2.2.2.1⟩

/-- Exact excess in the scaled one-divisible count, partitioned by
whether the middle denominator descends. -/
theorem typeI_scale_add {k p x s : ℕ} (hs : 0<s) :
    typeICount k (s*p) (s*x) = typeICount k p x +
      Nat.card {r : OneDivisible k (s*p) (s*x) // ¬ s∣r.val.1} := by
  classical
  let P (r : OneDivisible k (s*p) (s*x)) := s∣r.val.1
  calc
    _ = Nat.card (Subtype P ⊕ {r // ¬P r}) := Nat.card_congr (Equiv.sumCompl P).symm
    _ = _ := by
      rw [Nat.card_sum,Nat.card_congr (typeIScaleEquiv (k:=k) (p:=p) (x:=x) hs).symm]
      rfl

theorem typeI_le_scale {k p x s : ℕ} (hs : 0<s) :
    typeICount k p x ≤ typeICount k (s*p) (s*x) := by
  rw [typeI_scale_add hs]
  exact Nat.le_add_right _ _

#print axioms typeII_scale
#print axioms typeI_scale_add
#print axioms typeI_le_scale

end ErdosStraus.PrimePositionScaleCounts
