import ErdosStraus.PrimePositionScaleCounts

namespace ErdosStraus.PrimitiveScaleCounts

open Finset FourPrimeTypeIDensity PrimePositionCounts PrimePositionScaleCounts

/-- One-divisible pairs at scale d whose middle denominator is coprime to d. -/
noncomputable def primitiveCount (k p x d : ℕ) : ℕ :=
  Nat.card {r : ℕ × ℕ // IsTypeI k (d*p) (d*x) r.1 r.2 ∧ d.Coprime r.1}

/-- Dividing by the full gcd with the scale gives a primitive pair at the
complementary scale. Multiplication recovers every pair in the gcd fiber. -/
noncomputable def gcdFiberEquiv {k p x g d : ℕ} (hg : 0<g) :
    {r : ℕ × ℕ // IsTypeI k (d*p) (d*x) r.1 r.2 ∧ d.Coprime r.1} ≃
    {r : ℕ × ℕ // IsTypeI k ((g*d)*p) ((g*d)*x) r.1 r.2 ∧ (g*d).gcd r.1 = g} := by
  apply pairScaleEquiv hg
  · intro y z
    change (IsTypeI k ((g*d)*p) ((g*d)*x) (g*y) (g*z) ∧ (g*d).gcd (g*y)=g) ↔ _
    rw [Nat.mul_assoc g d p,Nat.mul_assoc g d x,isTypeI_scale_iff hg,Nat.gcd_mul_left]
    apply and_congr_right
    intro _
    change g*(d.gcd y)=g ↔ d.gcd y=1
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hg (by simpa using h)
    · intro h
      rw [h,mul_one]
  · rintro ⟨y,z⟩ ⟨typ,h⟩
    refine ⟨?_,(dvd_mul_right g d).trans ((dvd_mul_right (g*d) p).trans typ.2.2.2.1)⟩
    exact h ▸ Nat.gcd_dvd_right (g*d) y

/-- The complete one-divisible count is a divisor sum of nonnegative
primitive contributions. Each pair descends to one uniquely determined scale. -/
theorem typeI_divisor_sum {k p x s : ℕ} (hs : 0<s) :
    typeICount k (s*p) (s*x) = ∑ d∈s.divisors, primitiveCount k p x d := by
  classical
  let A := OneDivisible k (s*p) (s*x)
  let G (r : A) : s.divisors :=
    ⟨s.gcd r.val.1,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hs.ne'⟩⟩
  have fiber (g : s.divisors) :
      Nat.card {r : A // G r = g} = primitiveCount k p x (s/g.val) := by
    have dv := Nat.dvd_of_mem_divisors g.property
    have gp := Nat.pos_of_dvd_of_pos dv hs
    have eq := gcdFiberEquiv (k:=k) (p:=p) (x:=x) (d:=s/g.val) gp
    rw [Nat.mul_div_cancel' dv] at eq
    let e₁ : {r : A // G r=g} ≃ {r : A // s.gcd r.val.1=g.val} :=
      Equiv.subtypeEquivRight (fun r => Subtype.ext_iff)
    let e₂ := Equiv.subtypeSubtypeEquivSubtypeInter
      (fun r : ℕ×ℕ => IsTypeI k (s*p) (s*x) r.1 r.2)
      (fun r : ℕ×ℕ => s.gcd r.1=g.val)
    exact Nat.card_congr ((e₁.trans e₂).trans eq.symm)
  calc
    typeICount k (s*p) (s*x) = Nat.card (Σ g : s.divisors, {r : A // G r = g}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv G).symm
    _ = ∑ g : s.divisors, primitiveCount k p x (s/g.val) := by
      rw [Nat.card_sigma]
      exact sum_congr rfl fun g _ => fiber g
    _ = ∑ g∈s.divisors, primitiveCount k p x (s/g) :=
      sum_coe_sort s.divisors (fun g : ℕ => primitiveCount k p x (s/g))
    _ = _ := Nat.sum_div_divisors s _

/-- The one-divisible count is supermodular on the divisibility lattice. -/
theorem typeI_supermodular {k p x s t : ℕ} (hs : 0<s) (ht : 0<t) :
    typeICount k (s*p) (s*x) + typeICount k (t*p) (t*x) ≤
    typeICount k (s.gcd t*p) (s.gcd t*x) + typeICount k (s.lcm t*p) (s.lcm t*x) := by
  classical
  have hg := Nat.gcd_pos_of_pos_left t hs
  have hl := Nat.lcm_pos hs ht
  rw [typeI_divisor_sum hs,typeI_divisor_sum ht,typeI_divisor_sum hg,typeI_divisor_sum hl]
  have inter : s.divisors ∩ t.divisors = (s.gcd t).divisors := by
    ext d
    simp [Nat.mem_divisors,hs.ne',ht.ne',hg.ne',Nat.dvd_gcd_iff]
  have sub : s.divisors ∪ t.divisors ⊆ (s.lcm t).divisors := by
    intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,hl.ne'⟩
    rcases mem_union.mp hd with h|h
    · exact (Nat.dvd_of_mem_divisors h).trans (Nat.dvd_lcm_left s t)
    · exact (Nat.dvd_of_mem_divisors h).trans (Nat.dvd_lcm_right s t)
  let f := primitiveCount k p x
  have inc := sum_union_inter (s₁:=s.divisors) (s₂:=t.divisors) (f:=f)
  rw [inter] at inc
  have mono := sum_le_sum_of_subset_of_nonneg (f:=f) sub (by intros; omega)
  change (∑ d∈s.divisors,f d)+(∑ d∈t.divisors,f d) ≤
    (∑ d∈(s.gcd t).divisors,f d)+(∑ d∈(s.lcm t).divisors,f d)
  omega

#print axioms gcdFiberEquiv
#print axioms typeI_divisor_sum
#print axioms typeI_supermodular

end ErdosStraus.PrimitiveScaleCounts
