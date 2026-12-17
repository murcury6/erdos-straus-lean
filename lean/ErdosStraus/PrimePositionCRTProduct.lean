import ErdosStraus.PrimePositionResidueDensity

namespace ErdosStraus.PrimePositionCRTProduct

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity
open scoped Classical Topology
noncomputable section

/-- A predicate has density d on every reduced progression with modulus
coprime to t, with the progression measured relative to all primes. -/
def Fiber (t : ℕ) (P : ℕ → Prop) (d : ℝ) : Prop :=
  ∀ Q a : ℕ, 0<Q → Q.Coprime t → a.Coprime Q →
    Tendsto (primeShare (fun p => P p ∧ p ≡ a [MOD Q])) atTop (𝓝 (d/Q.totient))

theorem unrestricted : Fiber 1 (fun _ => True) 1 := by
  intro Q a hQ _ ha
  have h := classes hQ {a%Q} (by
    intro b hb
    obtain rfl := mem_singleton.mp hb
    refine ⟨Nat.mod_lt _ hQ,?_⟩
    change (a%Q).gcd Q=1
    exact ((show (a%Q) ≡ a [MOD Q] from Nat.mod_mod ..).gcd_eq).trans ha)
  simpa only [true_and,Nat.ModEq,mem_singleton,card_singleton,Nat.cast_one] using h

theorem total {t : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d) :
    Tendsto (primeShare P) atTop (𝓝 d) := by
  have hh := H 1 0 (by decide) (Nat.coprime_one_left _) (by decide)
  have eq : (fun p => P p ∧ p ≡ 0 [MOD 1])=P := by
    funext p
    exact propext ⟨And.left,fun hp => ⟨hp,Nat.modEq_one⟩⟩
  simpa only [eq,Nat.totient_one,Nat.cast_one,div_one] using hh

theorem fiber_congr {t : ℕ} {P R : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (h : ∀ p, P p ↔ R p) : Fiber t R d := by
  have eq : P=R := funext fun p => propext (h p)
  exact eq ▸ H

theorem support {s t : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber s P d)
    (h : ∀ Q : ℕ, Q.Coprime t → Q.Coprime s) : Fiber t P d :=
  fun Q a Qpos hQ ha => H Q a Qpos (h Q hQ) ha

/-- Add a reduced CRT class at a fresh modulus, preserving uniformity
on all outside progressions. No product modulus is enumerated. -/
theorem and_class {t m : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (hm : 0<m) (hc : m.Coprime t) (r : ℕ) (hr : r.Coprime m) :
    Fiber (t*m) (fun p => P p ∧ p ≡ r [MOD m]) (d/m.totient) := by
  intro Q a hQ hcop ha
  obtain ⟨hQt,hQm⟩ := Nat.coprime_mul_iff_right.mp hcop
  let b := Nat.chineseRemainder hQm a r
  have hb : b.val.Coprime (Q*m) := Nat.coprime_mul_iff_right.mpr
    ⟨b.property.1.gcd_eq.trans ha,b.property.2.gcd_eq.trans hr⟩
  have limit := H (Q*m) b.val (Nat.mul_pos hQ hm) (Nat.coprime_mul_iff_left.mpr ⟨hQt,hc⟩) hb
  have eq : (fun p => P p ∧ p ≡ b.val [MOD Q*m]) =
      (fun p => (P p ∧ p ≡ r [MOD m]) ∧ p ≡ a [MOD Q]) := by
    funext p
    apply propext
    rw [←Nat.modEq_and_modEq_iff_modEq_mul hQm]
    exact ⟨fun ⟨hp,h₁,h₂⟩ => ⟨⟨hp,h₂.trans b.property.2⟩,h₁.trans b.property.1⟩,
      fun ⟨⟨hp,h₂⟩,h₁⟩ => ⟨hp,h₁.trans b.property.1.symm,h₂.trans b.property.2.symm⟩⟩
  rwa [eq,Nat.totient_mul hQm,Nat.cast_mul,mul_comm (Q.totient:ℝ),←div_div] at limit

private theorem mass (P : ℕ → Prop) (X : ℕ) :
    primeShare P X = ((sample P X).card : ℝ) / (((range X).filter Nat.Prime).card : ℝ) := by
  have h : {p : ℕ | p<X ∧ p.Prime ∧ P p} = ↑(sample P X) := by ext p; simp [sample]
  simp [primeShare,h]

private theorem mem_sample {p X : ℕ} {P : ℕ → Prop} :
    p ∈ sample P X ↔ p<X ∧ p.Prime ∧ P p := by simp [sample]

theorem diff {t : ℕ} {P R : ℕ → Prop} {d c : ℝ} (H : Fiber t P d) (K : Fiber t R c)
    (sub : ∀ p, R p → P p) : Fiber t (fun p => P p ∧ ¬R p) (d-c) := by
  intro Q a hQ hcop ha
  rw [sub_div]
  apply ((H Q a hQ hcop ha).sub (K Q a hQ hcop ha)).congr
  intro X
  let A := sample (fun p => P p ∧ p ≡ a [MOD Q]) X
  let B := sample (fun p => R p ∧ p ≡ a [MOD Q]) X
  have incl : B⊆A := by
    intro p hp
    obtain ⟨hx,hprime,hR,hclass⟩ := mem_sample.mp hp
    exact mem_sample.mpr ⟨hx,hprime,sub p hR,hclass⟩
  have eq : sample (fun p => (P p ∧ ¬R p) ∧ p ≡ a [MOD Q]) X=A \ B := by
    ext p
    simp only [A,B,sample,mem_sdiff,mem_filter,mem_range]
    tauto
  simp only [mass,←sub_div,eq]
  apply congrArg (fun v : ℝ => v / (((range X).filter Nat.Prime).card : ℝ))
  change (A.card:ℝ) - B.card = _
  rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl)]

def Exact (q e h p : ℕ) : Prop := q^e ∣ p+h ∧ ¬q^(e+1) ∣ p+h

/-- Impose a q-power divisibility condition on the shifted input p+h. -/
theorem divisible {t h q : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (hq : q.Prime) (ht : q.Coprime t) (hh : h.Coprime q) (e : ℕ) :
    Fiber (t*q) (fun p => P p ∧ q^e∣p+h) (d/(q^e).totient) := by
  let m := q^e
  have hm : 0<m := pow_pos hq.pos _
  letI : NeZero m := ⟨hm.ne'⟩
  let r := (-(h:ZMod m)).val
  have hr : r.Coprime m := by
    apply (ZMod.isUnit_iff_coprime ..).mp
    rw [show (r:ZMod m)=-(h:ZMod m) from ZMod.natCast_zmod_val _]
    exact ((ZMod.isUnit_iff_coprime ..).mpr (hh.pow_right e)).neg
  have hx := and_class H hm (ht.pow_left e) r hr
  apply fiber_congr (support hx (fun Q hQ => by
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hQ
    exact Nat.coprime_mul_iff_right.mpr ⟨h₁,h₂.pow_right e⟩))
  intro p
  apply and_congr_right
  intro _
  change p ≡ r [MOD m] ↔ m ∣ p+h
  rw [←ZMod.natCast_eq_natCast_iff,←ZMod.natCast_eq_zero_iff,Nat.cast_add,
    show (r:ZMod m)=-(h:ZMod m) from ZMod.natCast_zmod_val _,eq_neg_iff_add_eq_zero]

theorem exact_factor {t h q e : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (hq : q.Prime) (ht : q.Coprime t) (hh : h.Coprime q) (he : 0<e) :
    Fiber (t*q) (fun p => P p ∧ Exact q e h p) (d/(q:ℝ)^e) := by
  have K := diff (divisible H hq ht hh e) (divisible H hq ht hh (e+1))
    (fun p ⟨hp,hd⟩ => ⟨hp,(pow_dvd_pow q (by omega : e≤e+1)).trans hd⟩)
  have eq : d/((q^e).totient:ℝ)-d/((q^(e+1)).totient:ℝ)=d/(q:ℝ)^e := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have q₁ : 1≤q := hq.one_lt.le
    rw [Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hq]
    push_cast [Nat.cast_sub q₁,pow_succ]
    have hdiff : (q:ℝ)-1≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast hq.one_lt.ne')
    have hpos : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
    field_simp
  rw [eq] at K
  apply fiber_congr K
  intro p
  unfold Exact
  tauto

private theorem exact_disjoint {q h p i j : ℕ} (hi : Exact q i h p) (hj : Exact q j h p) :
    i=j := by
  rcases lt_trichotomy i j with hlt|he|hlt
  · exact (hi.2 ((pow_dvd_pow q (by omega : i+1≤j)).trans hj.1)).elim
  · exact he
  · exact (hj.2 ((pow_dvd_pow q (Nat.succ_le_of_lt hlt)).trans hi.1)).elim

/-- The finite list of forbidden positive valuations is subtracted exactly.
Only the prime q is added to the support, independently of the greatest exponent. -/
theorem avoid_exact {t h q : ℕ} {P : ℕ → Prop} {d : ℝ} (H : Fiber t P d)
    (hq : q.Prime) (ht : q.Coprime t) (hh : h.Coprime q)
    (E : Finset ℕ) (he : ∀ e∈E, 0<e) :
    Fiber (t*q) (fun p => P p ∧ ∀ e∈E, ¬Exact q e h p)
      (d*(1-∑ e∈E,1/(q:ℝ)^e)) := by
  induction E using Finset.induction_on with
  | empty =>
    simpa using support H (fun Q (hQ : Q.Coprime (t*q)) => (Nat.coprime_mul_iff_right.mp hQ).1)
  | @insert i S hi ih =>
    have prev := ih (fun j hj => he j (mem_insert_of_mem hj))
    have newly := exact_factor H hq ht hh (he i (mem_insert_self ..))
    have res := diff prev newly (fun p ⟨hp,htest⟩ => ⟨hp,fun j hj hother =>
      hi ((exact_disjoint htest hother).symm ▸ hj)⟩)
    rw [sum_insert hi,show d*(1-(1/(q:ℝ)^i+∑ j∈S,1/(q:ℝ)^j))=
      d*(1-∑ j∈S,1/(q:ℝ)^j)-d/(q:ℝ)^i by ring]
    apply fiber_congr res
    intro p
    simp only [mem_insert,forall_eq_or_imp]
    tauto

#print axioms unrestricted
#print axioms total
#print axioms fiber_congr
#print axioms support
#print axioms and_class
#print axioms diff
#print axioms divisible
#print axioms exact_factor
#print axioms avoid_exact

end
end ErdosStraus.PrimePositionCRTProduct
