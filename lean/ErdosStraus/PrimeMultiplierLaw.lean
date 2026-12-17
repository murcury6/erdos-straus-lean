import ErdosStraus.PrimeMultiplierFrontier
import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimeMultiplierLaw

open Finset Filter PrimeMultiplierFrontier PrimeDensityDiagonal PrimePositionResidueDensity
open scoped Topology

/-- A common value of k*j supplies a prescribed denominator p*j for every
numerator k from 4 through K. -/
def Hit (K B p : ℕ) : Prop :=
  ∃ t ∈ Icc 1 B, ∀ k ∈ Icc 4 K, k ∣ t ∧ AtMultiplier k p (t/k)

private def divisorTest (t k a : ℕ) : Prop :=
  ∃ d ∈ ((t/k)^2).divisors, (t-1) ∣ a*(t/k)+d

private instance (t k a : ℕ) : Decidable (divisorTest t k a) := by
  unfold divisorTest
  infer_instance

private def commonTest (K t r : ℕ) := ∀ k ∈ Icc 4 K, k∣t ∧ divisorTest t k r

private instance (K t r : ℕ) : Decidable (commonTest K t r) := by
  unfold commonTest
  infer_instance

private def searchTest (K B r : ℕ) := ∃ t ∈ Icc 1 B, commonTest K t r

private instance (K B r : ℕ) : Decidable (searchTest K B r) := by
  unfold searchTest
  infer_instance

def tailClasses (K B M a : ℕ) : Finset ℕ :=
  let Q := M*B.factorial
  (range Q).filter (fun r => r.Coprime Q ∧ r ≡ a [MOD M] ∧
    ¬ searchTest K B r)

noncomputable def tail (K B M a : ℕ) : ℝ :=
  ((tailClasses K B M a).card : ℝ) / (M*B.factorial).totient

private theorem criterion {K B M p : ℕ} (hp : p.Prime) (big : B<p) :
    Hit K B p ↔ ∃ t ∈ Icc 1 B, ∀ k ∈ Icc 4 K,
      k∣t ∧ divisorTest t k (p%(M*B.factorial)) := by
  unfold Hit
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply and_congr_right
  intro kd
  obtain ⟨hk4,_⟩ := mem_Icc.mp hk
  obtain ⟨ht1,htB⟩ := mem_Icc.mp ht
  have prod : k*(t/k)=t := Nat.mul_div_cancel' kd
  have jpos : 0<t/k := Nat.div_pos (Nat.le_of_dvd ht1 kd) (by omega)
  have kg : k≤t := Nat.le_of_dvd ht1 kd
  have gpos : 0<t-1 := by omega
  have sm : k*(t/k)-1<p := by rw [prod]; omega
  have gd : (t-1)∣M*B.factorial := (Nat.dvd_factorial gpos (by omega : t-1≤B)).trans
    (dvd_mul_left _ _)
  have eqv := Nat.ModEq.of_dvd gd (Nat.mod_modEq p (M*B.factorial))
  rw [atMultiplier_iff hk4 hp jpos sm,prod]
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,Nat.mem_divisors.mpr ⟨hd,pow_ne_zero _ jpos.ne'⟩,
      Nat.modEq_zero_iff_dvd.mp (((eqv.mul_right (t/k)).add_right d).trans
        (Nat.modEq_zero_iff_dvd.mpr h))⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d,Nat.dvd_of_mem_divisors hd,
      Nat.modEq_zero_iff_dvd.mp (((eqv.symm.mul_right (t/k)).add_right d).trans
        (Nat.modEq_zero_iff_dvd.mpr h))⟩

theorem prefix_zero (N : ℕ) : Tendsto (primeShare (fun p => p≤N)) atTop (𝓝 0) := by
  have empty : primeShare (fun _ => False) = fun _ => (0:ℝ) := by
    funext X
    simp [primeShare]
  apply zero_of_eventually_imp (F:=fun _ => False) _ (by rw [empty]; exact tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop N] with p h h'
  omega

/-- Among all primes, the density of inputs in a prescribed progression
missing the bounded simultaneous search is an explicitly finite rational. -/
theorem fixed_tail (K B M a : ℕ) (hM : 0<M) :
    Tendsto (primeShare (fun p => p ≡ a [MOD M] ∧ ¬Hit K B p)) atTop
      (𝓝 (tail K B M a)) := by
  let Q := M*B.factorial
  have hQ : 0<Q := Nat.mul_pos hM (Nat.factorial_pos _)
  have lim := classes hQ (tailClasses K B M a) (by
    intro r hr
    unfold tailClasses at hr
    obtain ⟨h,co,_,_⟩ := mem_filter.mp hr
    exact ⟨mem_range.mp h,co⟩)
  apply transfer lim (prefix_zero (max B Q))
  intro p hp large
  have big : B<p := by omega
  have bigQ : Q<p := by omega
  have cp : (p%Q).Coprime Q := by
    change (p%Q).gcd Q=1
    rw [(Nat.mod_modEq p Q).gcd_eq]
    exact hp.coprime_iff_not_dvd.mpr (fun h => bigQ.not_ge (Nat.le_of_dvd hQ h))
  have con := Nat.ModEq.of_dvd (dvd_mul_right M B.factorial) (Nat.mod_modEq p Q)
  simp only [tailClasses,mem_filter,mem_range,searchTest,commonTest]
  change (p ≡ a [MOD M] ∧ ¬Hit K B p) ↔ (p%Q<Q ∧ (p%Q).Coprime Q ∧
    p%Q ≡ a [MOD M] ∧ ¬_)
  rw [criterion (M:=M) hp big]
  exact ⟨fun h => ⟨Nat.mod_lt _ hQ,cp,con.trans h.1,h.2⟩,
    fun h => ⟨con.symm.trans h.2.2.1,h.2.2.2⟩⟩

#print axioms prefix_zero
#print axioms fixed_tail

end ErdosStraus.PrimeMultiplierLaw
