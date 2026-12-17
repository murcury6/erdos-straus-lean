import ErdosStraus.BinomialShiftSieve
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Choose.Sum

namespace ErdosStraus.BinomialShift

/-- A representation with a canonical ordering of its three denominators. -/
def StrictRepresentation (k n : ℕ) (r : ℕ × ℕ × ℕ) : Prop :=
  0 < r.1 ∧ r.1 < r.2.1 ∧ r.2.1 < r.2.2 ∧
    (k : ℚ) / n = unitSum [r.1, r.2.1, r.2.2]

/-- Once n exceeds the shift, the prescribed first denominator is the
smallest. The quotient of the final two denominators recovers the divisor. -/
theorem complete_shift_ordered {k n T c q : ℕ} (hsmall : c < n) (hT : 0 < T)
    (hq : 1 < q) (hs : k*T = n+c) (hc : c ∣ q+1) (hd : q ∣ T) :
    ∃ y z : ℕ, StrictRepresentation k n (T,y,z) ∧ q*y = z := by
  obtain ⟨y,z,hy,hz,hzy,he⟩ := complete_shift (by omega) hT (by omega) hs hc hd
  have hyz : y < z := by rw [← hzy]; simpa using Nat.mul_lt_mul_of_pos_right hq hy
  refine ⟨y,z,⟨hT,?_,hyz,he⟩,hzy⟩
  have hnR : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hTR : (0 : ℚ) < T := by exact_mod_cast hT
  have hcR : (c : ℚ) < n := by exact_mod_cast hsmall
  have hsR : (k : ℚ)*T = n+c := by exact_mod_cast hs
  have hlt : (k : ℚ)/n < 2/(T : ℚ) := (div_lt_div_iff₀ hnR hTR).mpr (by linarith)
  by_contra! h
  have hw : (1 : ℚ)/T ≤ 1/(y : ℚ) := by gcongr
  have hpos : (0 : ℚ) < 1/(z : ℚ) := by positivity
  simp only [unitSum_cons,unitSum_nil,add_zero] at he
  rw [show (2 : ℚ)/T = 1/T+1/T by ring] at hlt
  linarith only [hlt,he,hw,hpos]

/-- Different (shift, divisor) pairs produce different increasing triples. -/
theorem finite_shift_witnesses {ι : Type*} (W : Finset ι) (k n : ℕ) (c q : ι → ℕ)
    (hinj : ∀ i ∈ W, ∀ j ∈ W, c i = c j → q i = q j → i = j)
    (hw : ∀ i ∈ W, c i < n ∧ 1 < q i ∧ ∃ T, 0 < T ∧ k*T = n+c i ∧
      c i ∣ q i+1 ∧ q i ∣ T) :
    ∃ R : Finset (ℕ × ℕ × ℕ), R.card = W.card ∧ ∀ r ∈ R, StrictRepresentation k n r := by
  classical
  have ex (i : W) : ∃ r : ℕ × ℕ × ℕ, StrictRepresentation k n r ∧
      k*r.1 = n+c i ∧ q i*r.2.1 = r.2.2 := by
    obtain ⟨hsmall,hq,T,hT,hs,hc,hd⟩ := hw i i.property
    obtain ⟨y,z,hrep,hzy⟩ := complete_shift_ordered hsmall hT hq hs hc hd
    exact ⟨(T,y,z),hrep,hs,hzy⟩
  choose F hF using ex
  have hFi : Function.Injective F := by
    intro i j he
    obtain ⟨_,hci,hqi⟩ := hF i
    rw [he] at hci hqi
    obtain ⟨hrj,hcj,hqj⟩ := hF j
    have hpos : 0 < (F j).2.1 := lt_trans hrj.1 hrj.2.1
    exact Subtype.ext (hinj i i.property j j.property (by omega)
      (Nat.eq_of_mul_eq_mul_right hpos (hqi.trans hqj.symm)))
  refine ⟨Finset.univ.map ⟨F,hFi⟩,by simp,?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
  exact (hF i).1

/-- The product of any odd number of distinct eligible prime divisors
of T is itself an eligible divisor, with the same shift. -/
theorem odd_product_witness (S : Finset ℕ) {c T : ℕ}
    (hodd : Odd S.card) (hS : ∀ p ∈ S, p.Prime ∧ c ∣ p+1 ∧ p ∣ T) :
    1 < ∏ p ∈ S, p ∧ c ∣ (∏ p ∈ S, p)+1 ∧ (∏ p ∈ S, p) ∣ T := by
  have hn : S.Nonempty := by
    by_contra! h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hodd
  obtain ⟨p,hp⟩ := hn
  have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hd := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp)
  refine ⟨lt_of_lt_of_le (hS p hp).1.one_lt hd,?_,
    Finset.prod_primes_dvd T (fun p hp => Nat.prime_iff.mp (hS p hp).1)
      (fun p hp => (hS p hp).2.2)⟩
  have hneg (p : ℕ) (hp : p ∈ S) : (p : ZMod c) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (p+1) c).mpr (hS p hp).2.1
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [Finset.prod_congr rfl hneg,Finset.prod_const, hodd.neg_one_pow]
  simp

/-- Exactly half of the subsets have odd size when the set is nonempty. -/
theorem twice_odd_subset_count {S : Finset ℕ} (hn : S.Nonempty) :
    2*(S.powerset.filter fun s => Odd s.card).card = 2^S.card := by
  have sign (s : Finset ℕ) : (-1 : ℤ)^s.card = if Odd s.card then -1 else 1 := by
    by_cases h : Odd s.card
    · simp [h,h.neg_one_pow]
    · simp [h,(Nat.not_odd_iff_even.mp h).neg_one_pow]
  have he := Finset.sum_powerset_neg_one_pow_card_of_nonempty hn
  rw [Finset.sum_congr rfl (fun s _ => sign s),Finset.sum_ite] at he
  simp only [Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one] at he
  have hs := S.powerset.filter_card_add_filter_neg_card_eq_card (fun s => Odd s.card)
  rw [Finset.card_powerset] at hs
  omega

/-- Every odd subset of S yields an increasing triple. Unique factorization
recovers that subset from the ratio of the final denominators. -/
theorem exponential_shift_multiplicity {S : Finset ℕ} {k n c T : ℕ}
    (hn : S.Nonempty) (hsmall : c < n) (hT : 0 < T) (hs : k*T = n+c)
    (hp : ∀ p ∈ S, p.Prime ∧ c ∣ p+1 ∧ p ∣ T) :
    ∃ R : Finset (ℕ × ℕ × ℕ), 2*R.card = 2^S.card ∧
      ∀ r ∈ R, StrictRepresentation k n r := by
  let W := S.powerset.filter fun s => Odd s.card
  have hsub (s : Finset ℕ) (hs : s ∈ W) : s ⊆ S :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hpr (s : Finset ℕ) (hs : s ∈ W) : ∀ p ∈ s, p.Prime :=
    fun p h => (hp p (hsub s hs h)).1
  obtain ⟨R,hR,hrep⟩ := finite_shift_witnesses W k n (fun _ => c) (fun s => ∏ p ∈ s, p)
    (fun i hi j hj _ he => by
      simpa only [Nat.primeFactors_prod (hpr i hi),Nat.primeFactors_prod (hpr j hj)]
        using congrArg Nat.primeFactors he)
    (fun s hs' => by
      have hq := odd_product_witness s (Finset.mem_filter.mp hs').2
        (fun p h => hp p (hsub s hs' h))
      exact ⟨hsmall,hq.1,T,hT,hs,hq.2⟩)
  exact ⟨R,by rw [hR]; exact twice_odd_subset_count hn,hrep⟩

#print axioms finite_shift_witnesses
#print axioms exponential_shift_multiplicity

end ErdosStraus.BinomialShift
