import ErdosStraus.Basic
import ErdosStraus.ReciprocalSieve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace ErdosStraus.BinomialShift

/-- With kT=n+c, a divisor of T congruent to -1 modulo c completes
the first denominator. The prime assumption is only needed in the sieve. -/
theorem complete_shift {k n T c q : ℕ} (hn : 0<n) (hT : 0<T) (hq : 0<q)
    (hs : k*T=n+c) (hc : c ∣ q+1) (hd : q ∣ T) :
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ q*y=z ∧ (k:ℚ)/n=unitSum [T,y,z] := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨u,rfl⟩ := hd
  have hu : 0<u := by by_contra! h; simp [show u=0 by omega] at hT
  have hvpos : 0<v := by by_contra! h; simp [show v=0 by omega] at hv
  refine ⟨v*n*u,v*n*(q*u),by positivity,by positivity,by ring,?_⟩
  have h₁ : (k:ℚ)*(q*u)=n+c := by exact_mod_cast hs
  have h₂ : (q:ℚ)+1=c*v := by exact_mod_cast hv
  simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul]
  field_simp
  nlinarith only [congrArg (fun w:ℚ => w*v) h₁,h₂]

/-- Every positive divisor of q+1 is a quadratic residue at primes q equal
to -1 modulo 8. Reciprocity supplies the odd prime factors of the divisor. -/
theorem divisor_of_succ_is_square {q : ℕ} [Fact q.Prime] (hq8 : q%8=7)
    (t : ℕ) (ht : t ∣ q+1) : IsSquare (t:ZMod q) := by
  induction t using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    letI : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p=2
    · subst p
      exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inr hq8)
    have hq4 : q%4=3 := by omega
    have hz : (q:ZMod p) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simpa using (ZMod.natCast_eq_zero_iff (q+1) p).mpr ht
    by_cases hp4 : p%4=1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by omega : q≠2)).mp
      rw [hz]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have hodd := hp.eq_two_or_odd
      have hp3 : p%4=3 := by omega
      have hpq : q≠p := by rintro rfl; have := hp.two_le; simp_all
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq4 hp3 hpq).mpr
      rw [hz,ZMod.exists_sq_eq_neg_one_iff]
      tauto
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha ((dvd_mul_right a b).trans ht)).mul (hb ((dvd_mul_left b a).trans ht))

/-- A nonsquare residue at the shift prime ℓ gives an r-th root of -tℓ
at the sieve prime q. Exponentiation by (q+1)/r lifts a square root. -/
theorem power_root {r t ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
    (hℓ : ℓ%4=1) (hq : q%8=7) (hnonsq : ¬IsSquare (q:ZMod ℓ))
    (htr : t ∣ q+1) (hr : r ∣ q+1) :
    ∃ z : ZMod q, z^r = -(t*ℓ:ℕ) := by
  have hn : ¬ IsSquare (ℓ:ZMod q) := fun h =>
    hnonsq ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hℓ (by omega : q≠2)).mpr h)
  have hneg : ¬IsSquare (-1 : ZMod q) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hℓ0 : (ℓ:ZMod q) ≠ 0 := by rintro hz; simp [hz] at hn
  have hs : IsSquare (-(ℓ:ZMod q)) := by
    apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hℓ0)).mp
    rw [← neg_one_mul, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hneg,
      quadraticChar_neg_one_iff_not_isSquare.mpr hn]
    norm_num
  obtain ⟨w,hw⟩ := (divisor_of_succ_is_square hq t htr).mul hs
  obtain ⟨h,hh⟩ := hr
  refine ⟨w^h,?_⟩
  have hwq : w^q=w := by simp
  rw [← pow_mul,mul_comm h r,← hh,pow_succ,hwq,←hw]
  push_cast
  ring

/-- The first term is integral after restricting the parameter class modulo k.
The witness prime q is required to be coprime to k so it survives division. -/
theorem binomial_witness {k a b r t ℓ x q : ℕ} (hk : 0<k) (ha : 0<a) (hb : 0<b)
    (ht : 0<t) (hℓ : 0<ℓ) (hq : q.Prime) (hqk : ¬q ∣ k)
    (hpos : b < a*(t*ℓ)) (hi : k ∣ x^r+t*ℓ)
    (hc : (a*(t*ℓ)-b) ∣ q+1) (hx : q ∣ x^r+t*ℓ) :
    let n := a*x^r+b
    let T := a*((x^r+t*ℓ)/k)
    ∃ y z : ℕ, 0<y ∧ 0<z ∧ q*y=z ∧ (k:ℚ)/n=unitSum [T,y,z] := by
  intro n T
  have hcancel := Nat.div_mul_cancel hi
  have hd : q ∣ (x^r+t*ℓ)/k := by
    rw [← hcancel] at hx
    exact (hq.dvd_mul.mp hx).resolve_right hqk
  have hsize : 0 < x^r+t*ℓ := by positivity
  have hT : 0 < T := Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hsize hi) hk)
  apply complete_shift (by dsimp [n]; omega) hT hq.pos _ hc (dvd_mul_of_dvd_right hd a)
  dsimp [T,n]
  rw [show k*(a*((x^r+t*ℓ)/k))=a*(((x^r+t*ℓ)/k)*k) by ring, hcancel,Nat.mul_add]
  omega

/-- Distinct small shifts select disjoint parameter residues at each large
prime, even when the same prime is eligible for both shifts. -/
theorem disjoint_shift_roots {q x r s u : ℕ} (hs : s<q) (hu : u<q)
    (h₁ : q ∣ x^r+s) (h₂ : q ∣ x^r+u) : s=u := by
  have he : x^r+s ≡ x^r+u [MOD q] :=
    (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  have h := Nat.ModEq.add_left_cancel' (x^r) he
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hu] using h

open Filter in
/-- For any reduced shift class (including modulus one), arbitrarily large
finite sums of 1/(Dℓ) remain after removing all small primes. For a degree d
polynomial one takes D=d!, the upper bound on the splitting-field degree. -/
theorem prime_shift_mass (Q D B : ℕ) [NeZero Q] (u : ZMod Q) (hu : IsUnit u)
    (hD : 0<D) (H : ℝ) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ (ℓ:ZMod Q)=u ∧ B<ℓ) ∧
      H < ∑ ℓ ∈ S, (1:ℝ)/(D*ℓ) := by
  classical
  let good (ℓ : ℕ) := ℓ.Prime ∧ (ℓ:ZMod Q)=u ∧ B<ℓ
  let f (ℓ : ℕ) := if good ℓ then (1/(ℓ:ℝ)) else 0
  have hdiv : ¬ Summable f := by
    intro h
    apply not_summable_prime_reciprocals_in_class (Q:=Q) (a:=u) hu
    apply h.congr_atTop
    filter_upwards [eventually_gt_atTop B] with n hn
    simp [f,good,hn]
  obtain ⟨T,hT⟩ : ∃ T : Finset ℕ, H*D < ∑ ℓ ∈ T, f ℓ := by
    by_contra! h
    exact hdiv (summable_of_sum_le (fun ℓ => by dsimp [f]; split <;> positivity) h)
  refine ⟨T.filter good, fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2,?_⟩
  have hsum : H*D < ∑ ℓ ∈ T.filter good, 1/(ℓ:ℝ) := by
    simpa only [Finset.sum_filter,f] using hT
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  apply (lt_div_iff₀ hD').mpr hsum |> lt_of_lt_of_eq
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ℓ _
  ring

/-- Prime shifts equal to one modulo 4k suffice for the elementary binomial construction. -/
theorem unbounded_shift_weight (k D B : ℕ) (hk : 0<k) (hD : 0<D) (H : ℝ) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ%(4*k)=1 ∧ B<ℓ) ∧
      H < ∑ ℓ ∈ S, (1:ℝ)/(D*ℓ) := by
  have hQ : 1<4*k := by omega
  letI : NeZero (4*k) := ⟨by omega⟩
  obtain ⟨S,hS,hsum⟩ := prime_shift_mass (4*k) D B 1 isUnit_one hD H
  refine ⟨S,fun ℓ hℓ => ?_,hsum⟩
  obtain ⟨hp,hu,ht⟩ := hS ℓ hℓ
  rw [← Nat.cast_one (R:=ZMod (4*k)), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hQ] at hu
  exact ⟨hp,hu,ht⟩

/-- Exactly half of the nonzero classes at each odd shift prime may be used
as nonsquares in the reciprocity construction. -/
theorem nonsquare_class_count (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    2 * (Finset.univ.filter (fun x : ZMod ℓ => ¬ IsSquare x)).card + 1 = ℓ := by
  classical
  have he (x : ZMod ℓ) : quadraticChar (ZMod ℓ) x =
      (if x=0 then 0 else (1:ℤ)) - 2*(if ¬IsSquare x then (1:ℤ) else 0) := by
    by_cases hx : x=0
    · simp [hx]
    rcases quadraticChar_dichotomy hx with h | h
    · simp [hx,h,(quadraticChar_one_iff_isSquare hx).mp h]
    · simp [hx,h,quadraticChar_neg_one_iff_not_isSquare.mp h]
  have hs := quadraticChar_sum_zero (F:=ZMod ℓ) (by simpa [ZMod.ringChar_zmod_n] using hℓ)
  simp_rw [he] at hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hnonzero : (∑ x : ZMod ℓ, if x=0 then 0 else (1:ℤ)) = (ℓ:ℤ)-1 := by
    simp [Finset.sum_ite,Finset.filter_ne',Finset.card_erase_of_mem,
      Nat.cast_sub (show 1≤ℓ from (Fact.out : ℓ.Prime).one_le)]
  rw [hnonzero] at hs
  simp only [Finset.sum_boole] at hs
  omega

/-- For suitable prime shifts the sum of the actual arithmetic progression
weights 1/(2φ(8rtk(atℓ-b))) is arbitrarily large. -/
theorem unbounded_totient_weight (r t k a b B : ℕ) (hr : 0<r) (ht : 0<t)
    (hk : 0<k) (ha : 0<a) (H : ℝ) :
    ∃ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ ℓ%(4*k)=1 ∧ max B b < ℓ) ∧
      H < ∑ ℓ ∈ S, (1:ℝ)/(2*((8*r*t*k*(a*t*ℓ-b)).totient : ℝ)) := by
  obtain ⟨S,hS,hw⟩ := unbounded_shift_weight k (16*r*t*k*a*t) (max B b) hk
    (by positivity) H
  refine ⟨S,hS,hw.trans_le (Finset.sum_le_sum ?_)⟩
  intro ℓ hℓ
  have hbig := (hS ℓ hℓ).2.2
  have hmul : ℓ ≤ a*t*ℓ := Nat.le_mul_of_pos_left _ (by positivity)
  have hc : 0<a*t*ℓ-b := by omega
  have hφ := Nat.totient_pos.mpr (show 0<8*r*t*k*(a*t*ℓ-b) by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  norm_cast
  calc
    2*(8*r*t*k*(a*t*ℓ-b)).totient ≤ 2*(8*r*t*k*(a*t*ℓ-b)) :=
      Nat.mul_le_mul_left _ (Nat.totient_le _)
    _ ≤ 2*(8*r*t*k*(a*t*ℓ)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    _ = 16*r*t*k*a*t*ℓ := by ring

end ErdosStraus.BinomialShift
