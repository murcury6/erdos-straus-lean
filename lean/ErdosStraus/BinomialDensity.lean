import ErdosStraus.BinomialShiftSieve
import ErdosStraus.DistinctShiftWitnesses
import ErdosStraus.PowerRootDensity
import Mathlib.NumberTheory.PrimesCongruentOne

namespace ErdosStraus.BinomialShift

open QuadraticDensity

/-- On any parameter progression, a single shift supplies as many distinct
prime hits as desired in density. The prime shift can be fixed before the
number of hits, the progression, and the prime cutoff are specified. -/
theorem density_one_binomial_shift_hits (k a b r t : ℕ)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (ht : 0 < t) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≡ 1 [MOD k] ∧ b < a*(t*ℓ) ∧
      ∀ A M L B : ℕ, 0 < M → DensityOne (fun j => ∃ S : Finset ℕ, S.card = L ∧
        ∀ q ∈ S, q.Prime ∧ B < q ∧ a*(t*ℓ)-b ∣ q+1 ∧ q ∣ (A+M*j)^r+t*ℓ) := by
  obtain ⟨ℓ,hℓ,hbig,hclass⟩ := Nat.exists_prime_gt_modEq_one (max (8*r*t) b)
    (by positivity : 4*k ≠ 0)
  have hℓb := (le_max_right ..).trans_lt hbig
  have hℓt := (le_max_left ..).trans_lt hbig
  have hge : ℓ ≤ a*(t*ℓ) := by
    rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hpos := hℓb.trans_le hge
  let c := a*(t*ℓ)-b
  have hcb : c+b=a*(t*ℓ) := Nat.sub_add_cancel hpos.le
  have hc : 0 < c := by dsimp [c]; omega
  let D := 8*r*t*c
  have hdiv : ℓ ∣ a*(t*ℓ) := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have hcp : ℓ.Coprime D := by
    rw [hℓ.coprime_iff_not_dvd]
    intro hd
    rcases hℓ.dvd_mul.mp hd with h | h
    · exact (not_le_of_gt hℓt) (Nat.le_of_dvd (by positivity) h)
    · have hbdiv : ℓ ∣ b := by
        rw [show b=a*(t*ℓ)-c by omega]
        exact Nat.dvd_sub hdiv h
      exact (not_le_of_gt hℓb) (Nat.le_of_dvd hb hbdiv)
  refine ⟨ℓ,hℓ,hclass.of_mul_left 4,hpos,?_⟩
  intro A M L B hM
  exact density_one_power_root_hits r t ℓ c A M L B hr ht hℓ (hclass.of_mul_right k) hc hcp hM

/-- Prime divisors above twice the shift guarantee that the first term
is the smallest. Excluding primes at most k preserves the divisors
when dividing n+c by k. -/
theorem strict_triples_of_divisor_hits {k n c L : ℕ} {S : Finset ℕ}
    (hk : 0 < k) (hn : 0 < n) (hd : k ∣ n+c) (hS : S.card = L+1)
    (hits : ∀ q ∈ S, q.Prime ∧ max k (2*c) < q ∧ c ∣ q+1 ∧ q ∣ n+c) :
    ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧ ∀ z ∈ R, StrictRepresentation k n z := by
  let T := (n+c)/k
  have hT : k*T=n+c := Nat.mul_div_cancel' hd
  have hTp : 0 < T := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hk
  have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hh := hits hnon.choose hnon.choose_spec
  have hqc := (le_max_right ..).trans_lt hh.2.1
  have hqn := Nat.le_of_dvd (by omega : 0<n+c) hh.2.2.2
  obtain ⟨R,hR,hw⟩ := exponential_shift_multiplicity hnon (by omega : c<n) hTp hT (by
    intro q hq
    obtain ⟨hp,hlarge,hc,hdiv⟩ := hits q hq
    have hnk : ¬q ∣ k := fun h => (not_le_of_gt ((le_max_left ..).trans_lt hlarge)) (Nat.le_of_dvd hk h)
    rw [← hT] at hdiv
    exact ⟨hp,hc,(hp.dvd_mul.mp hdiv).resolve_left hnk⟩)
  rw [hS,pow_succ] at hR
  exact ⟨R,by omega,hw⟩

/-- On each residue class of the parameter, almost every member of an
arbitrary progression admits at least 2^L strictly increasing triples
whenever it belongs to that class. -/
theorem binomial_class_strict_triples (k a b r A M L i : ℕ)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hM : 0 < M) :
    DensityOne (fun j => (A+M*j) ≡ i [MOD k] →
      ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
        ∀ z ∈ R, StrictRepresentation k (a*(A+M*j)^r+b) z) := by
  let t := k-(i^r%k)
  have hrem := Nat.mod_lt (i^r) hk
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨ℓ,hℓ,hclass,hpos,hhits⟩ := density_one_binomial_shift_hits k a b r t hk ha hb hr ht
  let c := a*(t*ℓ)-b
  have hcb : c+b=a*(t*ℓ) := Nat.sub_add_cancel hpos.le
  apply (hhits A M (L+1) (max k (2*c)) hM).mono
  rintro j ⟨S,hS,hq⟩ hx
  let x := A+M*j
  let n := a*x^r+b
  have hx' : x^r ≡ i^r%k [MOD k] := (hx.pow r).trans (Nat.mod_modEq ..).symm
  have ht' : t*ℓ ≡ t [MOD k] := by simpa using hclass.mul_left t
  have hs : k ∣ x^r+t*ℓ := by
    have h := hx'.add ht'
    rw [show i^r%k+t=k by dsimp [t]; omega] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k)))
  have he : n+c = a*(x^r+t*ℓ) := by dsimp [n]; nlinarith only [hcb]
  have hd : k ∣ n+c := he ▸ dvd_mul_of_dvd_right hs a
  have hn : 0 < n := by dsimp [n]; omega
  apply strict_triples_of_divisor_hits hk hn hd hS
  intro q h
  obtain ⟨hp,hlarge,hc,hshift⟩ := hq q h
  exact ⟨hp,hlarge,hc,he ▸ dvd_mul_of_dvd_right hshift a⟩

/-- For every positive binomial and numerator, and on every arithmetic
progression of the parameter, the number of strictly increasing three-term
Egyptian representations tends to infinity in natural density. -/
theorem binomial_density_one_strict_triples (k a b r A M L : ℕ)
    (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hM : 0 < M) :
    DensityOne (fun j => ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
      ∀ z ∈ R, StrictRepresentation k (a*(A+M*j)^r+b) z) := by
  apply (DensityOne.finset_forall (Finset.range k)
    (fun i _ => binomial_class_strict_triples k a b r A M L i hk ha hb hr hM)).mono
  intro j hj
  exact hj ((A+M*j)%k) (Finset.mem_range.mpr (Nat.mod_lt _ hk)) (Nat.mod_modEq ..).symm

#print axioms density_one_binomial_shift_hits
#print axioms binomial_class_strict_triples
#print axioms binomial_density_one_strict_triples

end ErdosStraus.BinomialShift
