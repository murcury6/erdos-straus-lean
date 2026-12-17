import ErdosStraus.DistinctShiftWitnesses
import ErdosStraus.SieveHitBounds

namespace ErdosStraus.BinomialShift

/-- All eligible primes up to a finite sieve cutoff, for an actual numerical
input and a chosen shift. These sets are decidable from the four integers. -/
def shiftPrimeHits (k n h Z : ℕ) : Finset ℕ :=
  (Finset.range (Z+1)).filter fun q => q.Prime ∧ ¬q ∣ k ∧ h ∣ q+1 ∧ q ∣ n+h

/-- Many local divisibility hits on a finite list of shifts guarantee
exponentially many distinct strictly increasing triples for the input. -/
theorem many_representations_of_shift_hits (B : Finset ℕ) (k n Z L : ℕ)
    (hk : 0<k) (hn : 0<n) (hi : ∀ h ∈ B, h<n ∧ k ∣ n+h)
    (hcount : B.card*L < ∑ h ∈ B, (shiftPrimeHits k n h Z).card) :
    ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧ ∀ r ∈ R, StrictRepresentation k n r := by
  obtain ⟨h,hB,hL⟩ := SieveHitBounds.some_shift_has_many_hits B _ L hcount
  let S := shiftPrimeHits k n h Z
  have hs : L < S.card := hL
  have hnon : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hsmall,hd⟩ := hi h hB
  let T := (n+h)/k
  have hT : 0<T := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hk
  have he : k*T=n+h := Nat.mul_div_cancel' hd
  obtain ⟨R,hR,hw⟩ := exponential_shift_multiplicity hnon hsmall hT he (by
    intro q hq
    obtain ⟨hp,hkq,hc,hdq⟩ := (Finset.mem_filter.mp hq).2
    rw [← he] at hdq
    exact ⟨hp,hc,(hp.dvd_mul.mp hdq).resolve_left hkq⟩)
  have hpow : 2^(L+1) ≤ (2:ℕ)^S.card := Nat.pow_le_pow_right (by decide) hs
  rw [pow_succ, ← hR] at hpow
  exact ⟨R,by omega,hw⟩

open Finset in
/-- For any sequence of positive inputs, the number with fewer than 2^L
ordered triples is bounded by a computable finite moment of its prime hits.
The analytic distribution of these hits is a separate question. -/
theorem few_representations_le_hit_moment (I B : Finset ℕ) (f : ℕ → ℕ) (k Z L : ℕ)
    (hk : 0<k) (hn : ∀ j ∈ I, 0<f j)
    (hshift : ∀ j ∈ I, ∀ h ∈ B, h<f j ∧ k ∣ f j+h) :
    let J (j : ℕ) := ∑ h ∈ B, (shiftPrimeHits k (f j) h Z).card
    let good (j : ℕ) := ∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
      ∀ r ∈ R, StrictRepresentation k (f j) r
    (Set.ncard {j | j ∈ I ∧ ¬good j}:ℝ) ≤
      2^(B.card*L) * ∑ j ∈ I, (1/2:ℝ)^(J j) := by
  classical
  intro J good
  have he : {j | j ∈ I ∧ ¬good j} = ((I.filter (fun j => ¬good j) : Finset ℕ) : Set ℕ) := by
    ext j; simp
  rw [he,Set.ncard_coe_finset]
  apply le_trans _ (SieveHitBounds.count_few_hits I J (B.card*L))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hjI,hbad⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjI,le_of_not_gt fun h =>
    hbad (many_representations_of_shift_hits B k (f j) Z L hk (hn j hjI) (hshift j hjI) h)⟩

end ErdosStraus.BinomialShift
