import ErdosStraus.FiniteSieveMoment
import ErdosStraus.PolynomialResidueCount
import ErdosStraus.PolynomialShiftSieve

namespace ErdosStraus.BinomialShift

open Finset

/-- A marked prime only needs one witnessing shift. Multiple possible witnesses
for the same prime do not affect this upper bound on the number of exceptions. -/
theorem few_representations_le_mark_moment (I B s : Finset ℕ) (hits : ℕ → Finset ℕ)
    (f : ℕ → ℕ) (k Z L : ℕ) (hk : 0 < k) (hn : ∀ j ∈ I, 0 < f j)
    (hshift : ∀ j ∈ I, ∀ h ∈ B, h < f j ∧ k ∣ f j + h)
    (hmark : ∀ j ∈ I, ∀ q ∈ s, q ∈ hits j → ∃ h ∈ B, q ∈ shiftPrimeHits k (f j) h Z) :
    (Set.ncard {j | j ∈ I ∧ ¬∃ R : Finset (ℕ × ℕ × ℕ), 2^L ≤ R.card ∧
        ∀ r ∈ R, StrictRepresentation k (f j) r} : ℝ) ≤
      2^(B.card * L) * ∑ j ∈ I, (1/2 : ℝ)^(s.filter fun q => q ∈ hits j).card := by
  classical
  apply (few_representations_le_hit_moment I B f k Z L hk hn hshift).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have hsub : (s.filter fun q => q ∈ hits j) ⊆ B.biUnion (fun h => shiftPrimeHits k (f j) h Z) := by
    intro q hq
    obtain ⟨hs, hh⟩ := mem_filter.mp hq
    exact mem_biUnion.mpr (hmark j hj q hs hh)
  exact (card_le_card hsub).trans card_biUnion_le

/-- A numerical property forced by sufficiently many marked residues inherits the
finite upper-sieve certificate, independently of the objects being counted. -/
theorem finite_sieve_of_marked_hits (s : Finset ℕ) (R : ℕ → Finset ℕ)
    (X T m : ℕ) (good : ℕ → Prop) (hp : ∀ q ∈ s, q.Prime)
    (hR : ∀ q ∈ s, R q ⊆ range q)
    (sufficesAt : ∀ j < X, T < (s.filter fun q => j%q∈R q).card → good j) :
    let v := ∑ q ∈ s, (1/2 : ℝ) * ((R q).card / (q : ℝ))
    (Set.ncard {j | j < X ∧ ¬good j} : ℝ) ≤
      2^T * (X * (Real.exp (-v) + v^(2*m+1)/(2*m+1).factorial) +
        (1 + ∑ q ∈ s, (1/2 : ℝ)*(R q).card)^(2*m)) := by
  classical
  intro v
  let hits (j : ℕ) := s.filter fun q => j % q ∈ R q
  let p (q : ℕ) := (R q).card / (q : ℝ)
  let err (t : Finset ℕ) : ℝ := ∏ q ∈ t, ((R q).card : ℝ)
  have hb : (Set.ncard {j | j<X ∧ ¬good j} : ℝ) ≤ 2^T*∑ j∈range X,(1/2:ℝ)^(hits j).card := by
    apply le_trans _ (SieveHitBounds.count_few_hits (range X) (fun j => (hits j).card) T)
    apply Nat.cast_le.mpr
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr hj.1,le_of_not_gt fun hc => hj.2 (sufficesAt j hj.1 hc)⟩
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpI (q : ℕ) (hq : q ∈ s) : p q ∈ Set.Icc (0 : ℝ) 1 := by
    have hcard : (R q).card ≤ q := (card_le_card (hR q hq)).trans_eq (card_range q)
    exact ⟨by dsimp [p]; positivity, (div_le_one (by exact_mod_cast (hp q hq).pos)).mpr
      (by exact_mod_cast hcard)⟩
  have hmoment := FiniteSieve.half_hit_sieve_from_intersections (range X) s hits p err m hpI (by
    intro t hts _
    have hind (j : ℕ) : t ⊆ hits j ↔ ∀ q ∈ t, j % q ∈ R q :=
      ⟨fun h q hq => (mem_filter.mp (h hq)).2,
       fun h q hq => mem_filter.mpr ⟨hts hq,h q hq⟩⟩
    simpa only [hind,card_range,p,err] using
      PolynomialResidueCount.residue_intersection_error t R X
        (fun q hq => hp q (hts hq)) (fun q hq => hR q (hts hq)))
  have he (j : ℕ) : (s.filter fun q => q∈hits j) = hits j := by
    ext q
    simp [hits]
  simp only [he] at hmoment
  apply hmoment.trans
  simp only [card_range]
  apply add_le_add_left
  exact FiniteSieve.total_intersection_error s (fun q => ((R q).card : ℝ)) err (2*m)
    (by intros; positivity) (by intros; rfl)

/-- Distinct marked primes contribute at least as many hits across all
eligible shifts, even when one prime can witness several shifts. -/
theorem marked_card_le_shift_hits (B s : Finset ℕ) (R : ℕ → Finset ℕ)
    (k n j Z : ℕ) (hp : ∀ q∈s, q.Prime) (hqZ : ∀ q∈s, q≤Z)
    (hqk : ∀ q∈s, ¬q∣k)
    (sound : ∀ q∈s, j%q∈R q → ∃ h∈B, h∣q+1 ∧ q∣n+h) :
    (s.filter fun q => j%q∈R q).card ≤ ∑ h∈B,(shiftPrimeHits k n h Z).card := by
  classical
  apply le_trans _ (card_biUnion_le ..)
  apply card_le_card
  intro q h
  obtain ⟨hq,hm⟩ := mem_filter.mp h
  obtain ⟨d,hd,he,hn⟩ := sound q hq hm
  exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨mem_range.mpr (by have := hqZ q hq; omega),
    hp q hq,hqk q hq,he,hn⟩⟩

/-- A finite upper sieve for exceptions to strict ternary multiplicity. For
each marked residue of an input, any one successful shift suffices. The error
uses only the number of residues at each prime and the truncation order. -/
theorem finite_polynomial_sieve_certificate (B s : Finset ℕ) (R : ℕ → Finset ℕ)
    (f : ℕ → ℕ) (k X Z L m : ℕ) (hk : 0 < k) (hn : ∀ j < X, 0 < f j)
    (hp : ∀ q ∈ s, q.Prime) (hqZ : ∀ q ∈ s, q ≤ Z) (hqk : ∀ q ∈ s, ¬q ∣ k)
    (hR : ∀ q ∈ s, R q ⊆ range q)
    (hshift : ∀ j < X, ∀ h ∈ B, h < f j ∧ k ∣ f j + h)
    (hmark : ∀ j < X, ∀ q ∈ s, j % q ∈ R q → ∃ h ∈ B, h ∣ q+1 ∧ q ∣ f j+h) :
    let v := ∑ q ∈ s, (1/2 : ℝ) * ((R q).card / (q : ℝ))
    (Set.ncard {j | j < X ∧ ¬∃ W : Finset (ℕ × ℕ × ℕ), 2^L ≤ W.card ∧
        ∀ r ∈ W, StrictRepresentation k (f j) r} : ℝ) ≤
      2^(B.card * L) * (X * (Real.exp (-v) + v^(2*m+1)/(2*m+1).factorial) +
        (1 + ∑ q ∈ s, (1/2 : ℝ)*(R q).card)^(2*m)) := by
  apply finite_sieve_of_marked_hits s R X (B.card*L) m _ hp hR
  intro j hj hc
  exact many_representations_of_shift_hits B k (f j) Z L hk (hn j hj) (hshift j hj)
    (hc.trans_le (marked_card_le_shift_hits B s R k (f j) j Z hp hqZ hqk (hmark j hj)))

#print axioms finite_polynomial_sieve_certificate

end ErdosStraus.BinomialShift
