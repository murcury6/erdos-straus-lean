import ErdosStraus.PrimePositionCounts
import Mathlib.NumberTheory.ArithmeticFunction

namespace ErdosStraus.PrimePositionThreeExact

open Finset ArithmeticFunction PrimePositionCounts

/-- Euler factors for any multiplicative weight on divisors of a square. -/
theorem divisor_sum_square_factors {R : Type*} [CommSemiring R]
    (χ : ℕ →*₀ R) {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ (x^2).divisors, χ d) =
      ∏ q ∈ x.primeFactors, ∑ j ∈ range (2*x.factorization q+1), (χ q)^j := by
  let f : ArithmeticFunction R := ⟨χ, map_zero χ⟩
  have hf : f.IsMultiplicative := ⟨map_one χ, fun {_ _} _ => map_mul χ _ _⟩
  let g := f * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction R)
  have hg : g.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have eval (n : ℕ) : g n = ∑ d ∈ n.divisors, χ d := by
    change (f * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction R)) n = _
    rw [coe_mul_zeta_apply]
    rfl
  rw [← eval, hg.multiplicative_factorization _ (pow_ne_zero 2 hx)]
  unfold Finsupp.prod
  rw [Nat.support_factorization, Nat.primeFactors_pow x (by decide)]
  apply prod_congr rfl
  intro q hq
  dsimp only
  rw [eval, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hq),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  simp only [map_pow]

/-- A quadratic weight on squared inputs always has positive odd local sums. -/
theorem signed_divisor_sum_square (χ : ℕ →*₀ ℤ) {x : ℕ} (hx : x ≠ 0)
    (hsign : ∀ q ∈ x.primeFactors, χ q = 1 ∨ χ q = -1) :
    (∑ d ∈ (x^2).divisors, χ d) =
      ∏ q ∈ x.primeFactors, if χ q = 1 then (2*x.factorization q+1 : ℤ) else 1 := by
  rw [divisor_sum_square_factors χ hx]
  apply prod_congr rfl
  intro q hq
  rcases hsign q hq with h | h <;> simp [h, neg_one_geom_sum]

private def sign (a : ZMod 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

private def chiThree : ℕ →*₀ ℤ where
  toFun n := sign (n : ZMod 3)
  map_zero' := by decide
  map_one' := by decide
  map_mul' a b := by
    rw [Nat.cast_mul]
    exact (show ∀ u v : ZMod 3, sign (u*v)=sign u*sign v by decide) _ _

/-- Positive contribution from primes congruent to one modulo three. -/
def threeBias (x : ℕ) : ℕ :=
  ∏ q ∈ x.primeFactors, if q%3 = 1 then 2*x.factorization q+1 else 1

private theorem threeBias_pos (x : ℕ) : 0 < threeBias x := by
  apply prod_pos
  intro q _
  split <;> omega

private theorem signed_sum {x : ℕ} (hx : x ≠ 0) (hx3 : ¬3 ∣ x) :
    (∑ d ∈ (x^2).divisors, sign (d : ZMod 3)) = (threeBias x : ℤ) := by
  change (∑ d ∈ (x^2).divisors, chiThree d) = _
  have reduced {q : ℕ} (hq : q ∈ x.primeFactors) : q%3 ≠ 0 :=
    fun h => hx3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hq))
  have values (q : ℕ) (hq : q ∈ x.primeFactors) :
      chiThree q = if q%3 = 1 then 1 else -1 := by
    have hq0 := reduced hq
    have h0 : (q : ZMod 3) ≠ 0 := fun hz => hq0 (Nat.mod_eq_zero_of_dvd
      ((ZMod.natCast_eq_zero_iff q 3).mp hz))
    have h1 : (q : ZMod 3) = 1 ↔ q%3 = 1 := ZMod.natCast_eq_natCast_iff' q 1 3
    simp [chiThree, sign, h0, h1]
  rw [signed_divisor_sum_square chiThree hx (fun q hq => by rw [values q hq]; split <;> simp)]
  unfold threeBias
  push_cast
  apply prod_congr rfl
  intro q hq
  rw [values q hq]
  split <;> simp

private def residueCount (x a : ℕ) : ℕ := ((x^2).divisors.filter (fun d => d%3 = a)).card

private theorem two_residue_counts {x : ℕ} (hx : x ≠ 0) (hx3 : ¬3 ∣ x) :
    (residueCount x 1 : ℤ) - residueCount x 2 = threeBias x ∧
      residueCount x 1 + residueCount x 2 = (x^2).divisors.card := by
  have nonzero (d : ℕ) (hd : d ∈ (x^2).divisors) : d%3 ≠ 0 := by
    intro h
    exact hx3 (Nat.prime_three.dvd_of_dvd_pow <| (Nat.dvd_of_mod_eq_zero h).trans
      (Nat.dvd_of_mem_divisors hd))
  have minus (d : ℕ) (hd : d ∈ (x^2).divisors) :
      sign (d : ZMod 3) = (if d%3=1 then (1:ℤ) else 0) - (if d%3=2 then (1:ℤ) else 0) := by
    have hn := nonzero d hd
    have h1 : (d : ZMod 3)=1 ↔ d%3=1 := ZMod.natCast_eq_natCast_iff' d 1 3
    have h0 : (d : ZMod 3)≠0 := fun hz => hn (Nat.mod_eq_zero_of_dvd
      ((ZMod.natCast_eq_zero_iff d 3).mp hz))
    rcases (show d%3=1 ∨ d%3=2 by omega) with h|h <;> simp [sign,h1,h0,h]
  have pos := signed_sum hx hx3
  rw [sum_congr rfl minus, sum_sub_distrib] at pos
  constructor
  · simpa only [residueCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using pos
  · have part := (x^2).divisors.filter_card_add_filter_neg_card_eq_card (fun d : ℕ => d%3=1)
    have same : ((x^2).divisors.filter fun d => ¬d%3=1) =
        ((x^2).divisors.filter fun d => d%3=2) := by
      ext d
      simp only [mem_filter]
      constructor <;> rintro ⟨hd,h⟩ <;> refine ⟨hd,?_⟩
      · have := nonzero d hd; omega
      · omega
    rw [same] at part
    exact part

/-- Exact counts at gap three. Type I always counts the divisors in class
two; the doubled Type II count counts the divisors in class −p. -/
private theorem count_classes {p x : ℕ} (hp : p.Prime) (hlarge : 3 < p)
    (he : 4*x=p+3) :
    typeICount 4 p x = residueCount x 2 ∧
      2*typeIICount 4 p x = residueCount x (if p%3=1 then 2 else 1) := by
  have hn : p%3 ≠ 0 := by
    intro hz
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hx : x%3=p%3 := by omega
  have i := typeI_exact hp (by decide : 2≤4) (by decide : 0<3) hlarge he
  have ii := typeII_exact hp (by decide : 2≤4) (by decide : 0<3) hlarge he
  change 2*typeIICount 4 p x+(if 3∣2 then 1 else 0)=
    ((x^2).divisors.filter fun d => 3∣d+x).card at ii
  norm_num at ii
  constructor
  · rw [i]
    apply congrArg Finset.card
    ext d
    simp only [twistedDivisors,mem_filter]
    apply and_congr_right
    intro _
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hx]
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [h] <;> omega
  · rw [ii]
    apply congrArg Finset.card
    ext d
    simp only [mem_filter]
    by_cases h : p%3=1 <;> simp [h] <;> omega

/-- The difference and sum of the two nonzero residue counts of divisors
of a square modulo three, without prescribing any Egyptian fraction. -/
theorem square_residue_counts {x : ℕ} (hx : x ≠ 0) (hx3 : ¬3 ∣ x) :
    ((((x^2).divisors.filter fun d => d%3=1).card : ℤ) -
      ((x^2).divisors.filter fun d => d%3=2).card = threeBias x) ∧
    (((x^2).divisors.filter fun d => d%3=1).card +
      ((x^2).divisors.filter fun d => d%3=2).card = (x^2).divisors.card) :=
  two_residue_counts hx hx3

theorem gap_three_count_formulas {p x : ℕ} (hp : p.Prime) (hlarge : 3 < p)
    (he : 4*x=p+3) :
    2*typeICount 4 p x + threeBias x = (x^2).divisors.card ∧
    (2*(typeIICount 4 p x : ℤ) - typeICount 4 p x =
      if p%3 = 1 then 0 else (threeBias x : ℤ)) := by
  have h3 : ¬3 ∣ x := by
    intro h
    have hd : 3 ∣ p := by omega
    have := (Nat.dvd_prime hp).mp hd
    omega
  obtain ⟨hdiff,hsum⟩ := two_residue_counts (by omega : x≠0) h3
  obtain ⟨hi,hii⟩ := count_classes hp hlarge he
  by_cases h : p%3=1 <;> simp [h] at hii ⊢ <;> omega

/-- Equality of the two ordered divisor counts at the first candidate for 4/p. -/
def balancedThree (p : ℕ) : Prop :=
  typeICount 4 p (p/4+1) = 2*typeIICount 4 p (p/4+1)

theorem first_balanced_iff {p : ℕ} (hp : p.Prime) (hlarge : 3<p) (hp4 : p%4=1) :
    balancedThree p ↔ p%3=1 := by
  have h := (gap_three_count_formulas hp hlarge (x:=p/4+1) (by omega)).2
  have hpos := threeBias_pos (p/4+1)
  unfold balancedThree
  by_cases hc : p%3=1 <;> simp [hc] at h ⊢ <;> omega

theorem first_strict_of_nonresidue {p : ℕ} (hp : p.Prime) (hlarge : 3<p)
    (hp4 : p%4=1) (hr : p%3=2) :
    typeICount 4 p (p/4+1) < 2*typeIICount 4 p (p/4+1) := by
  have h := (gap_three_count_formulas hp hlarge (x:=p/4+1) (by omega)).2
  have hpos := threeBias_pos (p/4+1)
  simp [hr] at h
  omega

#print axioms divisor_sum_square_factors
#print axioms signed_divisor_sum_square
#print axioms square_residue_counts
#print axioms gap_three_count_formulas
#print axioms first_balanced_iff
#print axioms first_strict_of_nonresidue

end ErdosStraus.PrimePositionThreeExact
