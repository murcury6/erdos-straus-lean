import ErdosStraus.ScaledDivisorCount
import Mathlib.NumberTheory.ArithmeticFunction

namespace ErdosStraus.ScaleThirteenDivisors

open Finset PrimePositionCounts ScaledDivisorCount ArithmeticFunction

/-- Remove all powers of three from the integer governing the scaled divisor count. -/
def core (s : ℕ) := ordCompl[3] (208*s)

/-- The two omitted divisors are 2 and 8, independently of the scale. -/
theorem thirteen_count {s : ℕ} (hs : 0<s) :
    typeICount 4 (13*s) (4*s) + 2 = ((core s).divisors.filter (fun e => e%3=2)).card := by
  let A := ScaledDivisorCount.divisors (s*13) 3 4
  have raw : typeICount 4 (13*s) (4*s) = A.card := by
    simpa only [mul_comm 13 s,mul_comm 4 s] using exact_scaled_typeI (k:=4) (p:=13) (x:=4)
      (h:=3) hs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have large : 0<208*s := by positivity
  have up : 0<core s := Nat.ordCompl_pos 3 large.ne'
  have rawmem (e : ℕ) :
      e∈A ↔ e∣208*s ∧ 4<e ∧ e%3=2 ∧ ¬e∣16 := by
    simp only [A,ScaledDivisorCount.divisors,mem_filter,Nat.mem_divisors]
    rw [show s*13*4^2=208*s by ring,show (4:ℕ)^2=16 by decide]
    omega
  have omits : ∀ e∈(16:ℕ).divisors, e%3=2 → e=2 ∨ e=8 := by decide
  have d16 : 16∣208*s := (show 16∣208 by decide).trans (dvd_mul_right ..)
  have parts : ((core s).divisors.filter fun e => e%3=2) = insert 2 (insert 8 A) := by
    ext e
    simp only [mem_filter,mem_insert,rawmem]
    constructor
    · rintro ⟨de,r⟩
      have full := (Nat.dvd_of_mem_divisors de).trans (Nat.ordCompl_dvd (208*s) 3)
      by_cases d : e∣16
      · rcases omits e (Nat.mem_divisors.mpr ⟨d,by decide⟩) r with h|h <;> tauto
      · right; right
        refine ⟨full,?_,r,d⟩
        by_contra! small
        have : e=2 := by omega
        subst e
        exact d (by decide)
    · intro h
      rcases h with rfl|rfl|⟨de,_,r,_⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd
          ((by decide : 2∣16).trans d16) (by decide : ¬3∣2),up.ne'⟩,rfl⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd
          ((by decide : 8∣16).trans d16) (by decide : ¬3∣8),up.ne'⟩,rfl⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_ordCompl_of_dvd_not_dvd de
          (by omega : ¬3∣e),up.ne'⟩,r⟩
  have a8 : 8∉A := fun h => ((rawmem 8).mp h).2.2.2 (by decide)
  have a2 : 2∉insert 8 A := by simp [rawmem]
  rw [raw,parts,card_insert_of_notMem a2,card_insert_of_notMem a8]

#print axioms thirteen_count

private def value (n : ℕ) : ℤ := if n%3=1 then 1 else if n%3=2 then -1 else 0

private def chi : ℕ →*₀ ℤ where
  toFun := value
  map_zero' := by decide
  map_one' := by decide
  map_mul' a b := by
    unfold value
    rw [Nat.mul_mod]
    have hA := Nat.mod_lt a (by decide : 0<3)
    have hB := Nat.mod_lt b (by decide : 0<3)
    generalize a%3=u at *
    generalize b%3=v at *
    interval_cases u <;> interval_cases v <;> decide

private def charWeight : ArithmeticFunction ℤ := ⟨chi,map_zero chi⟩
private def bias := charWeight * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)

private theorem bias_mul : bias.IsMultiplicative := by
  have c : charWeight.IsMultiplicative := ⟨map_one chi,fun {_ _} _ => map_mul chi _ _⟩
  exact c.mul isMultiplicative_zeta.natCast

private theorem bias_eq (n : ℕ) : bias n = ∑ d∈n.divisors, chi d := by
  unfold bias
  rw [coe_mul_zeta_apply]
  rfl

private theorem bias_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    bias (p^a)=∑ i∈range (a+1), (chi p)^i := by
  rw [bias_eq,Nat.sum_divisors_prime_pow hp]
  simp only [map_pow]

private theorem bias_nonneg (n : ℕ) : 0≤bias n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [bias_mul.multiplicative_factorization _ hn]
  apply prod_nonneg
  intro p hp
  change 0 ≤ bias (p^(n.factorization p))
  rw [bias_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  change 0 ≤ ∑ i ∈ range (n.factorization p+1), (value p)^i
  unfold value
  split_ifs <;> first | positivity | (rw [neg_one_geom_sum]; split <;> decide)

private theorem bias_le_card (n : ℕ) : bias n ≤ (n.divisors.card:ℤ) := by
  rw [bias_eq]
  calc
    _ ≤ ∑ _d∈n.divisors, (1:ℤ) := by
      apply sum_le_sum
      intro d _
      change value d ≤ 1
      unfold value
      split_ifs <;> decide
    _ = _ := by simp

private theorem partition {n : ℕ} (cop : ¬3∣n) :
    (n.divisors.card:ℤ)=2*((n.divisors.filter (fun d => d%3=2)).card:ℤ)+bias n := by
  have localValue (d) (hd : d∈n.divisors) :
      chi d=(1:ℤ)-(if d%3=2 then 2 else 0) := by
    have nd : ¬3∣d := fun dv => cop (dv.trans (Nat.dvd_of_mem_divisors hd))
    change value d=_
    rcases (show d%3=1 ∨ d%3=2 by omega) with h|h <;> simp [value,h]
  rw [bias_eq,sum_congr rfl localValue,sum_sub_distrib]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_const,nsmul_eq_mul,mul_one,mul_sum,mul_ite,mul_zero]
  omega

/-- The residue-two divisors make up between two fifths and one half of
all divisors of the three-free part. The exponent of 2 in that part is at least 4. -/
theorem thirteen_count_bounds {s : ℕ} (hs : 0<s) :
    2*(core s).divisors.card ≤ 5*(typeICount 4 (13*s) (4*s)+2) ∧
    2*(typeICount 4 (13*s) (4*s)+2) ≤ (core s).divisors.card := by
  let n := core s
  have full : 0<208*s := by positivity
  have hn : n≠0 := (Nat.ordCompl_pos 3 full.ne').ne'
  have cop : ¬3∣n := Nat.not_dvd_ordCompl Nat.prime_three full.ne'
  have div : 2^4∣n := Nat.dvd_ordCompl_of_dvd_not_dvd
    ((by decide : 2^4∣208).trans (dvd_mul_right ..)) (by decide : ¬3∣2^4)
  let a := n.factorization 2
  let v := ordCompl[2] n
  have ha : 4≤a := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp div
  have fact : 2^a*v=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have rel : (2^a).Coprime v := (Nat.coprime_ordCompl Nat.prime_two hn).pow_left a
  have small : bias (2^a) ≤ 1 := by
    rw [bias_prime_pow Nat.prime_two,show chi 2=-1 by decide,neg_one_geom_sum]
    split <;> decide
  have bound : bias n ≤ (v.divisors.card:ℤ) := by
    rw [←fact,bias_mul.map_mul_of_coprime rel]
    calc
      _ ≤ 1 * bias v := mul_le_mul_of_nonneg_right small (bias_nonneg v)
      _ ≤ _ := by simpa only [one_mul] using bias_le_card v
  have card : n.divisors.card = (a+1)*v.divisors.card := by
    rw [←fact,rel.card_divisors_mul,Nat.divisors_prime_pow Nat.prime_two,card_map,card_range]
  have enough : 5*v.divisors.card ≤ n.divisors.card := by
    rw [card]
    exact Nat.mul_le_mul_right _ (by omega)
  have big : 5*(v.divisors.card:ℤ) ≤ (n.divisors.card:ℤ) := by exact_mod_cast enough
  have sides := partition cop
  have pos := bias_nonneg n
  rw [thirteen_count hs]
  change 2*n.divisors.card ≤ 5*(n.divisors.filter _).card ∧
    2*(n.divisors.filter _).card ≤ n.divisors.card
  omega

#print axioms thirteen_count_bounds

end ErdosStraus.ScaleThirteenDivisors
