import ErdosStraus.UnorderedCompletions
import ErdosStraus.SecondConstruction
import ErdosStraus.RatioClusterGeometry
import Mathlib.NumberTheory.ArithmeticFunction

namespace ErdosStraus.GapFour

open Finset BinomialShift ArithmeticFunction

private def chi : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₄ n, by decide⟩

private theorem chi_mult : chi.IsMultiplicative := by
  refine ⟨by decide, fun {m n} _ => ?_⟩
  change ZMod.χ₄ ((m*n:ℕ):ZMod 4) = _
  rw [Nat.cast_mul,map_mul]
  rfl

/-- The imbalance between divisor classes one and three modulo four for a square. -/
def divisorBias (N : ℕ) : ℕ :=
  ∏ q ∈ N.primeFactors, if q%4=1 then 2*N.factorization q+1 else 1

private theorem odd_factor {n d : ℕ} (h : Odd n) (hd : d∣n) : Odd d := by
  obtain ⟨w,rfl⟩ := hd
  exact (Nat.odd_mul.mp h).1

private theorem character_sum_square {N : ℕ} (ho : Odd N) :
    (∑ d∈(N^2).divisors, ZMod.χ₄ d) = (divisorBias N:ℤ) := by
  have hN : N≠0 := by rintro rfl; simp at ho
  let F := chi * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
  have hm : F.IsMultiplicative := chi_mult.mul isMultiplicative_zeta.natCast
  have eval (n : ℕ) : F n = ∑ d∈n.divisors, ZMod.χ₄ d := by
    rw [show F=chi * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) from rfl,
      coe_mul_zeta_apply]; rfl
  rw [←eval,hm.multiplicative_factorization _ (pow_ne_zero 2 hN)]
  unfold Finsupp.prod divisorBias
  rw [Nat.support_factorization,Nat.primeFactors_pow N (by decide),Nat.cast_prod]
  apply prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  have hodd := odd_factor ho (Nat.dvd_of_mem_primeFactors hq)
  dsimp only
  rw [eval,Nat.sum_divisors_prime_pow hp,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  simp only [Nat.cast_pow,map_pow]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h1|h3
  · simp [h1,ZMod.χ₄_nat_one_mod_four h1]
  · simp [show q%4≠1 by omega,ZMod.χ₄_nat_three_mod_four h3,neg_one_geom_sum]

private theorem two_filter_three {S : Finset ℕ} (h : ∀ n∈S, Odd n) :
    2*((S.filter fun n => n%4=3).card:ℤ) + (∑ n∈S,ZMod.χ₄ n) = S.card := by
  have point (n : ℕ) (hn : n∈S) :
      ZMod.χ₄ n = (if n%4=3 then (-1:ℤ) else 1) := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp (h n hn)) with h1|h3
    · simp [ZMod.χ₄_nat_one_mod_four h1,h1]
    · simp [ZMod.χ₄_nat_three_mod_four h3,h3]
  rw [sum_congr rfl point,sum_ite]
  simp only [sum_const,nsmul_eq_mul,mul_neg,mul_one]
  have he := S.filter_card_add_filter_neg_card_eq_card (fun n => n%4=3)
  omega

/-- Four times the number of unordered binary completions at gap four is the
full divisor count minus its explicit mod-four character bias. -/
theorem four_times_unordered_count {N : ℕ} (hN : N%4=1) :
    4*unorderedBinaryCount 4 N + divisorBias N = (N^2).divisors.card := by
  have hn : 0<N := by omega
  have hc : N.Coprime 4 := by rw [Nat.Coprime,Nat.gcd_comm N 4,Nat.gcd_rec 4 N,hN,Nat.gcd_one_left]
  have ho : Odd N := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hN)
  have hcount := twice_unorderedBinaryCount (by decide : 0<4) hn hc
  rw [card_binaryCompletions (by decide) hn hc] at hcount
  simp only [show ¬4∣2 by decide,if_false,add_zero] at hcount
  have hset : binaryCompletionDivisors 4 N = (N^2).divisors.filter fun d => d%4=3 := by
    ext d
    simp only [binaryCompletionDivisors,mem_filter,and_congr_right_iff]
    intro _
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hN]
    omega
  rw [hset] at hcount
  have he := two_filter_three (S:=(N^2).divisors) (fun _ hd =>
    odd_factor ho.pow (Nat.dvd_of_mem_divisors hd))
  rw [character_sum_square ho] at he
  omega

#print axioms four_times_unordered_count

/-- Squarefree divisors whose mod-four class completes a denominator at gap four. -/
def squarefreeRatios (T : ℕ) : Finset ℕ :=
  (T.divisors.filter Squarefree).filter fun d => d%4=3

/-- One eligible prime makes exactly half of all squarefree divisors eligible,
regardless of the classes of the remaining primes. -/
theorem twice_squarefree_ratio_count {T : ℕ} (ho : Odd T)
    (hit : ∃ q, q.Prime ∧ q∣T ∧ q%4=3) :
    2*(squarefreeRatios T).card = 2^T.primeFactors.card := by
  have hn : T≠0 := by rintro rfl; simp at ho
  obtain ⟨q,hq,hd,h3⟩ := hit
  let S := T.divisors.filter Squarefree
  have prod0 : (∏ r∈T.primeFactors, (1+ZMod.χ₄ r)) = 0 :=
    Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hq,hd,hn⟩) (by simp [ZMod.χ₄_nat_three_mod_four h3])
  have hsum : (∑ d∈S,ZMod.χ₄ d) = 0 := by
    change (∑ d∈T.divisors with Squarefree d, ZMod.χ₄ d)=0
    rw [Nat.sum_divisors_filter_squarefree hn,Nat.factors_eq]
    rw [Finset.prod_one_add] at prod0
    convert prod0 using 1
    apply Finset.sum_congr rfl
    intro s _
    rw [s.prod_val,Nat.cast_prod,map_prod]
    rfl
  have hcard : S.card=2^T.primeFactors.card := by
    calc
      S.card = ∑ _d∈T.divisors with Squarefree _d,(1:ℕ) := by simp [S]
      _ = _ := by rw [Nat.sum_divisors_filter_squarefree hn,Nat.factors_eq]; simp
  have he := two_filter_three (S:=S) (fun _ h => odd_factor ho
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1))
  rw [hsum,add_zero,hcard] at he
  exact_mod_cast he

/-- Every squarefree divisor of T in class three gives its prescribed ratio.
Conversely even an unrestricted completion with that ratio forces class three. -/
theorem mem_squarefreeRatios_iff {n T d : ℕ} (h : n%20=1) (hn : 4<n) (hu : 5*T=n+4) :
    d∈squarefreeRatios T ↔ 1<d ∧ Squarefree d ∧ d∣T ∧
      ∃ y, StrictRepresentation 5 n (T,y,d*y) := by
  have hT : 0<T := by omega
  have hprod : (n*T)%4=1 := by rw [Nat.mul_mod,show n%4=1 by omega,show T%4=1 by omega]
  have hco : (n*T).Coprime 4 := by
    rw [Nat.Coprime,Nat.gcd_comm (n*T) 4,Nat.gcd_rec 4 (n*T),hprod,Nat.gcd_one_left]
  simp only [squarefreeRatios,mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨hd,_⟩,hs⟩,hmod⟩
    have h1 : 1<d := by omega
    obtain ⟨y,z,hw,rfl⟩ := complete_shift_ordered hn hT h1 hu (by omega : 4∣d+1) hd
    exact ⟨h1,hs,hd,y,hw⟩
  · rintro ⟨h1,hs,hd,y,hw⟩
    have he := (ratio_cluster_size_identity (by omega : 0<n) hu h1 hw).1
    have h4 : 4∣n*T*(d+1) := ⟨y*d,by rw [←he]; ring⟩
    have hr := hco.symm.dvd_of_dvd_mul_left h4
    exact ⟨⟨⟨hd,hT.ne'⟩,hs⟩,by omega⟩

#print axioms twice_squarefree_ratio_count
#print axioms mem_squarefreeRatios_iff

end ErdosStraus.GapFour
