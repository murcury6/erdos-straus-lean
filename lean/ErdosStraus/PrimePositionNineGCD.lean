import ErdosStraus.PrimePositionNineExact

namespace ErdosStraus.PrimePositionNineGCD

open Finset PrimePositionCounts PrimePositionThreeExact PrimePositionNineExact

private def otherFactors (x : ℕ) : ℕ :=
  ∏ q ∈ x.primeFactors, if q%3=1 then 1 else 2*x.factorization q+1

private theorem factor_count {x : ℕ} (hx : x≠0) :
    (x^2).divisors.card = threeBias x * otherFactors x := by
  rw [threeBias,otherFactors,←prod_mul_distrib,Nat.card_divisors (pow_ne_zero 2 hx),
    Nat.primeFactors_pow _ (by decide)]
  apply prod_congr rfl
  intro q _
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  split <;> simp

private theorem odd_factors (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ q, Odd (f q)) :
    Odd (∏ q∈s, f q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha]; exact (hf a).mul ih

/-- In the nontrivial gap-nine case, the positive difference of the two
counts equals their greatest common divisor. -/
theorem gap_nine_gcd {p x q : ℕ} (hp : p.Prime) (hl : 9<p)
    (he : 4*x=p+9) (hq : q∈x.primeFactors) (hv : x.factorization q=1)
    (hr : q%9=4) (hpr : p%3=2) :
    typeICount 4 p x < 2*typeIICount 4 p x ∧
    (typeICount 4 p x).gcd (typeIICount 4 p x) = 2*typeIICount 4 p x-typeICount 4 p x := by
  let a := typeICount 4 p x
  let b := typeIICount 4 p x
  let g := 2*b-a
  obtain ⟨total,delta⟩ := gap_nine_count_formulas hp hl he hq hv hr
  rw [factor_count (Nat.mem_primeFactors.mp hq).2.2] at total
  norm_num [hpr] at delta
  change 6*a+threeBias x = threeBias x*otherFactors x at total
  change 3*(2*(b:ℤ)-(a:ℤ))=(threeBias x:ℤ) at delta
  have oddS : Odd (threeBias x) := by
    apply odd_factors
    intro q
    split
    · exact ⟨x.factorization q,rfl⟩
    · exact odd_one
  have oddV : Odd (otherFactors x) := by
    apply odd_factors
    intro q
    split
    · exact odd_one
    · exact ⟨x.factorization q,rfl⟩
  obtain ⟨w,hw⟩ := oddS
  obtain ⟨u,hu⟩ := oddV
  have hlt : a<2*b := by omega
  have hd : 3*g=threeBias x := by dsimp [g]; omega
  have oddG : Odd g := by rw [Nat.odd_iff]; omega
  have ha : a=g*u := by rw [←hd,hu] at total; nlinarith only [total]
  have sum : 2*b=a+g := by dsimp [g]; omega
  have da : g∣a := ⟨u,ha⟩
  have db : g∣2*b := sum ▸ dvd_add da dvd_rfl
  refine ⟨hlt, Nat.dvd_antisymm ?_ (Nat.dvd_gcd da (oddG.coprime_two_right.dvd_of_dvd_mul_left db))⟩
  exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) 2) (Nat.gcd_dvd_left a b)

#print axioms gap_nine_gcd

end ErdosStraus.PrimePositionNineGCD
