import ErdosStraus.QuadraticEquidistribution
import ErdosStraus.UnorderedCompletions
import Mathlib.Data.Nat.Totient

namespace ErdosStraus.QuadraticDensity

/-- The divisor count grows in density when all sufficiently large prime divisors
of the quadratic pass to the denominator. -/
theorem density_one_many_denominator_divisors (A M B L : ℕ) (V : ℕ → ℕ)
    (hM : 0 < M) (hV : ∀ j, 0 < V j)
    (hcarry : ∀ j q : ℕ, q.Prime → B < q → q ∣ (A+M*j)^2+2 → q ∣ V j) :
    DensityOne (fun j => L ≤ ((V j)^2).divisors.card) := by
  apply (density_one_prime_factors_in_class_above 1 0 A M L B (by decide) (by decide) hM).mono
  rintro j ⟨T, hcard, hT⟩
  rw [← hcard]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hp, _, hd, hb⟩ := hT q hq
  exact Nat.mem_divisors.mpr ⟨(hcarry j q hp hb hd).trans
    (dvd_pow_self _ (by decide : 2 ≠ 0)), (pow_pos (hV j) 2).ne'⟩

private theorem density_one_ratio_with_diagonal {c : ℕ}
    {V m O U : ℕ → ℕ} (hc : 0 < c) (hV : ∀ j, 0 < V j)
    (hm : ∀ j, m j ∣ c)
    (large : ∀ L : ℕ, DensityOne (fun j => L ≤ ((V j)^2).divisors.card))
    (hdiag : ∀ j, O j ≤ 2*U j ∧ 2*U j ≤ O j+1)
    (horder : ∀ δ : ℝ, 0 < δ → DensityOne (fun j =>
      |(O j : ℝ)*(m j).totient / (((V j)^2).divisors.card : ℝ) - 1| ≤ δ))
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      |2*(U j : ℝ)*(m j).totient / (((V j)^2).divisors.card : ℝ) - 1| ≤ η) := by
  obtain ⟨L, hL⟩ := exists_nat_ge ((c : ℝ) / (η/2))
  have hsize := large L
  intro ε hε
  have hfull := ((horder (η/2) (half_pos hη)) (ε/2) (half_pos hε)).inter
    (hsize (ε/2) (half_pos hε))
  rw [add_halves] at hfull
  apply hfull.mono
  rintro j ⟨hclose,hlarge⟩
  let t : ℕ := ((V j)^2).divisors.card
  let f : ℕ := (m j).totient
  have ht : 0 < t := Finset.card_pos.mpr
    ⟨(V j)^2, Nat.mem_divisors_self _ (pow_pos (hV j) 2).ne'⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hlarge' : (L : ℝ) ≤ t := by exact_mod_cast hlarge
  have hf : (f : ℝ) ≤ c := by exact_mod_cast (Nat.totient_le _).trans (Nat.le_of_dvd hc (hm j))
  have small : (f : ℝ)/t ≤ η/2 := by
    apply (div_le_iff₀ ht').mpr
    have h := (div_le_iff₀ (half_pos hη)).mp (hL.trans hlarge')
    linarith
  obtain ⟨hlo,hhi⟩ := hdiag j
  have hlo' : (O j : ℝ) ≤ 2*(U j : ℝ) := by exact_mod_cast hlo
  have hhi' : 2*(U j : ℝ) ≤ (O j : ℝ)+1 := by exact_mod_cast hhi
  have lower : (O j : ℝ)*f/t ≤ 2*(U j : ℝ)*f/t := by gcongr
  have upper : 2*(U j : ℝ)*f/t ≤ (O j : ℝ)*f/t + (f : ℝ)/t := by
    calc
      _ ≤ ((O j : ℝ)+1)*f/t := by gcongr
      _ = _ := by ring
  change |(O j : ℝ)*f/t - 1| ≤ η/2 at hclose
  change |2*(U j : ℝ)*f/t - 1| ≤ η
  obtain ⟨a,b⟩ := abs_le.mp hclose
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prime-factor abundance suffices for the unordered completion count,
including the exact contribution of the diagonal. -/
theorem density_one_unordered_ratio_of_prime_factors (c : ℕ) (V m : ℕ → ℕ) (hcpos : 0 < c)
    (hV : ∀ j, 0 < V j) (hm : ∀ j, m j ∣ c)
    (hcop : ∀ j, (V j).Coprime (m j)) (hf : FrequentPrimeFactors c V)
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      |2*(unorderedBinaryCount (m j) (V j) : ℝ) * (m j).totient /
        (((V j)^2).divisors.card : ℝ) - 1| ≤ η) := by
  apply density_one_ratio_with_diagonal (O := fun j => Nat.card (BinaryCompletions (m j) (V j)))
    hcpos hV hm _ _ _ hη
  · intro L
    apply (hf 1 (one_dvd c) 0 L (by decide)).mono
    rintro j ⟨T,ht,hT⟩
    rw [← ht]
    apply Finset.card_le_card
    intro q hq
    exact Nat.mem_divisors.mpr ⟨(hT q hq).2.2.trans (dvd_pow_self _ (by decide : 2 ≠ 0)),
      (pow_pos (hV j) 2).ne'⟩
  · intro j
    have pos := Nat.pos_of_dvd_of_pos (hm j) hcpos
    dsimp only
    rw [twice_unorderedBinaryCount pos (hV j) (hcop j)]
    split_ifs <;> omega
  · intro δ hδ
    exact density_one_ordered_ratio_of_prime_factors c V m hcpos hV hm hcop hf hδ

/-- Divisors equidistribute in the completing residue class, counting the last
two denominators without order and retaining the diagonal exactly once. -/
theorem density_one_unordered_ratio (c A M B : ℕ) (V m : ℕ → ℕ) (hc : Odd c)
    (hM : 0 < M) (hV : ∀ j, 0 < V j) (hm : ∀ j, m j ∣ c)
    (hcop : ∀ j, (V j).Coprime (m j))
    (hcarry : ∀ j q : ℕ, q.Prime → B < q → q ∣ (A+M*j)^2+2 → q ∣ V j)
    {η : ℝ} (hη : 0 < η) : DensityOne (fun j =>
      |2*(unorderedBinaryCount (m j) (V j) : ℝ) * (m j).totient /
        (((V j)^2).divisors.card : ℝ) - 1| ≤ η) := by
  have hcpos : 0 < c := by obtain ⟨t,ht⟩ := hc; omega
  exact density_one_unordered_ratio_of_prime_factors c V m hcpos hV hm hcop
    (frequentPrimeFactors_of_quadratic c A M B V hc hM hcarry) hη

/-- On each progression of parameters, the number of unordered binary completions
after the prescribed first term is asymptotic in density to τ((N/g)²)/(2φ(c/g)).
Here the remaining fraction after 1/T is exactly (c/g)/(N/g). -/
theorem quadratic_fixed_first_unordered_asymptotic (k d A M : ℕ)
    (hk : 0 < k) (hd : 0 < d) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := A+M*j
      let n := 1+k*d*x^2
      let T := d*(x^2+2)
      let c := 2*k*d-1
      let N := n*T
      let g := c.gcd N
      |2*(unorderedBinaryCount (c/g) (N/g) : ℝ) * (c/g).totient /
        (((N/g)^2).divisors.card : ℝ) - 1| ≤ η) := by
  let c := 2*k*d-1
  let N (j : ℕ) := (1+k*d*(A+M*j)^2)*(d*((A+M*j)^2+2))
  let g (j : ℕ) := c.gcd (N j)
  have hkd := Nat.mul_pos hk hd
  have hcpos : 0 < c := by dsimp [c]; rw [mul_assoc]; omega
  have hc : Odd c := ⟨k*d-1, by dsimp [c]; rw [mul_assoc]; omega⟩
  have hN (j : ℕ) : 0 < N j := by dsimp [N]; positivity
  have hg (j : ℕ) : 0 < g j := Nat.gcd_pos_of_pos_left (N j) hcpos
  have hgc (j : ℕ) : g j ∣ c := Nat.gcd_dvd_left _ _
  have hgN (j : ℕ) : g j ∣ N j := Nat.gcd_dvd_right _ _
  apply density_one_unordered_ratio c A M c (fun j => N j/g j) (fun j => c/g j) hc hM
    (fun j => Nat.div_pos (Nat.le_of_dvd (hN j) (hgN j)) (hg j))
    (fun j => Nat.div_dvd_of_dvd (hgc j))
    (fun j => (Nat.coprime_div_gcd_div_gcd (hg j)).symm) _ hη
  intro j q hq hlarge hfactor
  have hdiv : q ∣ N j := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hfactor d) _
  rw [← Nat.div_mul_cancel (hgN j)] at hdiv
  rcases hq.dvd_mul.mp hdiv with h | h
  · exact h
  · have := Nat.le_of_dvd hcpos (h.trans (hgc j))
    omega

#print axioms quadratic_fixed_first_unordered_asymptotic

end ErdosStraus.QuadraticDensity
