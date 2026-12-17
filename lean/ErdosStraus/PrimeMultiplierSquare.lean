import ErdosStraus.PrimeMultiplierFrontier
import ErdosStraus.CubicDiscriminantClasses

namespace ErdosStraus.PrimeMultiplierFrontier

open BinomialShift

/-- If the numerator is a multiple of four and p does not divide the gap,
then the Jacobi character of p must be negative at every successful gap.
The modulus k*j−1 may be composite. -/
theorem jacobi_of_multiplier {k p j : ℕ} (hk : 4 ≤ k) (four : 4 ∣ k)
    (hp : p.Prime) (hj : 0 < j) (cop : p.Coprime (k*j-1)) (hit : AtMultiplier k p j) :
    jacobiSym (p:ℤ) (k*j-1) = -1 := by
  let g := k*j-1
  have pos := Nat.mul_pos (show 0 < k by omega) hj
  have go : Odd g := by
    obtain ⟨t,ht⟩ := four.trans (dvd_mul_right k j)
    exact Nat.odd_iff.mpr (by dsimp [g]; omega)
  have negative (a : ℕ) (ha : a ∣ j) : jacobiSym (-(a:ℤ)) g = -1 := by
    have pa := Nat.pos_of_dvd_of_pos ha hj
    have con : g ≡ 4*a-1 [MOD 4*a] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [show g + 1 = k*j by dsimp [g]; omega, Nat.sub_add_cancel (show 1 ≤ 4*a by omega)]
      exact (Nat.mul_dvd_mul four ha).modEq_zero_nat.trans (dvd_refl _).zero_modEq_nat
    have odd : Odd (4*a-1) := Nat.odd_iff.mpr (by omega)
    exact (jacobi_congr go odd (by simpa using con)).trans (jacobi_last a pa)
  obtain ⟨d,hd,test⟩ := (coprime_gap_iff hk hp hj cop).mp hit
  have positive : jacobiSym (d:ℤ) g = 1 := by
    rw [pow_two] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    rw [Nat.cast_mul, ← neg_mul_neg, jacobiSym.mul_left, negative a ha, negative b hb]
    norm_num
  have cls : (d:ℤ) ≡ (p:ℤ) * -(j:ℤ) [ZMOD (g:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    have div : (g:ℤ) ∣ ((p*j+d:ℕ):ℤ) := by exact_mod_cast test
    convert dvd_neg.mpr div using 1
    push_cast
    ring
  rw [jacobiSym.mod_left' cls, jacobiSym.mul_left, negative j dvd_rfl] at positive
  change jacobiSym (p:ℤ) g = -1
  linarith

/-- A reduced square class at a numerator-four gap excludes its multiplier. -/
theorem square_excludes {p j u : ℕ} (hp : p.Prime) (hj : 0 < j)
    (small : 4*j-1 < p) (hu : u.Coprime (4*j-1)) (cls : p ≡ u^2 [MOD 4*j-1]) :
    ¬AtMultiplier 4 p j := by
  intro hit
  have cop : p.Coprime (4*j-1) := hp.coprime_iff_not_dvd.mpr fun h =>
    small.not_ge (Nat.le_of_dvd (by omega) h)
  have sign := jacobi_of_multiplier le_rfl dvd_rfl hp hj cop hit
  have cls' : (p:ℤ) ≡ (u:ℤ)^2 [ZMOD ((4*j-1:ℕ):ℤ)] := by exact_mod_cast cls
  have gcd : (u:ℤ).gcd (4*j-1:ℕ) = 1 := hu
  rw [jacobiSym.mod_left' cls', jacobiSym.sq_one' gcd] at sign
  norm_num at sign

#print axioms jacobi_of_multiplier
#print axioms square_excludes

end ErdosStraus.PrimeMultiplierFrontier
