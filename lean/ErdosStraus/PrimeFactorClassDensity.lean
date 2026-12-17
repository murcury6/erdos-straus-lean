import ErdosStraus.QuadraticDensity

namespace ErdosStraus.PrimeFactorClassDensity

open QuadraticDensity

/-- In each fixed arithmetic progression of inputs, almost all terms have
L distinct prime divisors in any prescribed reduced class above any cutoff. -/
theorem many_prime_divisors_in_progression {D a : ℕ} (hD : 0<D) (ha : a.Coprime D)
    (B L A M : ℕ) (hM : 0<M) :
    DensityOne (fun j => ∃ S : Finset ℕ, S.card=L ∧
      ∀ p∈S, p.Prime ∧ p ≡ a [MOD D] ∧ B<p ∧ p∣A+M*j) := by
  have res : (a%D).Coprime D := ((show (a%D) ≡ a [MOD D] from Nat.mod_mod ..).gcd_eq).trans ha
  apply density_one_many_local_witnesses _ D (a%D) (max B M) L hD (Nat.mod_lt a hD) res
  intro p hp con large
  have hm : M<p := (le_max_right B M).trans_lt large
  have cop := (hp.coprime_iff_not_dvd.mpr (fun d => hm.not_ge (Nat.le_of_dvd hM d))).symm
  letI : NeZero p := ⟨hp.ne_zero⟩
  let r : ZMod p := -(A:ZMod p)*(M:ZMod p)⁻¹
  refine ⟨r.val,fun j hj => ⟨hp,con,(le_max_left B M).trans_lt large,?_⟩⟩
  have hj' : (j:ZMod p)=r := ((ZMod.natCast_eq_natCast_iff j r.val p).mpr hj).trans
    (ZMod.natCast_zmod_val r)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hj']
  calc
    (A:ZMod p)+M*r = A-A*((M:ZMod p)*(M:ZMod p)⁻¹) := by dsimp [r]; ring
    _ = 0 := by rw [ZMod.coe_mul_inv_eq_one M cop]; simp

/-- Density one here is natural density among all nonnegative integers. -/
theorem many_prime_divisors {D a : ℕ} (hD : 0<D) (ha : a.Coprime D) (B L : ℕ) :
    DensityOne (fun n => ∃ S : Finset ℕ, S.card=L ∧
      ∀ p∈S, p.Prime ∧ p ≡ a [MOD D] ∧ B<p ∧ p∣n) := by
  simpa using many_prime_divisors_in_progression hD ha B L 0 1 (by decide)

#print axioms many_prime_divisors_in_progression
#print axioms many_prime_divisors

end ErdosStraus.PrimeFactorClassDensity
