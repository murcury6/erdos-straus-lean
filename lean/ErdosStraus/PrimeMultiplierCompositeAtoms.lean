import ErdosStraus.PrimeMultiplierAtoms
import ErdosStraus.PrimeMultiplierComposite

namespace ErdosStraus.PrimeMultiplierCompositeAtoms

open Finset Filter PrimeMultiplierAtoms PrimeMultiplierLaw PrimeDensityDiagonal
open scoped Topology Classical

/-- Finite prefixes of a certified progression do not affect the lower
bound on the limiting probability of an exact first successful product. -/
theorem atom_of_eventual_class {K B M a D r N : ℕ} (hm : 0<M) (hd : 0<D) (hr : r.Coprime D)
    (cert : ∀ p : ℕ, p.Prime → N<p → p ≡ r [MOD D] → p ≡ a [MOD M] ∧ First K B p) :
    1/(D.totient:ℝ) ≤ tail K B M a - tail K (B+1) M a := by
  have lim := PrimePositionCRTProduct.unrestricted D r hd (Nat.coprime_one_right _) hr
  simp only [true_and] at lim
  have restricted := PrimePositionResidueDensity.transfer (P:=fun p => p ≡ r [MOD D] ∧ N<p)
    lim (prefix_zero N) (fun p _ big => by simp [show N<p by omega])
  apply le_of_tendsto_of_tendsto' restricted (first_law K B M a hm)
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hx,hp,pc,big⟩
  exact ⟨hx,hp,cert p hp big pc⟩

/-- For each admissible fixed cofactor r there are arbitrarily large
primes q for which rq+1 receives positive mass, even in p=1 modulo M. -/
theorem unbounded_composite_atoms {K M r : ℕ} (hK : 4≤K) (hM : 0<M)
    (hr : 1<r) (small : r<PrimeMultiplierFrontier.searchLcm K)
    (rc : r.Coprime (PrimeMultiplierFrontier.searchLcm K)) (B : ℕ) :
    ∃ q : ℕ, B<q ∧ q.Prime ∧
      tail K (r*q+1) M 1 < tail K (r*q) M 1 := by
  obtain ⟨q,big,prime,D,a,hd,ha,cert⟩ :=
    PrimeMultiplierFrontier.unbounded_composite_progressions hK hM hr small rc B
  have atom := atom_of_eventual_class (K:=K) (B:=r*q) (M:=M) (a:=1) hM hd ha
    (fun p hp large eq => by
      obtain ⟨base,early,late⟩ := cert p hp large eq
      exact ⟨base,late,early⟩)
  have positive : 0<(1:ℝ)/D.totient := by
    exact one_div_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hd))
  exact ⟨q,big,prime,by linarith⟩

#print axioms atom_of_eventual_class
#print axioms unbounded_composite_atoms

end ErdosStraus.PrimeMultiplierCompositeAtoms
