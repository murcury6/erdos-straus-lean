import ErdosStraus.SplitPrimeHarmonic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.ScaleRoots

namespace ErdosStraus.SplitPrimePolynomial

open Polynomial NumberField Ideal Finset Filter Topology SplitPrimeHarmonic
open scoped Classical

/-- Reduction from the integers of a number field at a prime ideal whose
absolute norm is the rational prime itself. -/
theorem exists_reduction (K : Type*) [Field K] [NumberField K] {p : ℕ}
    (hp : Good K p) : Nonempty (𝓞 K →+* ZMod p) := by
  classical
  obtain ⟨hp,P,_,_,hN⟩ := hp
  have hn : Nat.card (𝓞 K ⧸ P)=p := hN
  haveI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (hn.trans_ne hp.ne_zero)
  letI : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hN' : Fintype.card (𝓞 K ⧸ P)=p := by simpa [Nat.card_eq_fintype_card] using hn
  exact ⟨(ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp hN').symm.toRingHom.comp (Ideal.Quotient.mk P)⟩

def HasRootAt (F : Polynomial ℤ) (q : ℕ) : Prop :=
  ∃ z : ZMod q, F.eval₂ (Int.castRingHom (ZMod q)) z = 0

/-- An algebraic root, after clearing a fixed integer denominator, gives
a root modulo every sufficiently large degree-one prime of its field. -/
theorem root_of_good (F : Polynomial ℤ) (K : Type*) [Field K] [NumberField K]
    {x : K} (hF : F≠0) (hx : F.eval₂ (Int.castRingHom K) x=0) :
    ∃ B : ℕ, ∀ p : ℕ, B<p → Good K p → HasRootAt F p := by
  have alg : IsAlgebraic ℤ x := ⟨F,hF,hx⟩
  obtain ⟨s,hs,hsx⟩ := alg.exists_integral_multiple
  let b : 𝓞 K := ⟨s • x,hsx⟩
  have hroot : (F.scaleRoots s).eval₂ (Int.castRingHom (𝓞 K)) b=0 := by
    apply RingOfIntegers.coe_injective
    rw [map_zero,Polynomial.hom_eval₂]
    change (F.scaleRoots s).eval₂ (Int.castRingHom K) (s • x)=0
    simpa [zsmul_eq_mul] using (Polynomial.scaleRoots_eval₂_eq_zero (s:=s) (Int.castRingHom K) hx)
  refine ⟨s.natAbs,fun p hcut hp => ?_⟩
  letI : Fact p.Prime := ⟨hp.1⟩
  obtain ⟨g⟩ := exists_reduction K hp
  have hs0 : (s:ZMod p)≠0 := by
    intro hz
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
    have h' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    exact (not_le_of_gt hcut) (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) h')
  have he := congrArg g hroot
  rw [map_zero,Polynomial.hom_eval₂] at he
  have he' : (F.scaleRoots s).eval₂ (Int.castRingHom (ZMod p)) (g b)=0 := by
    convert he using 2; exact Subsingleton.elim _ _
  refine ⟨g b/(s:ZMod p),?_⟩
  have h := Polynomial.scaleRoots_eval₂_mul (p:=F) (Int.castRingHom (ZMod p)) (g b/(s:ZMod p)) s
  change (F.scaleRoots s).eval₂ (Int.castRingHom (ZMod p)) ((s:ZMod p)*(g b/(s:ZMod p))) =
    (s:ZMod p)^F.natDegree * _ at h
  rw [mul_div_cancel_of_imp' (fun h => (hs0 h).elim),he'] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hs0)

/-- For every nonconstant integer polynomial and every fixed finite
cutoff, the reciprocal mass of its root primes is of order log log X.
This also applies to nonmonic, reducible and inseparable reductions. -/
theorem polynomial_root_prime_mass (F : Polynomial ℤ) (hF : 0<F.natDegree) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      Real.log (Real.log X)/(8*(F.natDegree:ℝ)) ≤
        ∑ p∈(range (X+1)).filter (fun p => p.Prime ∧ B<p ∧ HasRootAt F p), (p:ℝ)⁻¹ := by
  classical
  let G := F.map (Int.castRingHom ℚ)
  have hG : G.natDegree=F.natDegree := by
    dsimp [G]; rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  obtain ⟨g,hg,hgG⟩ := Polynomial.exists_irreducible_of_natDegree_pos (hG ▸ hF : 0<G.natDegree)
  letI : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  letI : FiniteDimensional ℚ K := Module.Finite.of_basis pb.basis
  letI : NumberField K := NumberField.of_module_finite ℚ K
  let x := AdjoinRoot.root g
  have hGN : G≠0 := by intro hz; simp [hz] at hG; omega
  have hle : Module.finrank ℚ K ≤ F.natDegree :=
    (pb.finrank.trans (AdjoinRoot.powerBasis_dim hg.ne_zero)).le.trans
      ((Polynomial.natDegree_le_of_dvd hgG hGN).trans_eq hG)
  have hx : G.eval₂ (algebraMap ℚ K) x = 0 := by
    obtain ⟨v,hv⟩ := hgG
    rw [hv,Polynomial.eval₂_mul,show g.eval₂ (algebraMap ℚ K) x=0 from AdjoinRoot.eval₂_root g,zero_mul]
  have hx' : F.eval₂ (Int.castRingHom K) x=0 := by
    have hx' : (F.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ K) x = 0 := hx
    rw [Polynomial.eval₂_map] at hx'
    convert hx' using 2
  obtain ⟨B₀,hroot⟩ := root_of_good F K (by intro hz; simp [hz] at hF) hx'
  let L := max B B₀
  let d := F.natDegree
  have hd : 0<d := hF
  have ht : Tendsto (fun X : ℕ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_good_prime_harmonic_lower K,ht.eventually_ge_atTop 0,
    ht.eventually_ge_atTop (8*(d:ℝ)*(L+1))] with X h hpos hbig
  let S := (range (X+1)).filter fun p => p.Prime ∧ B<p ∧ HasRootAt F p
  have hcut : ∑ p∈range (X+1), term K p ≤ (L+1:ℕ) + (∑ p∈S,(p:ℝ)⁻¹) := by
    have ht' (p : ℕ) (hp : p∈range (X+1)) : term K p ≤
        (if p≤L then (1:ℝ) else 0) + (if p∈S then (p:ℝ)⁻¹ else 0) := by
      by_cases hgood : Good K p
      · simp only [term,if_pos hgood]
        by_cases hl : p≤L
        · rw [if_pos hl]
          have hi : (p:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast hgood.1.one_le)
          exact hi.trans (le_add_of_nonneg_right (by split <;> positivity))
        · have hm : p∈S := mem_filter.mpr ⟨hp,hgood.1,((le_max_left ..).trans_lt (by omega : L<p)),
            hroot p ((le_max_right ..).trans_lt (by omega : L<p)) hgood⟩
          rw [if_neg hl,if_pos hm,zero_add]
      · simp only [term,if_neg hgood]
        split_ifs <;> positivity
    have hi := Finset.sum_le_sum ht'
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hi
    have hsub : ((range (X+1)).filter fun p => p≤L) ⊆ range (L+1) :=
      fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    have hsub' : ((range (X+1)).filter fun p => p∈S) = S := by
      ext p; simp [S]
    rw [hsub'] at hi
    exact hi.trans (add_le_add_right (by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)) _)
  have hsmall : Real.log (Real.log X)/(4*(d:ℝ)) ≤ Real.log (Real.log X)/(4*(Module.finrank ℚ K:ℝ)) := by
    exact div_le_div_of_nonneg_left hpos (by have := Module.finrank_pos (R:=ℚ) (M:=K); positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))
  have hfin := hsmall.trans (h.trans hcut)
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  change Real.log (Real.log X)/(4*(d:ℝ)) ≤ (L+1:ℕ) + (∑ p∈S,(p:ℝ)⁻¹) at hfin
  rw [div_le_iff₀ (by positivity)] at hfin ⊢
  push_cast at hfin hbig
  nlinarith only [hfin,hbig]

#print axioms polynomial_root_prime_mass

end ErdosStraus.SplitPrimePolynomial
