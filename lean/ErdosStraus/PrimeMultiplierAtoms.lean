import ErdosStraus.PrimeMultiplierTriangle
import ErdosStraus.PrimeMultiplierLaw

namespace ErdosStraus.PrimeMultiplierAtoms

open Finset Filter PrimeMultiplierLaw PrimeMultiplierFrontier PrimeDensityDiagonal
open PrimePositionResidueDensity
open scoped Topology Classical

/-- Prime inputs suffice at every fixed numerator and exact number of terms. -/
theorem prime_reduction_iff (k s : ℕ) :
    (∀ n : ℕ, 2≤n → Egyptian k n s) ↔ (∀ p : ℕ, p.Prime → Egyptian k p s) := by
  refine ⟨fun h p hp => h p hp.two_le,?_⟩
  intro h n hn
  exact egyptian_of_dvd (by omega) (Nat.minFac_dvd n) (h _ (Nat.minFac_prime (by omega)))

private theorem hit_mono {K B C p : ℕ} (le : B≤C) (h : Hit K B p) : Hit K C p := by
  obtain ⟨t,ht,sol⟩ := h
  exact ⟨t,mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans le⟩,sol⟩

/-- The least common product is exactly B+1. -/
def First (K B p : ℕ) : Prop := Hit K (B+1) p ∧ ¬Hit K B p

private theorem mass (P : ℕ → Prop) (X : ℕ) :
    primeShare P X = ((sample P X).card : ℝ) / (((range X).filter Nat.Prime).card : ℝ) := by
  have h : {p : ℕ | p<X ∧ p.Prime ∧ P p} = ↑(sample P X) := by ext p; simp [sample]
  simp [primeShare,h]

/-- Exact probability mass of an individual first successful common product. -/
theorem first_law (K B M a : ℕ) (hm : 0<M) :
    Tendsto (primeShare (fun p => p ≡ a [MOD M] ∧ First K B p)) atTop
      (𝓝 (tail K B M a - tail K (B+1) M a)) := by
  apply ((fixed_tail K B M a hm).sub (fixed_tail K (B+1) M a hm)).congr
  intro X
  let A := sample (fun p => p ≡ a [MOD M] ∧ ¬Hit K B p) X
  let S := sample (fun p => p ≡ a [MOD M] ∧ ¬Hit K (B+1) p) X
  have incl : S⊆A := by
    intro p hp
    simp only [S,A,sample,mem_filter,mem_range] at hp ⊢
    exact ⟨hp.1,hp.2.1,hp.2.2.1,fun h => hp.2.2.2 (hit_mono (by omega) h)⟩
  have eq : sample (fun p => p ≡ a [MOD M] ∧ First K B p) X = A \ S := by
    ext p
    simp only [First,A,S,sample,mem_sdiff,mem_filter,mem_range]
    tauto
  simp only [mass,←sub_div,eq]
  apply congrArg fun v : ℝ => v / (((range X).filter Nat.Prime).card : ℝ)
  change (A.card:ℝ) - S.card = _
  rw [card_sdiff_of_subset incl,Nat.cast_sub (card_le_card incl)]

/-- A reduced progression certifying an exact first product contributes
at least its full prime density to the atom at that product. -/
theorem atom_of_class {K B M a D r : ℕ} (hm : 0<M) (hd : 0<D) (hr : r.Coprime D)
    (cert : ∀ p : ℕ, p.Prime → p ≡ r [MOD D] → p ≡ a [MOD M] ∧ First K B p) :
    1/(D.totient:ℝ) ≤ tail K B M a - tail K (B+1) M a := by
  have lim := PrimePositionCRTProduct.unrestricted D r hd (Nat.coprime_one_right _) hr
  simp only [true_and] at lim
  apply le_of_tendsto_of_tendsto' lim (first_law K B M a hm)
  intro X
  simp only [mass]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  simp only [sample,mem_filter,mem_range] at hp ⊢
  exact ⟨hp.1,hp.2.1,cert p hp.2.1 hp.2.2⟩

/-- At every admissible prime edge the *full* first-product distribution
has a jump at least the reciprocal totient of the constructed modulus. -/
theorem prime_edge_atom {K M q : ℕ} (hk : 4≤K) (hm : 0<M) (hq : q.Prime)
    (mq : M<q) (compatible : ∀ k∈Icc 4 K, k∣q+1) :
    1/((triangleModulus M q).totient:ℝ) ≤ tail K q M 1-tail K (q+1) M 1 := by
  obtain ⟨r,hd,hr,cert⟩ := triangle_progression hm hq mq
  apply atom_of_class hm hd hr
  intro p hp eq
  obtain ⟨_,base,run⟩ := cert p hp eq
  refine ⟨base,⟨q+1,mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩,?_⟩
  · intro k h
    have d := compatible k h
    have kp := (mem_Icc.mp h).1
    have jpos := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos q) d) (by omega : 0<k)
    have prod := Nat.mul_div_cancel' d
    exact ⟨d,(run k _ kp jpos prod.le).mpr prod⟩
  · rintro ⟨t,ht,sol⟩
    obtain ⟨d,s⟩ := sol 4 (mem_Icc.mpr ⟨le_rfl,hk⟩)
    obtain ⟨tpos,tle⟩ := mem_Icc.mp ht
    have prod := Nat.mul_div_cancel' d
    have jp := Nat.div_pos (Nat.le_of_dvd tpos d) (by decide : 0<4)
    have := (run 4 _ le_rfl jp (by omega)).mp s
    omega

#print axioms prime_reduction_iff
#print axioms first_law
#print axioms atom_of_class
#print axioms prime_edge_atom

end ErdosStraus.PrimeMultiplierAtoms
