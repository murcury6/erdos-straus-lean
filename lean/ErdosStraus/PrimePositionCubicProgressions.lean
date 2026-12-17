import ErdosStraus.PrimePositionCubicSymmetry
import ErdosStraus.FourPrimeTypeIDensity
import ErdosStraus.PrimeDensityDiagonal
import ErdosStraus.PrimePositionSimpleFactors

namespace ErdosStraus.PrimePositionCubicProgressions

open Finset Filter PrimePositionCounts PrimePositionCubicSymmetry FourPrimeTypeIDensity
open SieveCutoff
open scoped Classical

/-- The ratio concerns actual increasing pairs at the second possible
denominator for a prime congruent to one modulo four. -/
def balancedSeven (p : ℕ) : Prop :=
  typeICount 4 p (p/4+2)=2*typeIICount 4 p (p/4+2)

/-- A prime in the class two modulo seven occurs exactly once in the shift. -/
def HasCubicMark (p : ℕ) : Prop :=
  ∃ q∈marked p 7 7 2 7, ¬q^2∣p+7

private theorem cast_seven {p : ℕ} {r : ℕ} (he : p%7=r) : (p:ZMod 7)=(r:ℕ) := by
  rw [← ZMod.natCast_mod p 7,he]

/-- The prime two itself gives the cubic symmetry in both reduced classes. -/
theorem balanced_on_two_progressions {p : ℕ} (hp : p.Prime) (hr : p%112=65 ∨ p%112=81) :
    balancedSeven p := by
  have p7 : p%7=2 ∨ p%7=4 := by omega
  have pr : (p:ZMod 7)=1 ∨ (p:ZMod 7)=2 ∨ (p:ZMod 7)=4 := by
    rcases p7 with h|h
    · exact Or.inr (Or.inl (cast_seven h))
    · exact Or.inr (Or.inr (cast_seven h))
  let x := p/4+2
  have he : 4*x=p+7 := by dsimp [x]; omega
  have hx : x≠0 := by dsimp [x]; omega
  have h2 : 2∣x := by dsimp [x]; omega
  have h4 : ¬2^2∣x := by dsimp [x]; omega
  apply gap_seven_type_ratio hp (by decide : 2≤4) (by omega) he
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hx⟩) _ (Or.inl rfl) pr
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization hx (k:=1)).mp (by simpa using h2)
  have upper := mt (Nat.prime_two.pow_dvd_iff_le_factorization hx (k:=2)).mpr h4
  omega

/-- Each of the two progressions contains arbitrarily large balanced primes. -/
theorem arbitrarily_large_balanced_in_class (r : ℕ) (hr : r=65 ∨ r=81) (N : ℕ) :
    ∃ p>N, p.Prime ∧ p%112=r ∧ balancedSeven p := by
  have hu : IsUnit (r : ZMod 112) := (ZMod.isUnit_iff_coprime ..).mpr (by
    rcases hr with rfl|rfl <;> decide)
  obtain ⟨p,hpN,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu N
  have hpr : p%112=r := by
    have hd := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : r<112)] at hd
    exact hd
  exact ⟨p,hpN,hp,hpr,balanced_on_two_progressions hp (by omega)⟩

theorem sevenWitness_of_mark {p : ℕ} (hp4 : p%4=1) (h : HasCubicMark p) :
    ∃ q∈(p/4+2).primeFactors, (p/4+2).factorization q=1 ∧ (q:ZMod 7)=2 := by
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨hq,hq7,qr⟩ := mem_filter.mp hq
  obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
  let x := p/4+2
  have hx : x≠0 := by dsimp [x]; omega
  have he : 4*x=p+7 := by dsimp [x]; omega
  rw [←he] at hd
  have hdx := (hprime.dvd_mul.mp hd).resolve_left
    (fun h => (Nat.le_of_dvd (by decide : 0<4) h).not_gt (by omega))
  have hnx : ¬q^2∣x := fun h => hn (he ▸ dvd_mul_of_dvd_right h 4)
  have first := (hprime.pow_dvd_iff_le_factorization hx (k:=1)).mp (by simpa using hdx)
  have second := mt (hprime.pow_dvd_iff_le_factorization hx (k:=2)).mpr hnx
  have val : x.factorization q=1 := le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge second)) first
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hprime,hdx,hx⟩,val,cast_seven qr⟩

/-- Failure of the 2:1 identity on the nonzero square residues modulo seven. -/
def exceptionalSeven (p : ℕ) : Prop :=
  7<p ∧ p%4=1 ∧ (p%7=1 ∨ p%7=2 ∨ p%7=4) ∧ ¬balancedSeven p

/-- For any δ strictly below 1/192, only O(X/log^(1+δ) X) primes
lack a simple prime factor in the specified cubic residue class. -/
theorem few_unmarked_primes
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ¬HasCubicMark p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) := by
  exact PrimePositionSimpleFactors.few_without_simple 7 7 2 7 (by decide) le_rfl
    (by decide) (by decide) (by decide) δ hδ (by
      rw [show Nat.totient 7=6 by decide]
      norm_num at *
      exact hδ')

theorem few_exceptions_of_mark {E : ℕ → Prop} (hE : ∀ p, p.Prime → E p → ¬HasCubicMark p)
    (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ E p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) := by
  filter_upwards [few_unmarked_primes δ hδ hδ'] with X h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset fun p hp => mem_range.mpr hp.1)
  rintro p ⟨hpX,hp,hbad⟩
  exact ⟨hpX,hp,hE p hp hbad⟩

/-- A property that can occur only in the absence of a simple cubic factor
has relative density zero among all primes. -/
theorem primeShare_zero_of_mark {E : ℕ → Prop} (hE : ∀ p, p.Prime → E p → ¬HasCubicMark p) :
    Tendsto (PrimeDensityDiagonal.primeShare E) atTop (nhds 0) := by
  let δ : ℝ := 1/384
  have hδ : 0<δ := by norm_num [δ]
  have count := few_exceptions_of_mark hE δ hδ (by norm_num [δ])
  exact PrimePositionSimpleFactors.zero_of_few hδ count

private theorem exceptional_has_no_mark (p : ℕ) (hp : p.Prime) (h : exceptionalSeven p) :
    ¬HasCubicMark p := by
  rintro hm
  obtain ⟨hp7,hp4,pr,bad⟩ := h
  obtain ⟨q,hq,val,qr⟩ := sevenWitness_of_mark hp4 hm
  have pr' : (p:ZMod 7)=1 ∨ (p:ZMod 7)=2 ∨ (p:ZMod 7)=4 := by
    rcases pr with he|he|he
    · exact Or.inl (cast_seven he)
    · exact Or.inr (Or.inl (cast_seven he))
    · exact Or.inr (Or.inr (cast_seven he))
  exact bad (gap_seven_type_ratio hp (by decide : 2≤4) hp7 (by omega) hq val (Or.inl qr) pr')

/-- Only a power-logarithmically sparse set of square-residue primes
can violate the exact identity at gap seven. -/
theorem few_unbalanced_square_primes (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1/192) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ exceptionalSeven p}:ℝ)
      ≤ 7*X*(Real.log X)^(-(1+δ)) :=
  few_exceptions_of_mark exceptional_has_no_mark δ hδ hδ'

theorem unbalanced_square_primes_density_zero :
    Tendsto (PrimeDensityDiagonal.primeShare exceptionalSeven) atTop (nhds 0) :=
  primeShare_zero_of_mark exceptional_has_no_mark

#print axioms sevenWitness_of_mark
#print axioms few_unmarked_primes
#print axioms few_exceptions_of_mark
#print axioms primeShare_zero_of_mark
#print axioms balanced_on_two_progressions
#print axioms arbitrarily_large_balanced_in_class
#print axioms few_unbalanced_square_primes
#print axioms unbalanced_square_primes_density_zero

end ErdosStraus.PrimePositionCubicProgressions
