import ErdosStraus.PrimePositionFlatTail

namespace ErdosStraus.PrimePositionFlatExcess

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasProgression
open PrimePositionThreePowerTower PrimePositionFlatCells PrimePositionFlatTail PrimePositionElevenBridge
open scoped Classical Topology

/-- Among primes whose observed ratio is flat, the exponent at 13 exceeds
its minimum for the observed 7-exponent by at least d. -/
def above (t N n d p : ℕ) : Prop := flat t N n p ∧ ∃ x : ℕ,
  base N*x=p+gap t ∧ n+cutoff n (x.factorization 7-n)+d≤x.factorization 13

/-- Fix the first valuation, without imposing any extra test at 13. -/
def first (t N n i : ℕ) : ℕ→Prop := cell t N (n+i) 0 true

private theorem unique {N t p x y : ℕ} (e : base N*x=p+gap t) (f : base N*y=p+gap t) : x=y :=
  Nat.eq_of_mul_eq_mul_left (by unfold base; positivity) (e.trans f.symm)

private theorem cutoff_zero {n i : ℕ} (big : stop n ≤ i) : cutoff n i=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [cutoff_le]
  unfold stop at big
  nlinarith only [big]

private theorem threshold {t N n p x : ℕ} (en : 0<N) (hn : 0<n) (law : towerLaw t 4 91 N p)
    (pc : p%3=2) (e : base N*x=p+gap t) :
    flat t N n p ↔ n≤x.factorization 7 ∧ n+cutoff n (x.factorization 7-n)≤x.factorization 13 := by
  rw [flat_iff en hn law]
  constructor
  · rintro (⟨i,_,_,y,f,a,b⟩|⟨_,y,f,a,b⟩) <;> have eq := unique e f <;> subst y
    · change x.factorization 7=n+i at a
      simp [a,b]
    · change n+stop n≤x.factorization 7 at a
      rw [cutoff_zero (by omega : stop n≤x.factorization 7-n)]
      omega
  · rintro ⟨lo,hi⟩
    by_cases small : x.factorization 7-n<stop n
    · exact Or.inl ⟨_,small,pc,x,e,by simp; omega,hi⟩
    · exact Or.inr ⟨pc,x,e,by simp; omega,by omega⟩

private theorem above_iff {t N n d p : ℕ} (en : 0<N) (hn : 0<n) (law : towerLaw t 4 91 N p) :
    above t N n d p ↔ p%3=2 ∧ ∃ x : ℕ, base N*x=p+gap t ∧ n≤x.factorization 7 ∧
      n+cutoff n (x.factorization 7-n)+d≤x.factorization 13 := by
  constructor
  · rintro ⟨flatp,x,e,h⟩
    exact ⟨flatp.1,x,e,((threshold en hn law flatp.1 e).mp flatp).1,h⟩
  · rintro ⟨pc,x,e,lo,hi⟩
    exact ⟨(threshold en hn law pc e).mpr ⟨lo,by omega⟩,x,e,hi⟩

private theorem fixed_cells {t N n d i p : ℕ} (en : 0<N) (hn : 0<n) (law : towerLaw t 4 91 N p) :
    (above t N n d p ∧ first t N n i p) ↔ cell t N (n+i) (n+cutoff n i+d) true p := by
  rw [above_iff en hn law]
  constructor
  · rintro ⟨⟨pc,x,e,_,hi⟩,_,y,f,a,_⟩
    have eq := unique e f
    subst y
    change x.factorization 7=n+i at a
    exact ⟨pc,x,e,a,by simpa [a] using hi⟩
  · rintro ⟨pc,x,e,a,b⟩
    change x.factorization 7=n+i at a
    exact ⟨⟨pc,x,e,by omega,by simpa [a] using b⟩,pc,x,e,a,Nat.zero_le _⟩

private theorem first_density (t N n i d : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (primeShare (fun p => above t N n d p ∧ first t N n i p)) atTop
      (𝓝 ((eligibleMass N*stripMass n i)/(13:ℝ)^d)) := by
  apply transfer (Q:=cell t N (n+i) (n+cutoff n i+d) true) _
    (tower_density_zero t 4 91 N (by decide) (by decide))
    (fun p hp ok => fixed_cells en hn (by by_contra bad; exact ok ⟨hp,bad⟩))
  convert cell_density t N (n+i) (n+cutoff n i+d) en true using 2
  simp [stripMass,pow_add]
  ring

private theorem eligible_pos (N : ℕ) : 0<eligibleMass N := by
  have bp : 0<base N := by unfold base; positivity
  have φ : (0:ℝ)<(base N).totient := by exact_mod_cast Nat.totient_pos.mpr bp
  unfold eligibleMass
  positivity

/-- At every possible first valuation, conditioning on the actual flat
count ratio leaves the same geometric excess at the second prime. -/
theorem conditional_excess_fixed (t N n i d : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (relative (fun p => above t N n d p ∧ first t N n i p)
      (fun p => flat t N n p ∧ first t N n i p)) atTop (𝓝 (1/(13:ℝ)^d)) := by
  have den : Tendsto (primeShare (fun p => flat t N n p ∧ first t N n i p)) atTop
      (𝓝 (eligibleMass N*stripMass n i)) := by
    apply transfer (Q:=fun p => above t N n 0 p ∧ first t N n i p)
      (by simpa using first_density t N n i 0 en hn)
      (tower_density_zero t 4 91 N (by decide) (by decide))
    intro p hp ok
    have law : towerLaw t 4 91 N p := by by_contra bad; exact ok ⟨hp,bad⟩
    apply and_congr_left
    intro _
    refine ⟨fun h => ?_,And.left⟩
    have h' := h
    obtain ⟨pc,x,e,_⟩ := h'
    have ht := (threshold en hn law pc e).mp h
    exact (above_iff en hn law).mpr ⟨pc,x,e,ht.1,by simpa using ht.2⟩
  have sm : 0<stripMass n i := by unfold stripMass; positivity
  have pos := mul_pos (eligible_pos N) sm
  convert relative_limit pos.ne' (first_density t N n i d en hn) den using 2
  field_simp [(eligible_pos N).ne', sm.ne']

private def band (t N n d i : ℕ) := cell t N (n+i) (n+cutoff n i+d) true

private theorem bands (t N n d K : ℕ) (en : 0<N) :
    Tendsto (primeShare (fun p => ∃ i<K,band t N n d i p)) atTop
      (𝓝 ((eligibleMass N/(13:ℝ)^d) * ∑ i∈range K,stripMass n i)) := by
  induction K with
  | zero =>
    have eq : primeShare (fun p => ∃ i<0,band t N n d i p)=fun _=>0 := by funext X; simp [primeShare]
    rw [eq,sum_range_zero,mul_zero]
    exact tendsto_const_nhds
  | succ K ih =>
    have eq : (fun p => ∃ i<K+1,band t N n d i p)=
        fun p => (∃ i<K,band t N n d i p) ∨ band t N n d K p := by
      funext p; apply propext
      constructor
      · rintro ⟨i,hi,h⟩
        rcases Nat.lt_or_eq_of_le (by omega : i≤K) with lt|rfl
        · exact Or.inl ⟨i,lt,h⟩
        · exact Or.inr h
      · rintro (⟨i,hi,h⟩|h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨K,by omega,h⟩
    rw [eq,Finset.sum_range_succ,mul_add]
    apply add_disjoint ih
    · convert cell_density t N (n+K) (n+cutoff n K+d) en true using 2
      simp [stripMass,pow_add]
      ring
    · rintro p ⟨i,hi,_,x,e,a,_⟩ ⟨_,y,f,b,_⟩
      have eq := unique e f
      subst y
      change x.factorization 7=n+i at a
      change x.factorization 7=n+K at b
      omega

private theorem staircase {t N n d p : ℕ} (en : 0<N) (hn : 0<n) (law : towerLaw t 4 91 N p) :
    above t N n d p ↔ (∃ i<stop n,band t N n d i p) ∨ cell t N (n+stop n) (n+d) false p := by
  rw [above_iff en hn law]
  constructor
  · rintro ⟨pc,x,e,lo,hi⟩
    let i := x.factorization 7-n
    by_cases small : i<stop n
    · exact Or.inl ⟨i,small,pc,x,e,by simp [i]; omega,hi⟩
    · have z := cutoff_zero (by omega : stop n ≤ i)
      change n+cutoff n i+d≤x.factorization 13 at hi
      rw [z,add_zero] at hi
      exact Or.inr ⟨pc,x,e,by simp; dsimp [i] at small; omega,hi⟩
  · rintro (⟨i,_,pc,x,e,a,b⟩|⟨pc,x,e,a,b⟩)
    · change x.factorization 7=n+i at a
      exact ⟨pc,x,e,by omega,by simpa [a] using b⟩
    · change n+stop n≤x.factorization 7 at a
      have z := cutoff_zero (by omega : stop n≤x.factorization 7-n)
      exact ⟨pc,x,e,by omega,by simpa [z] using b⟩

theorem above_density (t N n d : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (primeShare (above t N n d)) atTop (𝓝 ((eligibleMass N*tailMass n)/(13:ℝ)^d)) := by
  apply transfer (Q:=fun p => (∃ i<stop n,band t N n d i p) ∨ cell t N (n+stop n) (n+d) false p) _
    (tower_density_zero t 4 91 N (by decide) (by decide))
    (fun p hp good => staircase en hn (by by_contra bad; exact good ⟨hp,bad⟩))
  have tail := cell_density t N (n+stop n) (n+d) en false
  have H := add_disjoint (bands t N n d (stop n) en) tail (by
    rintro p ⟨i,hi,_,x,e,a,_⟩ ⟨_,y,f,b,_⟩
    have eq := unique e f
    subst y
    change n+stop n≤x.factorization 7 at b
    change x.factorization 7=n+i at a
    omega)
  convert H using 2
  simp [tailMass,pow_add]
  ring

/-- The geometric law remains exact after averaging over every possible
7-exponent, for every flatness threshold and every ternary gap. -/
theorem conditional_excess (t N n d : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (relative (above t N n d) (flat t N n)) atTop (𝓝 (1/(13:ℝ)^d)) := by
  have tailpos : 0<tailMass n := by
    unfold tailMass
    apply add_pos_of_nonneg_of_pos
    · apply Finset.sum_nonneg
      intro i _
      unfold stripMass
      positivity
    · positivity
  have pos := mul_pos (eligible_pos N) tailpos
  convert relative_limit pos.ne' (above_density t N n d en hn) (flat_density t N n en hn) using 2
  field_simp [(eligible_pos N).ne', tailpos.ne']

#print axioms conditional_excess_fixed
#print axioms above_density
#print axioms conditional_excess
end ErdosStraus.PrimePositionFlatExcess
