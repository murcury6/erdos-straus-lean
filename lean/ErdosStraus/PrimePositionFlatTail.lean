import ErdosStraus.PrimePositionFlatCells
import ErdosStraus.PrimePositionElevenBridge

namespace ErdosStraus.PrimePositionFlatTail

open Filter Finset PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionFlatCells
open PrimePositionBiasProgression PrimePositionObservedSpectrum PrimePositionThreePowerTower
open scoped Topology Classical

def stop (n : ℕ) := 2*n*(n+1)
def cutoff (n i : ℕ) := (4*n*(n+1)+2*i)/(2*(2*i+1))

theorem cutoff_le (n i j : ℕ) : cutoff n i≤j ↔ 4*n*(n+1)≤(2*i+1)*(2*j+1) := by
  rw [cutoff,←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

private def ratio (a b : ℕ) : ℚ := (1+2/(2*(a:ℚ)+1))*(1+2/(2*(b:ℚ)+1))

private theorem tail_iff (n a b : ℕ) (hn : 0<n) : ratio a b≤1+1/(n:ℚ) ↔
    ∃ i j : ℕ, a=n+i ∧ b=n+j ∧ cutoff n i≤j := by
  have np : (0:ℚ)<n := by exact_mod_cast hn
  have one {a b : ℕ} (h : ratio a b≤1+1/(n:ℚ)) : n≤a := by
    have ha : (0:ℚ)<2*a+1 := by positivity
    have hb : (0:ℚ)<2*b+1 := by positivity
    have le : 1+2/(2*(a:ℚ)+1)≤ratio a b := by
      dsimp [ratio]
      exact le_mul_of_one_le_right (by positivity) (by linarith [div_pos (by norm_num : (0:ℚ)<2) hb])
    have z : 2/(2*(a:ℚ)+1)≤1/(n:ℚ) := by linarith [le.trans h]
    have v := (div_le_div_iff₀ ha np).mp z
    have : 2*n≤2*a+1 := by exact_mod_cast (show (2:ℚ)*n≤2*a+1 by linarith)
    omega
  have shifted (i j : ℕ) : ratio (n+i) (n+j)≤1+1/(n:ℚ) ↔ cutoff n i≤j := by
    rw [cutoff_le]
    unfold ratio
    push_cast
    have a : (0:ℚ)<2*((n:ℚ)+i)+1 := by positivity
    have b : (0:ℚ)<2*((n:ℚ)+j)+1 := by positivity
    constructor
    · intro h
      field_simp [a.ne',b.ne',np.ne',a,b,np] at h
      exact_mod_cast (show 4*(n:ℚ)*(n+1)≤(2*i+1)*(2*(j:ℚ)+1) by linarith only [h])
    · intro h
      have h' : 4*(n:ℚ)*(n+1)≤(2*i+1)*(2*(j:ℚ)+1) := by exact_mod_cast h
      field_simp [a.ne',b.ne',np.ne',a,b,np]
      linarith only [h']
  constructor
  · intro h
    have ha := one h
    have hb := one (a:=b) (b:=a) (by simpa [ratio,mul_comm] using h)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
    exact ⟨i,j,rfl,rfl,(shifted i j).mp h⟩
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact (shifted i j).mpr h

def flat (t N n p : ℕ) : Prop := p%3=2 ∧ ∃ x : ℕ, base N*x=p+gap t ∧
  observed 91 N p x 1≤1+1/(n:ℚ)

private def strip (t N n i : ℕ) := cell t N (n+i) (n+cutoff n i) true
private def rest (t N n : ℕ) := cell t N (n+stop n) n false

/-- A finite disjoint staircase of prime congruence conditions recognizes
every threshold even though the endpoint valuations have unbounded support. -/
theorem flat_iff {t N n p : ℕ} (en : 0<N) (hn : 0<n) (law : towerLaw t 4 91 N p) :
    flat t N n p ↔ (∃ i<stop n, cell t N (n+i) (n+cutoff n i) true p) ∨
      cell t N (n+stop n) n false p := by
  have val {x : ℕ} (pc : p%3=2) (e : base N*x=p+gap t) :
      observed 91 N p x 1≤1+1/(n:ℚ) ↔
      ∃ i j : ℕ, x.factorization 7=n+i ∧ x.factorization 13=n+j ∧ cutoff n i≤j := by
    have R : Row t 91 N p x := ⟨by decide,pc,e,law⟩
    rw [observed_eq_readout R en,readout_one]
    exact tail_iff n _ _ hn
  constructor
  · rintro ⟨pc,x,e,h⟩
    obtain ⟨i,j,a,b,le⟩ := (val pc e).mp h
    by_cases hi : i<stop n
    · exact Or.inl ⟨i,hi,pc,x,e,a,by omega⟩
    · exact Or.inr ⟨pc,x,e,by simp; omega,by omega⟩
  · rintro (⟨i,hi,pc,x,e,a,b⟩|⟨pc,x,e,a,b⟩)
    · change x.factorization 7=n+i at a
      exact ⟨pc,x,e,(val pc e).mpr ⟨i,x.factorization 13-n,a,by omega,by omega⟩⟩
    · change n+stop n≤x.factorization 7 at a
      let i := x.factorization 7-n
      have hi : stop n ≤ i := by dsimp [i]; omega
      have cz : cutoff n i≤0 := by
        rw [cutoff_le]
        dsimp [stop] at hi
        nlinarith only [hi]
      exact ⟨pc,x,e,(val pc e).mpr ⟨i,x.factorization 13-n,by dsimp [i]; omega,by omega,by omega⟩⟩

noncomputable def stripMass (n i : ℕ) : ℝ :=
  (1-1/7:ℝ)/((7:ℝ)^(n+i)*13^(n+cutoff n i))

noncomputable def tailMass (n : ℕ) : ℝ :=
  (∑ i∈range (stop n),stripMass n i) + 1/((7:ℝ)^(n+stop n)*13^n)

private theorem strip_sub {t N n i p : ℕ} (h : strip t N n i p) :
    ∃ x : ℕ, base N*x=p+gap t ∧ x.factorization 7=n+i := by
  obtain ⟨_,x,e,a,_⟩ := h
  exact ⟨x,e,a⟩

private theorem unique_endpoint {N x y p h : ℕ} (a : base N*x=p+h) (b : base N*y=p+h) : x=y :=
  Nat.eq_of_mul_eq_mul_left (by unfold base; positivity) (a.trans b.symm)

private theorem strips_density (t N n K : ℕ) (en : 0<N) :
    Tendsto (primeShare (fun p => ∃ i<K,strip t N n i p)) atTop
      (𝓝 (eligibleMass N * ∑ i∈range K,stripMass n i)) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,mul_zero]
    have eq : primeShare (fun p => ∃ i<0,strip t N n i p)=fun _=>0 := by funext X; simp [primeShare]
    rw [eq]; exact tendsto_const_nhds
  | succ K ih =>
    have equiv : (fun p => ∃ i<K+1,strip t N n i p)=
        fun p => (∃ i<K,strip t N n i p) ∨ strip t N n K p := by
      funext p; apply propext
      constructor
      · rintro ⟨i,hi,h⟩
        rcases Nat.lt_or_eq_of_le (by omega : i≤K) with lt|rfl
        · exact Or.inl ⟨i,lt,h⟩
        · exact Or.inr h
      · rintro (⟨i,hi,h⟩|h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨K,by omega,h⟩
    rw [equiv,Finset.sum_range_succ,mul_add]
    apply PrimePositionElevenBridge.add_disjoint ih
    · simpa [strip,stripMass,mul_div_assoc] using cell_density t N (n+K) (n+cutoff n K) en true
    · rintro p ⟨i,hi,h⟩ k
      obtain ⟨x,e,a⟩ := strip_sub h
      obtain ⟨y,f,b⟩ := strip_sub k
      have eq := unique_endpoint e f
      subst y
      omega

theorem flat_density (t N n : ℕ) (en : 0<N) (hn : 0<n) :
    Tendsto (primeShare (flat t N n)) atTop (𝓝 (eligibleMass N*tailMass n)) := by
  apply transfer (Q:=fun p => (∃ i<stop n,strip t N n i p) ∨ rest t N n p) _
    (tower_density_zero t 4 91 N (by decide) (by decide))
    (fun p hp good => flat_iff en hn (by by_contra bad; exact good ⟨hp,bad⟩))
  rw [tailMass,mul_add]
  apply PrimePositionElevenBridge.add_disjoint (strips_density t N n (stop n) en)
  · simpa [rest,div_eq_mul_inv] using cell_density t N (n+stop n) n en false
  · rintro p ⟨i,hi,h⟩ ⟨_,y,f,b,_⟩
    change n+stop n≤y.factorization 7 at b
    obtain ⟨x,e,a⟩ := strip_sub h
    have eq := unique_endpoint e f
    subst y
    omega

#print axioms cutoff_le
#print axioms flat_iff
#print axioms flat_density
end ErdosStraus.PrimePositionFlatTail
