import ErdosStraus.PrimePositionThreePowerTower
import ErdosStraus.PrimePositionSimpleFactors
import ErdosStraus.PrimePositionResidueDensity
import ErdosStraus.FourPrimeBothTypes

namespace ErdosStraus.PrimePositionThreePowerDensity

open Filter Finset PrimePositionThreePowerTower PrimePositionSimpleFactors PrimeDensityDiagonal
open PrimePositionCounts PrimePositionResidueDensity
open scoped Topology Classical

/-- One simple prime factor of the shifted input in each generating class. -/
def witnesses (t h k p : ℕ) : Prop := ∀ i<t,
  hasSimple h (3*gap i) (1+gap i) (max h k) p

private theorem gap_pos (i : ℕ) : 0<gap i := by unfold gap; positivity

private theorem marked_class (i : ℕ) : (1+gap i).Coprime (3*gap i) := by
  have hd : 3∣gap i := by unfold gap; rw [pow_succ]; exact dvd_mul_left .. 
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    omega
  · simp [Nat.coprime_add_self_left]

private theorem one_zero (i h k : ℕ) (hh : 0<h) : Tendsto (primeShare
    (fun p => ¬hasSimple h (3*gap i) (1+gap i) (max h k) p)) atTop (𝓝 0) := by
  have gi := gap_pos i
  have phi : (0:ℝ)<(3*gap i).totient := by exact_mod_cast Nat.totient_pos.mpr (show 0<3*gap i by omega)
  let δ : ℝ := 1/(64*((3*gap i).totient:ℝ))
  have dpos : 0<δ := by dsimp [δ]; positivity
  apply zero_of_few dpos
  apply few_without_simple _ _ _ _ hh (le_max_left ..) (by omega) (by omega) (marked_class i) _ dpos
  dsimp [δ]
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

theorem missing_density_zero (t h k : ℕ) (hh : 0<h) :
    Tendsto (primeShare (fun p => ¬witnesses t h k p)) atTop (𝓝 0) := by
  induction t with
  | zero =>
    have eq : primeShare (fun p => ¬ witnesses 0 h k p) = fun _ => (0:ℝ) := by
      funext X
      simp [witnesses,primeShare]
    rw [eq]
    exact tendsto_const_nhds
  | succ t ih =>
    apply zero_of_eventually_imp _ (union_zero ih (one_zero t h k hh))
    apply Eventually.of_forall
    intro p hn
    by_contra! hf
    exact hn (fun i hi => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
                             · exact hf.1 i lt
                             · exact hf.2)

theorem marks_of_witnesses {t h k p x : ℕ} (hk : 0<k) (hh : 0<h)
    (edge : k*x=p+h) (H : witnesses t h k p) : Marks t x := by
  intro i hi
  obtain ⟨q,hq,hn⟩ := H i hi
  obtain ⟨hq,big,res⟩ := mem_filter.mp hq
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
  have hx : x≠0 := by intro e; simp [e] at edge; omega
  have qx : q∣x := (qp.dvd_mul.mp (edge ▸ qd)).resolve_left (fun hd =>
    (le_max_right h k |>.trans_lt big).not_ge (Nat.le_of_dvd hk hd))
  have low := (qp.pow_dvd_iff_le_factorization hx (k:=1)).mp (by simpa using qx)
  have high := mt (qp.pow_dvd_iff_le_factorization hx (k:=2)).mpr
    (fun q2 => hn (edge ▸ dvd_mul_of_dvd_right q2 k))
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qx,hx⟩,by omega,
    by change q%(3*gap i)=(1+gap i)%(3*gap i)
       rw [res,Nat.mod_eq_of_lt (by have := gap_pos i; omega)]⟩

/-- Outside a zero-density set of primes every admissible position at
this gap satisfies the exact signed discrepancy formula. -/
theorem prime_discrepancy (t k : ℕ) (hk : 2≤k) : Tendsto (primeShare (fun p =>
    p.Prime ∧ ∃ x, gap t<p ∧ k*x=p+gap t ∧
      (3:ℤ)^t*(2*(typeIICount k p x:ℤ)-(typeICount k p x:ℤ)) ≠
        (if p%3=1 then 0 else if k%3=1 then (PrimePositionThreeExact.threeBias x:ℤ)
           else -(PrimePositionThreeExact.threeBias x:ℤ)))) atTop (𝓝 0) := by
  apply zero_of_eventually_imp _ (missing_density_zero t (gap t) k (gap_pos t))
  apply Eventually.of_forall
  rintro p ⟨hp,x,hl,edge,err⟩ good
  exact err (gap_discrepancy hp hk hl edge (marks_of_witnesses (by omega) (gap_pos _) edge good))

/-- All gaps up to any fixed level follow exactly the same congruence
rule at every admissible denominator for the prime. -/
def synchronized (N k p : ℕ) : Prop := ∀ i≤N, ∀ x : ℕ, k*x=p+gap i →
  (typeICount k p x = 2*typeIICount k p x ↔ p%3=1)

theorem synchronized_primes (N k : ℕ) (hk : 2≤k) :
    Tendsto (primeShare (fun p => p.Prime ∧ ¬synchronized N k p)) atTop (𝓝 0) := by
  have single (i : ℕ) : Tendsto (primeShare (fun p => p.Prime ∧ ∃ x : ℕ, k*x=p+gap i ∧
      ¬(typeICount k p x = 2*typeIICount k p x ↔ p%3=1))) atTop (𝓝 0) := by
    apply zero_of_eventually_imp _ (missing_density_zero i (gap i) k (gap_pos _))
    filter_upwards [eventually_gt_atTop (gap i)] with p hl
    rintro ⟨hp,x,edge,bad⟩ H
    exact bad (equality_iff hp hk hl edge (marks_of_witnesses (by omega) (gap_pos _) edge H))
  induction N with
  | zero =>
    apply zero_of_eventually_imp _ (single 0)
    apply Eventually.of_forall
    rintro p ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    unfold synchronized at hn
    simp only [not_forall] at hn
    obtain ⟨i,hi,x,eq,h⟩ := hn
    simpa [show i=0 by omega] using (show ∃ x, k*x=p+gap i ∧
      ¬(typeICount k p x = 2*typeIICount k p x ↔ p%3=1) from ⟨x,eq,h⟩)
  | succ N ih =>
    apply zero_of_eventually_imp _ (union_zero ih (single (N+1)))
    apply Eventually.of_forall
    rintro p ⟨hp,hn⟩
    by_cases old : synchronized N k p
    · right
      refine ⟨hp,?_⟩
      by_contra! H
      exact hn (fun i hi x edge => by
        rcases Nat.lt_or_eq_of_le hi with l|rfl
        · exact old i (by omega) x edge
        · exact H x edge)
    · exact Or.inl ⟨hp,old⟩

#print axioms missing_density_zero
#print axioms marks_of_witnesses
#print axioms prime_discrepancy
#print axioms synchronized_primes

end ErdosStraus.PrimePositionThreePowerDensity
