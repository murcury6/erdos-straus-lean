import ErdosStraus.PrimePositionSevenGapOrbit
import ErdosStraus.PrimePositionRatioLaw

namespace ErdosStraus.PrimePositionRatioHistogram

open Finset Filter PrimeDensityDiagonal PrimePositionResidueDensity PrimePositionBiasTransfer
open PrimePositionRatioBase PrimePositionRatioLaw PrimePositionSevenGapOrbit PrimePositionThreePowerTower
open scoped Topology Classical
noncomputable section

private theorem multiple_card (m e : ℕ) (le : e≤m) :
    (univ.filter (fun r : Fin (7^m) => 7^e∣r.val)).card=7^(m-e) := by
  have power : 7^(m-e)*7^e=(7^m:ℕ) := by rw [←pow_add,Nat.sub_add_cancel le]
  have ep : 0<(7^e:ℕ) := by positivity
  let f (j : Fin (7^(m-e))) : Fin (7^m) :=
    ⟨j.val*7^e,power ▸ Nat.mul_lt_mul_of_pos_right j.isLt ep⟩
  have cnt := card_nbij (s:=univ) (t:=univ.filter (fun r : Fin (7^m) => 7^e∣r.val)) f (by
    intro j _
    exact mem_filter.mpr ⟨mem_univ _,dvd_mul_left ..⟩) (by
    intro a _ b _ eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right ep (congrArg Fin.val eq))) (by
    intro r hr
    obtain ⟨j,hj⟩ := (mem_filter.mp hr).2
    have lt : j<7^(m-e) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=7^e)
      rw [mul_comm j,←hj,power]
      exact r.isLt
    exact ⟨⟨j,lt⟩,mem_univ _,Fin.ext (by simpa [f,mul_comm] using hj.symm)⟩)
  simpa using cnt.symm

private theorem divisibility_count (m start x e : ℕ) (le : e≤m) :
    (univ.filter (fun i : Fin (7^m) => 7^e∣x+offset (start+i))).card=7^(m-e) := by
  let r (i : Fin (7^m)) : Fin (7^m) := ⟨(x+offset (start+i))%(7^m),
    Nat.mod_lt _ (by positivity)⟩
  have perm : Function.Bijective r := block_bijective m start x
  have move (i : Fin (7^m)) : 7^e∣(r i).val ↔ 7^e∣x+offset (start+i) := by
    have eq := (Nat.mod_modEq (x+offset (start+i)) (7^m)).of_dvd (pow_dvd_pow 7 le)
    rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩
  rw [←multiple_card m e le]
  apply card_nbij r
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(move i).mpr (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => perm.1 eq
  · intro b hb
    obtain ⟨i,rfl⟩ := perm.2 b
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(move i).mp (mem_filter.mp hb).2⟩,rfl⟩

/-- The histogram counts observed positive discrepancy ratios throughout a block.
The final cell collects all indices at least m. -/
def Histogram (m start p : ℕ) : Prop :=
  (∀ e<m, (univ.filter (fun i : Fin (7^m) => RatioAt (6*(start+i)) 7 e p)).card =
    6*7^(m-e-1)) ∧
  (univ.filter (fun i : Fin (7^m) => ∃ e, m≤e ∧ RatioAt (6*(start+i)) 7 e p)).card = 1

/-- Common admissible nonsquare branch for the entire gap orbit. -/
def Eligible (p : ℕ) : Prop := p%3=2 ∧ 28∣p+3

/-- On a complete block, the observed index is the valuation of the
translated orbit coordinate. -/
theorem ratio_index {m start p : ℕ} (cl : p%3=2) (dvd : 28∣p+3) (i : Fin (7^m))
    (law : splitLaw (6*(start+i)) 4 7 p) (e : ℕ) :
    RatioAt (6*(start+i)) 7 e p ↔ ((p+3)/28+offset (start+i)).factorization 7=e := by
  let x := (p+3)/28+offset (start+i)
  have edge : 7*4*x=p+gap (6*(start+i)) := by
    have hp := Nat.mul_div_cancel' dvd
    rw [gap_eq]
    dsimp [x]
    omega
  have base : Base (6*(start+i)) p :=
    ⟨cl,(dvd_mul_left 4 7).trans ⟨x,edge.symm⟩⟩
  rw [ratio_iff (by decide : Nat.Prime 7) (by decide) law,
    exact_at_quotient (by decide : Nat.Prime 7) (by decide) edge]
  exact and_iff_right base

private theorem of_laws {m start p : ℕ} (eligible : Eligible p)
    (all : ∀ i : Fin (7^m), splitLaw (6*(start+i)) 4 7 p) : Histogram m start p := by
  let x := (p+3)/28
  let X (i : Fin (7^m)) := x+offset (start+i)
  let A (e : ℕ) := univ.filter fun i : Fin (7^m) => 7^e∣X i
  have x0 : 0<x := Nat.div_pos (Nat.le_of_dvd (by omega) eligible.2) (by decide)
  have pos (i : Fin (7^m)) : X i≠0 := by dsimp [X]; omega
  have mem (e : ℕ) (i : Fin (7^m)) : i∈A e ↔ e≤(X i).factorization 7 := by
    simp only [A,mem_filter,mem_univ,true_and]
    exact (show Nat.Prime 7 by decide).pow_dvd_iff_le_factorization (pos i)
  have eq (i : Fin (7^m)) (e : ℕ) : RatioAt (6*(start+i)) 7 e p ↔
      (X i).factorization 7=e := ratio_index eligible.1 eligible.2 i (all i) e
  refine ⟨?_,?_⟩
  · intro e he
    have sub : A (e+1)⊆A e := fun i hi => (mem e i).mpr (by have := (mem (e+1) i).mp hi; omega)
    have cells : univ.filter (fun i : Fin (7^m) => RatioAt (6*(start+i)) 7 e p) =
        A e \ A (e+1) := by
      ext i
      simp only [mem_filter,mem_univ,true_and,eq,mem_sdiff,mem]
      omega
    have step : (7:ℕ)^(m-e)=7^(m-e-1)*7 := by
      calc _=7^((m-e-1)+1) := congrArg (fun a : ℕ => 7^a) (by omega)
           _=_ := pow_succ _ _
    rw [cells,card_sdiff_of_subset sub,show (A e).card=_ from divisibility_count m start x e he.le,
      show (A (e+1)).card=_ from divisibility_count m start x (e+1) he,
      step,show m-(e+1)=m-e-1 by omega]
    omega
  · have last : univ.filter (fun i : Fin (7^m) =>
        ∃ e, m≤e ∧ RatioAt (6*(start+i)) 7 e p)=A m := by
      ext i
      simp only [mem_filter,mem_univ,true_and,eq,mem]
      exact ⟨fun ⟨e,le,h⟩ => h ▸ le,fun le => ⟨_,le,rfl⟩⟩
    rw [last,show (A m).card=_ from divisibility_count m start x m le_rfl]
    simp

private theorem histogram_eligible {m start p : ℕ} (h : Histogram m start p) : Eligible p := by
  have pos : 0<(univ.filter (fun i : Fin (7^m) =>
      ∃ e, m≤e ∧ RatioAt (6*(start+i)) 7 e p)).card := by rw [h.2]; decide
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨_,_,ratio⟩ := (mem_filter.mp hi).2
  refine ⟨ratio.1,?_⟩
  have d := ratio.2.1
  rw [gap_eq] at d
  omega

/-- The fixed block has zero density of exceptions to its simultaneous
local transfer formulas. -/
theorem bad_window (start N : ℕ) : Tendsto (primeShare (fun p =>
    ∃ i<N, p.Prime ∧ ¬splitLaw (6*(start+i)) 4 7 p)) atTop (𝓝 0) := by
  induction N with
  | zero =>
    have eq : primeShare (fun p => ∃ i<0, p.Prime ∧ ¬splitLaw (6*(start+i)) 4 7 p) =
        fun _ => (0:ℝ) := by funext X; simp [primeShare]
    rw [eq]
    exact tendsto_const_nhds
  | succ n ih =>
    apply zero_of_eventually_imp _ (union_zero ih (split_prime_density_zero (6*(start+n)) 4 7
      (by decide) (by decide) (by decide) (by decide)))
    apply Eventually.of_forall
    rintro p ⟨i,hi,b⟩
    rcases (show i<n ∨ i=n by omega) with lt|rfl
    · exact Or.inl ⟨i,lt,b⟩
    · exact Or.inr b

private theorem from_window (start : ℕ) (M : ℕ→ℕ) (thin : Tendsto (primeShare
    (fun p => ∃ i<7^(M p), p.Prime ∧ ¬splitLaw (6*(start+i)) 4 7 p)) atTop (𝓝 0)) :
    Tendsto (primeShare (fun p => Histogram (M p) start p)) atTop (𝓝 (1/24)) := by
  have dist := eligible_density 0 (by decide : Nat.Prime 7) (by decide)
  have same : (fun p => Base 0 p ∧ 7∣p+gap 0)=Eligible := by
    funext p
    apply propext
    change (p%3=2 ∧ 4∣p+3) ∧ 7∣p+3 ↔ p%3=2 ∧ 28∣p+3
    omega
  rw [same] at dist
  norm_num at dist
  apply transfer dist thin
  intro p hp good
  refine ⟨histogram_eligible,fun cl => of_laws cl ?_⟩
  intro i
  by_contra bad
  exact good ⟨i,i.isLt,hp,bad⟩

/-- Among all primes a fraction 1/24 has the exact observed ratio histogram
on any specified block of 7^m consecutive gap indices. -/
theorem histogram_density (m start : ℕ) :
    Tendsto (primeShare (Histogram m start)) atTop (𝓝 (1/24)) :=
  from_window start (fun _ => m) (bad_window start (7^m))

/-- The exact histograms persist on the full eligible density along some
nondecreasing block exponent tending to infinity with the input prime. -/
theorem growing_histogram (start : ℕ) : ∃ M : ℕ→ℕ, Monotone M ∧ Tendsto M atTop atTop ∧
    Tendsto (primeShare (fun p => Histogram (M p) start p)) atTop (𝓝 (1/24)) := by
  let E (m p : ℕ) := ∃ i<7^m, p.Prime ∧ ¬splitLaw (6*(start+i)) 4 7 p
  obtain ⟨M,mono,grows,rare⟩ := increasing_windows E (by
    rintro m n p le ⟨i,hi,b⟩
    exact ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide) le),b⟩)
    (fun m => bad_window start (7^m))
  exact ⟨M,mono,grows,from_window start M rare⟩

#print axioms ratio_index
#print axioms bad_window
#print axioms histogram_density
#print axioms growing_histogram

end
end ErdosStraus.PrimePositionRatioHistogram
