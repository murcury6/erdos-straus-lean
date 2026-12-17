import ErdosStraus.PrimePositionCRTProduct

namespace ErdosStraus.PrimePositionTwoShiftValuations

open PrimePositionCRTProduct

/-- Local prime mass for two positive valuations at shifts differing to order s. -/
noncomputable def jointMass (q s n m : ℕ) (d : ℝ) : ℝ :=
  if n=m then
    if n<s then d/(q:ℝ)^n
    else if n=s then d*((q:ℝ)-2)/(((q:ℝ)-1)*q^s) else 0
  else if min n m=s then d/(q:ℝ)^(max n m) else 0

private theorem at_shift {q u v : ℕ} (e : u ≡ v [MOD q]) (p : ℕ) :
    q∣p+u ↔ q∣p+v := by
  rw [←Nat.modEq_zero_iff_dvd,←Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (e.add_left p).symm.trans h,fun h => (e.add_left p).trans h⟩

private theorem forced {q s u v p : ℕ} (same : u ≡ v [MOD q^s])
    (split : ¬u ≡ v [MOD q^(s+1)]) (high : q^(s+1)∣p+v) : Exact q s u p := by
  refine ⟨(at_shift same p).mpr ((pow_dvd_pow q (by omega : s≤s+1)).trans high),?_⟩
  intro h
  exact split (Nat.ModEq.add_left_cancel' p
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr high).symm))

private theorem exact_lower {q n s u v p : ℕ} (same : u ≡ v [MOD q^s]) (hn : n<s) :
    Exact q n u p ↔ Exact q n v p := by
  unfold Exact
  rw [at_shift (same.of_dvd (pow_dvd_pow q hn.le)) p,
    at_shift (same.of_dvd (pow_dvd_pow q hn)) p]

private theorem unique_exact {q i j u p : ℕ} (a : Exact q i u p) (b : Exact q j u p) :
    i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (a.2 ((pow_dvd_pow q h).trans b.1)).elim
  · exact h
  · exact (b.2 ((pow_dvd_pow q h).trans a.1)).elim

private theorem irrelevant {t : ℕ} {P : ℕ → Prop} (impossible : ∀ p, ¬P p) : Fiber t P 0 := by
  apply fiber_congr (P:=fun _ => False) _ fun p => (iff_false_intro (impossible p)).symm
  intro Q a _ _ _
  have empty : PrimeDensityDiagonal.primeShare (fun _ => False) = fun _ => (0:ℝ) := by
    funext X
    simp [PrimeDensityDiagonal.primeShare]
  simp only [false_and,zero_div,empty]
  exact tendsto_const_nhds

private theorem middle {t s q u v : ℕ} {P : ℕ → Prop} {d : ℝ}
    (H : Fiber t P d) (hq : q.Prime) (ht : q.Coprime t)
    (hu : u.Coprime q) (hv : v.Coprime q) (hs : 0<s)
    (same : u ≡ v [MOD q^s]) (split : ¬u ≡ v [MOD q^(s+1)]) :
    Fiber (t*q) (fun p => P p ∧ Exact q s u p ∧ Exact q s v p)
      (d*((q:ℝ)-2)/(((q:ℝ)-1)*q^s)) := by
  have F := diff (exact_factor H hq ht hu hs) (divisible H hq ht hv (s+1))
    (fun _ ⟨b,h⟩ => ⟨b,forced same split h⟩)
  have weight : d/(q:ℝ)^s - d/((q^(s+1)).totient:ℝ) =
      d*((q:ℝ)-2)/(((q:ℝ)-1)*q^s) := by
    rw [Nat.totient_prime_pow_succ hq]
    push_cast [Nat.cast_sub hq.one_lt.le]
    have nz : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have nz' : (q:ℝ)-1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast hq.one_lt.ne')
    field_simp
    ring
  rw [weight] at F
  apply fiber_congr F
  intro p
  exact ⟨fun ⟨⟨b,h⟩,n⟩ => ⟨b,h,(at_shift same p).mp h.1,fun y => n ⟨b,y⟩⟩,
    fun ⟨b,h,j⟩ => ⟨⟨b,h⟩,fun bad => j.2 bad.2⟩⟩

private theorem increasing {t q s n m u v : ℕ} {P : ℕ → Prop} {d : ℝ}
    (H : Fiber t P d) (hq : q.Prime) (ht : q.Coprime t) (hv : v.Coprime q)
    (same : u ≡ v [MOD q^s]) (split : ¬u ≡ v [MOD q^(s+1)])
    (nm : n<m) : Fiber (t*q) (fun p => P p ∧ Exact q n u p ∧ Exact q m v p)
      (if n=s then d/(q:ℝ)^m else 0) := by
  by_cases ns : n=s
  · subst n
    rw [if_pos rfl]
    apply fiber_congr (exact_factor H hq ht hv (by omega))
    intro p
    exact ⟨fun ⟨b,y⟩ => ⟨b,forced same split ((pow_dvd_pow q nm).trans y.1),y⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  · rw [if_neg ns]
    apply irrelevant
    rintro p ⟨_,a,b⟩
    rcases lt_or_gt_of_ne ns with lo|hi
    · exact nm.ne (unique_exact ((exact_lower same lo).mp a) b)
    · exact ns (unique_exact a (forced same split ((pow_dvd_pow q (by omega : s+1≤m)).trans b.1)))

/-- Complete prime-density table for the orders of p+u and p+v
when u and v agree modulo q^s and separate modulo q^(s+1). -/
theorem joint_exact {t q s n m u v : ℕ} {P : ℕ → Prop} {d : ℝ}
    (H : Fiber t P d) (hq : q.Prime) (ht : q.Coprime t) (hu : u.Coprime q)
    (hv : v.Coprime q) (hs : 0<s) (same : u ≡ v [MOD q^s])
    (split : ¬u ≡ v [MOD q^(s+1)]) (hn : 0<n) (hm : 0<m) :
    Fiber (t*q) (fun p => P p ∧ Exact q n u p ∧ Exact q m v p) (jointMass q s n m d) := by
  rcases lt_trichotomy n m with lt|eq|gt
  · simpa [jointMass,lt.ne,min_eq_left lt.le,max_eq_right lt.le] using
      increasing H hq ht hv same split lt
  · subst m
    rcases lt_trichotomy n s with lo|eq|hi
    · simp only [jointMass,if_pos lo]
      apply fiber_congr (exact_factor H hq ht hu hn)
      intro p
      exact ⟨fun ⟨b,h⟩ => ⟨b,h,(exact_lower same lo).mp h⟩,fun h => ⟨h.1,h.2.1⟩⟩
    · subst n
      simpa [jointMass] using middle H hq ht hu hv hs same split
    · simp only [jointMass,if_neg hi.not_gt,if_neg hi.ne']
      apply irrelevant
      rintro p ⟨_,a,b⟩
      exact hi.ne' (unique_exact a (forced same split ((pow_dvd_pow q hi).trans b.1)))
  · have F := increasing H hq ht hu same.symm (fun h => split h.symm) gt
    simp only [jointMass,if_neg gt.ne',min_eq_right gt.le,max_eq_left gt.le]
    exact fiber_congr F (fun p => and_congr_right fun _ => and_comm)

#print axioms joint_exact

end ErdosStraus.PrimePositionTwoShiftValuations
