import ErdosStraus.PrimePositionThreePowerDensity

namespace ErdosStraus.PrimePositionThreePowerErrors

open Filter Finset PrimePositionThreePowerDensity PrimePositionThreePowerTower
open PrimePositionSimpleFactors PrimePositionCounts

private def missing (t h k X : ℕ) : Set ℕ := {p | p<X ∧ p.Prime ∧ ¬ witnesses t h k p}

private theorem unit_class (i : ℕ) : (1+gap i).Coprime (3*gap i) := by
  have d : 3∣gap i := by unfold gap; rw [pow_succ]; exact dvd_mul_left ..
  apply Nat.coprime_mul_iff_right.mpr
  refine ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm,by simp⟩
  omega

private theorem sum_missing (t h k : ℕ) (hh : 0<h) (δ : ℝ) (hd : 0<δ)
    (limit : ∀ i<t, δ<1/(32*((3*gap i).totient:ℝ))) :
    ∀ᶠ X : ℕ in atTop, ((missing t h k X).ncard:ℝ) ≤
      (7*(t:ℝ))*X*(Real.log X)^(-(1+δ)) := by
  induction t with
  | zero => exact Eventually.of_forall (fun X => by simp [missing,witnesses])
  | succ t ih =>
    have old := ih (fun i hi => limit i (by omega))
    have g : 0<gap t := by unfold gap; positivity
    have last := few_without_simple h (3*gap t) (1+gap t) (max h k) hh
      (le_max_left ..) (by omega) (by omega) (unit_class t) δ hd (limit t (by omega))
    filter_upwards [old,last] with X hOld hLast
    let E := {p : ℕ | p<X ∧ p.Prime ∧ ¬hasSimple h (3*gap t) (1+gap t) (max h k) p}
    have incl : missing (t+1) h k X ⊆ missing t h k X ∪ E := by
      rintro p ⟨px,hp,bad⟩
      by_cases H : witnesses t h k p
      · right
        refine ⟨px,hp,?_⟩
        intro here
        exact bad (fun i hi => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
                                  · exact H i l
                                  · exact here)
      · exact Or.inl ⟨px,hp,H⟩
    have fin : (missing t h k X ∪ E).Finite := (range X).finite_toSet.subset (fun p e =>
      mem_range.mpr (by rcases e with e|e <;> exact e.1))
    have bound := (Set.ncard_le_ncard incl fin).trans (Set.ncard_union_le _ _)
    have step : ((missing (t+1) h k X).ncard:ℝ) ≤ (missing t h k X).ncard + (E.ncard:ℝ) :=
      by exact_mod_cast bound
    change (E.ncard:ℝ) ≤ _ at hLast
    exact step.trans ((add_le_add hOld hLast).trans_eq (by push_cast; ring))

/-- An explicit exponent and leading multiplier for the exceptional primes
at any fixed numerator and three-power gap. -/
theorem few_discrepancy_exceptions (t k : ℕ) (hk : 2≤k) (δ : ℝ) (hd : 0<δ)
    (hδ : δ<1/(32*((gap t).totient:ℝ))) :
    ∀ᶠ X : ℕ in atTop, (Set.ncard {p : ℕ | p<X ∧ p.Prime ∧ ∃ x, gap t<p ∧ k*x=p+gap t ∧
      (3:ℤ)^t*(2*(typeIICount k p x:ℤ)-(typeICount k p x:ℤ)) ≠
        (if p%3=1 then 0 else if k%3=1 then (PrimePositionThreeExact.threeBias x:ℤ)
           else -(PrimePositionThreeExact.threeBias x:ℤ))}:ℝ) ≤
      (7*(t:ℝ))*X*(Real.log X)^(-(1+δ)) := by
  have pos (v : ℕ) : 0<gap v := by unfold gap; positivity
  have lim (i : ℕ) (hi : i<t) : δ<1/(32*((3*gap i).totient:ℝ)) := by
    have dv : 3*gap i ∣ gap t := by
      rw [show 3*gap i=3^(i+2) by simp [gap,pow_succ,mul_comm]]
      exact pow_dvd_pow _ (by omega : i+2≤t+1)
    have le := Nat.le_of_dvd (Nat.totient_pos.mpr (pos t)) (Nat.totient_dvd_of_dvd dv)
    have base : (0:ℝ)<(3*gap i).totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos (by decide) (pos i))
    exact hδ.trans_le (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)))
  filter_upwards [sum_missing t (gap t) k (pos t) δ hd lim] with X bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ ((range X).finite_toSet.subset (fun p hp => mem_range.mpr hp.1))
  rintro p ⟨px,pr,x,hl,edge,err⟩
  refine ⟨px,pr,fun H => err (gap_discrepancy pr hk hl edge
    (marks_of_witnesses (by omega) (pos t) edge H))⟩

#print axioms few_discrepancy_exceptions

end ErdosStraus.PrimePositionThreePowerErrors
