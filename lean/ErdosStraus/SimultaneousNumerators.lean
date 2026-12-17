import ErdosStraus.QuantitativeBinomial

namespace ErdosStraus.BinomialShift

open Filter

/-- A real lower bound on the number of strictly increasing Egyptian triples. -/
def HasStrictTriples (k n : ℕ) (t : ℝ) : Prop :=
  ∃ W : Finset (ℕ × ℕ × ℕ), t ≤ (W.card : ℝ) ∧ ∀ r ∈ W, StrictRepresentation k n r

/-- A solution for `K/n` transfers injectively to `k/n` whenever `k ∣ K`:
multiply all three denominators by `K/k`. -/
theorem hasStrictTriples_of_dvd_numerator {k K n : ℕ} {t : ℝ} (hK : 0 < K)
    (hd : k ∣ K) (h : HasStrictTriples K n t) : HasStrictTriples k n t := by
  obtain ⟨d,rfl⟩ := hd
  have hp : 0 < d := Nat.pos_of_mul_pos_left hK
  let e : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    ⟨fun r => (d*r.1,d*r.2.1,d*r.2.2), by
      rintro ⟨a,b,c⟩ ⟨u,v,w⟩ he
      simpa [Prod.mk.injEq,hp.ne'] using he⟩
  obtain ⟨W,hW,hw⟩ := h
  refine ⟨W.map e,by simpa using hW,?_⟩
  intro r hr
  obtain ⟨w,hwW,rfl⟩ := Finset.mem_map.mp hr
  obtain ⟨ha,hab,hbc,hrep⟩ := hw w hwW
  refine ⟨Nat.mul_pos hp ha,Nat.mul_lt_mul_of_pos_left hab hp,Nat.mul_lt_mul_of_pos_left hbc hp,?_⟩
  change (k:ℚ)/n = unitSum ([w.1,w.2.1,w.2.2].map (d*·))
  rw [unitSum_scale,←hrep,Nat.cast_mul]
  have hq : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp

/-- At every threshold and every denominator, testing all divisors of `K` is
equivalent to testing `K` itself. The good indices therefore coincide exactly. -/
theorem all_divisors_have_triples_iff {K n : ℕ} (hK : 0 < K) (t : ℝ) :
    (∀ k : ℕ, k ∣ K → HasStrictTriples k n t) ↔ HasStrictTriples K n t :=
  ⟨fun h => h K (dvd_refl _),fun h _ hd => hasStrictTriples_of_dvd_numerator hK hd h⟩

/-- A single exceptional set controls all positive numerators through `T`. -/
def SimultaneousLogRich (T : ℕ) (f : ℕ → ℕ) (H : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (Set.ncard {j | j < X ∧ ¬∀ k : ℕ, 0 < k → k ≤ T →
      HasStrictTriples k (f j) ((Real.log X)^ε)} : ℝ) ≤ C*X*(Real.log X)^(-H)

/-- The finite number of failures at any threshold is bounded by the failures
of the common numerator `T!`, with no union-bound loss. -/
theorem simultaneous_bad_count_le_factorial (T X : ℕ) (f : ℕ → ℕ) (t : ℝ) :
    Set.ncard {j | j < X ∧ ¬∀ k : ℕ, 0 < k → k ≤ T → HasStrictTriples k (f j) t} ≤
      Set.ncard {j | j < X ∧ ¬ HasStrictTriples T.factorial (f j) t} := by
  apply Set.ncard_le_ncard
  · rintro j ⟨hj,hfail⟩
    exact ⟨hj,fun h => hfail (fun k hk hkT => hasStrictTriples_of_dvd_numerator
      (Nat.factorial_pos T) (Nat.dvd_factorial hk hkT) h)⟩
  · exact (Finset.range X).finite_toSet.subset fun _ hj => Finset.mem_range.mpr hj.1

theorem simultaneousLogRich_of_factorial {T : ℕ} {f : ℕ → ℕ} {H : ℝ}
    (h : LogRich T.factorial f H) : SimultaneousLogRich T f H := by
  obtain ⟨ε,hε,C,hC,h⟩ := h
  refine ⟨ε,hε,C,hC,?_⟩
  filter_upwards [h] with X hX
  apply le_trans _ hX
  exact_mod_cast simultaneous_bad_count_le_factorial T X f ((Real.log X)^ε)

/-- Joint logarithmic multiplicity along every signed binomial in a progression. -/
theorem simultaneous_signed_binomial_logRich (T a r A M : ℕ) (b : ℤ)
    (ha : 0 < a) (hr : 0 < r) (hM : 0 < M) (hb : b ≠ 0) (H : ℝ) (hH : 0 < H) :
    SimultaneousLogRich T (fun j => (((a*(A+M*j)^r:ℕ):ℤ)+b).toNat) H :=
  simultaneousLogRich_of_factorial
    (signed_binomial_logRich T.factorial a r A M b (Nat.factorial_pos T) ha hr hM hb H hH)

/-- On the very same indices of the residual quadratic family, every positive
numerator through `T` has the common lower bound on distinct strict triples. -/
theorem simultaneous_five_quadratic_logRich (T A M : ℕ) (hM : 0 < M) (H : ℝ) (hH : 0 < H) :
    SimultaneousLogRich T (fun j => 1+5*(A+M*j)^2) H := by
  simpa [add_comm] using simultaneous_signed_binomial_logRich T 5 2 A M 1 (by decide)
    (by decide) hM (by decide) H hH

#print axioms all_divisors_have_triples_iff
#print axioms simultaneous_bad_count_le_factorial
#print axioms simultaneous_five_quadratic_logRich

end ErdosStraus.BinomialShift
