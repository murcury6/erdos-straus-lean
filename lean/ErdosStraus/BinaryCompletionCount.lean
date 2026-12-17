import ErdosStraus.DivisorAmplification

namespace ErdosStraus

/-- Positive ordered solutions of the binary unit-fraction equation. -/
def BinaryCompletions (c N : ℕ) :=
  {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ (c : ℚ)/N = 1/p.1 + 1/p.2}

/-- The admissible divisors in the factorization of the binary equation. -/
def binaryCompletionDivisors (c N : ℕ) : Finset ℕ :=
  (N^2).divisors.filter (fun D => c ∣ D+N)

private theorem completion_gap_mem {c N : ℕ} (hN : 0 < N) (p : BinaryCompletions c N) :
    c*p.val.1-N ∈ binaryCompletionDivisors c N := by
  rcases p with ⟨⟨y,z⟩,hy,hz,he⟩
  change (c*y-N) ∈ binaryCompletionDivisors c N
  change (c : ℚ)/N = 1/y + 1/z at he
  have hcross : c*y*z = N*(y+z) := by
    have hy' : (y : ℚ) ≠ 0 := by positivity
    have hz' : (z : ℚ) ≠ 0 := by positivity
    have hN' : (N : ℚ) ≠ 0 := by positivity
    field_simp at he
    exact_mod_cast (show (c : ℚ)*y*z = N*(y+z) by linarith only [he])
  have hY : N < c*y := by
    by_contra! hle
    nlinarith only [Nat.mul_le_mul_right z hle, hcross, Nat.mul_pos hN hy]
  have hZ : N < c*z := by
    by_contra! hle
    nlinarith only [Nat.mul_le_mul_right y hle, hcross, Nat.mul_pos hN hz]
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨⟨c*z-N, ?_⟩, by positivity⟩, ?_⟩
  · zify [hY.le, hZ.le] at hcross ⊢
    nlinarith only [congrArg (fun t : ℤ => c*t) hcross]
  · rw [Nat.sub_add_cancel hY.le]
    exact dvd_mul_right c y

/-- Sending the pair (y,z) to c*y-N bijects ordered completions with
divisors D of N² for which c divides D+N. -/
noncomputable def binaryCompletionEquiv {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) : BinaryCompletions c N ≃ binaryCompletionDivisors c N := by
  let gap (p : BinaryCompletions c N) : binaryCompletionDivisors c N :=
    ⟨c*p.val.1-N, completion_gap_mem hN p⟩
  refine Equiv.ofBijective gap ⟨?_, ?_⟩
  · rintro ⟨⟨y,z⟩,hy,hz,he⟩ ⟨⟨u,v⟩,hu,hv,he'⟩ h
    have hgap : c*y-N = c*u-N := congrArg Subtype.val h
    have hpos (p : BinaryCompletions c N) : 0 < c*p.val.1-N :=
      Nat.pos_of_dvd_of_pos
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (completion_gap_mem hN p)).1)
        (pow_pos hN 2)
    have hpos₁ := hpos ⟨⟨y,z⟩,hy,hz,he⟩
    change 0 < c*y-N at hpos₁
    have hyu : y = u := Nat.eq_of_mul_eq_mul_left hc (by omega)
    subst u
    have heq : (1 : ℚ)/(z : ℚ) = 1/(v : ℚ) := by
      change (c : ℚ)/N = 1/y + 1/z at he
      change (c : ℚ)/N = 1/y + 1/v at he'
      exact add_left_cancel (he.symm.trans he')
    have hzv : z = v := by exact_mod_cast (inv_injective (by simpa [one_div] using heq) :
      (z : ℚ) = (v : ℚ))
    subst v
    rfl
  · intro D
    obtain ⟨hd, hm⟩ := Finset.mem_filter.mp D.prop
    have hres : (D.val : ZMod c) = -(N : ZMod c) := by
      apply eq_neg_of_add_eq_zero_left
      simpa using ((ZMod.natCast_eq_zero_iff (D.val+N) c).mpr hm)
    obtain ⟨y,z,hyD,hy,hz,he⟩ := binary_from_square_divisor hc hN hcop
      (Nat.dvd_of_mem_divisors hd) hres
    refine ⟨⟨⟨y,z⟩,hy,hz,he⟩, Subtype.ext ?_⟩
    change c*y-N = D.val
    omega

@[simp] theorem binaryCompletionEquiv_apply {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) (p : BinaryCompletions c N) :
    (binaryCompletionEquiv hc hN hcop p).val = c*p.val.1-N := rfl

/-- Exact count of positive ordered binary completions of a reduced fraction. -/
theorem card_binaryCompletions {c N : ℕ} (hc : 0 < c) (hN : 0 < N)
    (hcop : N.Coprime c) : Nat.card (BinaryCompletions c N) =
    (binaryCompletionDivisors c N).card := by
  simpa using Nat.card_congr (binaryCompletionEquiv hc hN hcop)

#print axioms card_binaryCompletions

end ErdosStraus
