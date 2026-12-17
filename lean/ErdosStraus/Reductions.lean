import ErdosStraus.Basic

namespace ErdosStraus

/-- Prepend a unit fraction to an expansion at another denominator. -/
theorem egyptian_prepend {k n j b t x : ℕ} (hx : 0 < x)
    (eqn : (k : ℚ)/n = 1/(x : ℚ) + (j : ℚ)/b) (h : Egyptian j b t) :
    Egyptian k n (t+1) := by
  obtain ⟨ds, hl, hp, hs⟩ := h
  exact ⟨x :: ds, by simp [hl], by simpa using And.intro hx hp, by simpa [hs] using eqn⟩

theorem unitSum_replicate (j d : ℕ) :
    unitSum (List.replicate j d) = (j : ℚ) / d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, unitSum_cons, ih, Nat.cast_succ, add_div, add_comm]

theorem egyptian_equal_terms (j : ℕ) {d : ℕ} (hd : 0 < d) : Egyptian j d j := by
  refine ⟨List.replicate j d, by simp, ?_, (unitSum_replicate j d).symm⟩
  intro x hx
  have := List.eq_of_mem_replicate hx
  simpa [this] using hd

/-- All residues except 1 admit at most k-1 terms by elementary division. -/
theorem egyptian_of_mod_ne_one {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hm : n % k ≠ 1) : Egyptian k n (k-1) := by
  let q := n / k
  let r := n % k
  have he : n = k*q+r := by simpa [q, r, Nat.add_comm] using (Nat.mod_add_div n k).symm
  have hr : r < k := Nat.mod_lt _ (by omega)
  by_cases hz : r = 0
  · have hq : 0 < q := by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h,hz] at he
      omega
    have hn' : (n : ℚ) = k*(q : ℚ) := by exact_mod_cast (show n = k*q by omega)
    have hk' : (k : ℚ) ≠ 0 := by positivity
    apply egyptian_pad (t := 1) (by decide) (by omega)
    refine ⟨[q], rfl, by simpa using hq, ?_⟩
    simp only [unitSum_cons, unitSum_nil, add_zero, hn']
    field_simp
  · have hr' : 2 ≤ r := by change r ≠ 1 at hm; omega
    have hkr : k - r + r = k := Nat.sub_add_cancel (by omega)
    have hcross : k*(q+1) = n + (k-r) := by rw [Nat.mul_add, he]; omega
    have H : (k : ℚ)*(q+1) = n + ((k-r : ℕ) : ℚ) := by exact_mod_cast hcross
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hq' : ((q : ℚ)+1) ≠ 0 := by positivity
    apply egyptian_pad (t := (k-r)+1) (by omega) (by omega)
    apply egyptian_prepend (x := q+1) (Nat.succ_pos _) _ (egyptian_equal_terms (k-r)
      (show 0 < n*(q+1) by positivity))
    push_cast
    field_simp
    linarith only [H]

/-- When n=kq+1, use an expansion of (k-1)/(q+1). -/
theorem child_left {k q t : ℕ} (hk : 1 ≤ k)
    (h : Egyptian (k-1) (q+1) t) : Egyptian k (k*q+1) (t+1) := by
  have he : k-1+1 = k := by omega
  have hq : ((k-1 : ℕ) : ℚ) + 1 = k := by exact_mod_cast he
  apply egyptian_prepend (x := q+1) (by omega) _
    (egyptian_scale (m := k*q+1) (by positivity) h)
  push_cast
  field_simp
  nlinarith only [hq]

/-- The other child in the same residue is (k-1)q+1. -/
theorem child_right {k q t : ℕ} (hk : 1 ≤ k)
    (h : Egyptian (k-1) ((k-1)*q+1) t) : Egyptian k (k*q+1) (t+1) := by
  have he : k-1+1 = k := by omega
  have hq : ((k-1 : ℕ) : ℚ) + 1 = k := by exact_mod_cast he
  apply egyptian_prepend (x := (k*q+1)*((k-1)*q+1)) (by positivity) _ h
  push_cast
  field_simp
  nlinarith only [hq]

theorem failure_mod_one {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (h : ¬ Egyptian k n (k-1)) : n % k = 1 := by
  by_contra hm
  exact h (egyptian_of_mod_ne_one hk hn hm)

theorem six_modulus_of_five {M : ℕ}
    (base : ∀ n : ℕ, 2 ≤ n → ¬ Egyptian 5 n 4 → M ∣ n-1)
    {n : ℕ} (hn : 2 ≤ n) (h : ¬ Egyptian 6 n 5) : 6*M ∣ n-1 := by
  have hm := failure_mod_one (k := 6) (by decide) hn h
  let q := n/6
  have he : n = 6*q+1 := by dsimp [q]; omega
  have hf : ¬ Egyptian 5 (q+1) 4 := fun e => h (he ▸ child_left (k := 6) (by decide) e)
  obtain ⟨a, ha⟩ := base (q+1) (by omega) hf
  change q+1-1 = M*a at ha
  simp only [Nat.add_sub_cancel] at ha
  exact ⟨a, by rw [he, Nat.add_sub_cancel, ha, Nat.mul_assoc]⟩

end ErdosStraus
