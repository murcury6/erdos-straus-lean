import ErdosStraus.PrimeMultiplierFrontier

namespace ErdosStraus.PrimeMultiplierFrontier

private theorem positive_digit {q k a b : ℕ} (small : a < q) (nd : ¬k ∣ a)
    (h : k*b ≡ a [MOD q]) : ∃ u : ℕ, 0 < u ∧ k*b = a + u*q := by
  have le : a ≤ k*b := h.symm.le_of_lt_add (by omega)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' le).mp h.symm
  rw [Nat.mul_comm q u] at hu
  have eq : k*b = a + u*q := by omega
  refine ⟨u,?_,eq⟩
  by_contra! h0
  have : u = 0 := by omega
  apply nd
  exact ⟨b,by simpa [this] using eq.symm⟩

/-- The two linear factors have the same slope after normalization.
The large base q separates the coefficients of q and q². -/
private theorem recover_slope {c s q u v : ℕ} (hc : 0 < c) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) (big : 4*c^2*s^2 < q)
    (h : (c + u*q) * (1 + v*q) = c * (s*q+1)^2) : u = c*s := by
  have bound : 2*c*s < q := by
    have h1 : c*s ≤ c^2*s^2 := by
      rw [← mul_pow, pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hc hs)
    rw [mul_assoc 2]
    rw [mul_assoc 4] at big
    omega
  have coeff : u + c*v + (u*v)*q = 2*c*s + (c*s^2)*q := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q by omega)
    apply Nat.add_left_cancel (n := c)
    calc
      _ = (c + u*q) * (1 + v*q) := by ring
      _ = c * (s*q+1)^2 := h
      _ = _ := by ring
  have upper : u*v ≤ c*s^2 := by
    by_contra! lt
    have hmul := Nat.mul_le_mul_right q (show c*s^2 + 1 ≤ u*v by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have low : u + c*v < q := by
    have h1 : u ≤ c*s^2 := (Nat.le_mul_of_pos_right _ hv).trans upper
    have h2 : v ≤ c*s^2 := (Nat.le_mul_of_pos_left _ hu).trans upper
    have h3 : c*s^2 ≤ c*(c*s^2) := Nat.le_mul_of_pos_left _ hc
    have h4 := Nat.mul_le_mul_left c h2
    have h5 : 4*c^2*s^2 = 4*(c*(c*s^2)) := by ring
    omega
  have prod : u*v = c*s^2 := by
    refine upper.antisymm ?_
    by_contra! lt
    have hmul := Nat.mul_le_mul_right q (show u*v + 1 ≤ c*s^2 by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  rw [prod] at coeff
  have sum : u + c*v = 2*c*s := Nat.add_right_cancel coeff
  have square : (u + c*v)^2 = 4*c*(u*v) := by rw [sum,prod]; ring
  have sqInt : ((u:ℤ) + c*v)^2 = 4*c*(u*v) := by exact_mod_cast square
  have sub : ((u:ℤ) - c*v)^2 = 0 := by linarith only [sqInt]
  have same : u = c*v := by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp sub)
  rw [mul_assoc 2] at sum
  omega

/-- For a gap s*q and an input congruent to -c modulo q, every admissible
divisor of j² is forced to equal c*j once q is sufficiently large. -/
theorem rigid_divisor {k p j s q c d : ℕ} (hk : 4 ≤ k) (hs : 0 < s)
    (hc : 0 < c) (hn : ¬k ∣ c) (hg : k*j = s*q+1) (res : q ∣ p+c)
    (big : 4*c^2*s^2 < q) (hd : d ∣ j^2) (test : q ∣ p*j+d) : d = c*j := by
  obtain ⟨e,hde⟩ := hd
  have hjq : k*j ≡ 1 [MOD q] := by
    rw [hg, Nat.mul_comm s q]
    exact Nat.ModEq.self_mul_add
  have first : k*d ≡ c [MOD q] := by
    apply Nat.ModEq.add_left_cancel' p
    calc
      p+k*d ≡ p*(k*j)+k*d [MOD q] := by simpa using (hjq.symm.mul_left p).add_right (k*d)
      _ = k*(p*j+d) := by ring
      _ ≡ 0 [MOD q] := (dvd_mul_of_dvd_right test k).modEq_zero_nat
      _ ≡ p+c [MOD q] := res.zero_modEq_nat
  have second : k*(c*e) ≡ 1 [MOD q] := by
    calc
      k*(c*e) ≡ k*(k*d*e) [MOD q] := (first.symm.mul_right e).mul_left k
      _ = (k*j)^2 := by rw [mul_pow,hde]; ring
      _ ≡ 1 [MOD q] := by simpa using hjq.pow 2
  have cq : c < q := by
    have h1 : c ≤ c^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hc
    have h2 : c^2 ≤ c^2*s^2 := Nat.le_mul_of_pos_right _ (pow_pos hs 2)
    rw [mul_assoc 4] at big
    omega
  obtain ⟨u,hu,eq1⟩ := positive_digit cq hn first
  obtain ⟨v,hv,eq2⟩ := positive_digit (show 1 < q by omega)
    (show ¬ k ∣ 1 by simp [show k ≠ 1 by omega]) second
  have eq : (c + u*q) * (1 + v*q) = c * (s*q+1)^2 := by
    rw [← eq1, ← eq2, ← hg, mul_pow, hde]
    ring
  have slope := recover_slope hc hs hu hv big eq
  apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
  rw [eq1, slope, mul_left_comm k c j, hg]
  ring

/-- The multiplier must absorb c even if the original successful
certificate was presented as an arbitrary pair of denominators. -/
theorem rigid_multiplier {k p j s q c : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hj : 0 < j) (hs : 0 < s) (hc : 0 < c) (hn : ¬ k ∣ c) (hg : k*j = s*q+1)
    (small : k*j-1 < p) (res : q ∣ p+c) (big : 4*c^2*s^2 < q)
    (hit : AtMultiplier k p j) : c ∣ j := by
  obtain ⟨d,hd,test⟩ := (atMultiplier_iff hk hp hj small).mp hit
  have div : q ∣ k*j-1 := by rw [hg,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have force := rigid_divisor hk hs hc hn hg res big hd (div.trans test)
  rw [force, pow_two] at hd
  exact Nat.dvd_of_mul_dvd_mul_right hj hd

#print axioms rigid_divisor
#print axioms rigid_multiplier

end ErdosStraus.PrimeMultiplierFrontier
