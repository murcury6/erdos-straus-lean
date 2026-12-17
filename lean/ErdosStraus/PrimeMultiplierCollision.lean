import ErdosStraus.PrimeMultiplierRigidity

namespace ErdosStraus.PrimeMultiplierFrontier

/-- Necessary equations and bounds for a nonstandard divisor in the
multiplier construction. The smaller of u and C*v controls the count. -/
structure MultiplierCollision (C s q u v Δ : ℕ) : Prop where
  pos : 0 < Δ
  deficit : Δ + u*v = C*s^2
  balance : Δ*q + 2*C*s = u + C*v
  amin : 0 < min u (C*v)
  small : min u (C*v) < C*s
  identity : Δ * (min u (C*v) * q + C) = (C*s - min u (C*v))^2
  bound : min u (C*v) * Δ * q ≤ C^2*s^2

/-- The weaker size bound q > 2Cs leaves only the standard slope and
collisions constrained by a product bound and an exact square identity. -/
theorem collision_dichotomy {C s q u v : ℕ} (hc : 0 < C) (hu : 0 < u) (hv : 0 < v)
    (big : 2*C*s < q) (coeff : u + C*v + u*v*q = 2*C*s + C*s^2*q) :
    u = C*s ∨ ∃ Δ : ℕ, MultiplierCollision C s q u v Δ := by
  have upper : u*v ≤ C*s^2 := by
    by_contra! lt
    have hmul := Nat.mul_le_mul_right q (show C*s^2 + 1 ≤ u*v by omega)
    rw [Nat.add_mul, one_mul] at hmul
    omega
  rcases upper.eq_or_lt with eq | lt
  · left
    rw [eq] at coeff
    have sum : u + C*v = 2*C*s := Nat.add_right_cancel coeff
    have square : (u + C*v)^2 = 4*C*(u*v) := by rw [sum,eq]; ring
    have sqInt : ((u:ℤ) + C*v)^2 = 4*C*(u*v) := by exact_mod_cast square
    have sub : ((u:ℤ) - C*v)^2 = 0 := by linarith only [sqInt]
    have same : u = C*v := by exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp sub)
    rw [mul_assoc 2] at sum
    omega
  right
  let Δ := C*s^2 - u*v
  let a := min u (C*v)
  have pos : 0 < Δ := Nat.sub_pos_of_lt lt
  have deficit : Δ + u*v = C*s^2 := Nat.sub_add_cancel upper
  have balance : Δ*q + 2*C*s = u + C*v := by
    rw [← deficit, Nat.add_mul] at coeff
    omega
  have small : a < C*s := by
    by_contra! le
    have lower := Nat.mul_le_mul (le.trans (min_le_left u (C*v)))
      (le.trans (min_le_right u (C*v)))
    exact (Nat.mul_lt_mul_of_pos_left lt hc).not_ge (by
      calc
        C*(C*s^2) = (C*s)*(C*s) := by ring
        _ ≤ u*(C*v) := lower
        _ = C*(u*v) := by ring)
  have amin : 0 < a := lt_min hu (Nat.mul_pos hc hv)
  have pair : a*(u+C*v) = a^2 + u*(C*v) := by
    rcases le_total u (C*v) with h | h
    · rw [show a = u from min_eq_left h]; ring
    · rw [show a = C*v from min_eq_right h]; ring
  have identity : Δ * (a*q + C) = (C*s - a)^2 := by
    zify [small.le] at deficit balance pair ⊢
    linear_combination (C:ℤ)*deficit + (a:ℤ)*balance + pair
  refine ⟨Δ, pos, deficit, balance, amin, small, identity, ?_⟩
  calc
    a * Δ * q = Δ * (a*q) := by ring
    _ ≤ Δ * (a*q + C) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _ = (C*s-a)^2 := identity
    _ ≤ (C*s)^2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
    _ = C^2*s^2 := mul_pow ..

/-- When c divides both C and r*q+1, a competing divisor forces the
congruence Δ ≡ -r*u modulo c. No primality of c is required. -/
theorem collision_congruence {C s q u v Δ c r : ℕ} (collision : MultiplierCollision C s q u v Δ)
    (hc : c ∣ C) (hr : c ∣ r*q + 1) : c ∣ Δ + r*u := by
  have extra : c ∣ r*(C*v) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hc v) r
  apply (Nat.dvd_add_left extra).mp
  have eq : Δ + r*u + r*(C*v) = Δ*(r*q+1) + (r*2*s)*C := by
    rw [add_assoc, ← mul_add, ← collision.balance]
    ring
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right hc _)

/-- A positive pair (a, Δ) determines at most one q for fixed C and s. -/
theorem collision_q_unique {C s a Δ q q' : ℕ} (ha : 0 < a) (hd : 0 < Δ)
    (h : Δ * (a*q + C) = (C*s-a)^2) (h' : Δ * (a*q' + C) = (C*s-a)^2) : q = q' := by
  have pair := Nat.eq_of_mul_eq_mul_left hd (h.trans h'.symm)
  exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel pair)

private theorem positive_quotient {q x y : ℕ} (lt : y < q) (ne : x ≠ y)
    (cls : x ≡ y [MOD q]) : ∃ w : ℕ, 0 < w ∧ x = y + w*q := by
  change x % q = y % q at cls
  rw [Nat.mod_eq_of_lt lt] at cls
  have eq := Nat.mod_add_div x q
  rw [cls, Nat.mul_comm q] at eq
  refine ⟨x/q, Nat.pos_of_ne_zero fun zero => ne ?_, eq.symm⟩
  simpa [zero] using eq.symm

/-- Convert an actual divisor certificate to the algebraic alternative.
Only its congruence modulo q is used, even if the gap s*q is larger. -/
theorem collision_of_divisor {k p i s q C d : ℕ} (hk : 1 < k) (hs : 0 < s)
    (hc : 0 < C) (hn : ¬ k ∣ C) (hg : k*i = s*q+1) (res : q ∣ p+C)
    (big : 2*C*s < q) (hd : d ∣ i^2) (test : q ∣ p*i+d) :
    d = C*i ∨ ∃ e u v Δ : ℕ, i^2 = d*e ∧ k*d = C + u*q ∧
      k*(C*e) = 1 + v*q ∧ MultiplierCollision C s q u v Δ := by
  obtain ⟨e,hde⟩ := hd
  have gap : k*i ≡ 1 [MOD q] := by
    rw [hg, Nat.mul_comm s q]
    exact Nat.ModEq.self_mul_add
  have first : k*d ≡ C [MOD q] := by
    apply Nat.ModEq.add_left_cancel' p
    calc
      p+k*d ≡ p*(k*i)+k*d [MOD q] := by simpa using (gap.symm.mul_left p).add_right (k*d)
      _ = k*(p*i+d) := by ring
      _ ≡ 0 [MOD q] := (dvd_mul_of_dvd_right test k).modEq_zero_nat
      _ ≡ p+C [MOD q] := res.zero_modEq_nat
  have second : k*(C*e) ≡ 1 [MOD q] := by
    calc
      k*(C*e) ≡ k*(k*d*e) [MOD q] := (first.symm.mul_right e).mul_left k
      _ = (k*i)^2 := by rw [mul_pow,hde]; ring
      _ ≡ 1 [MOD q] := by simpa using gap.pow 2
  have cq : C < q := by
    have := Nat.le_mul_of_pos_right (2*C) hs
    omega
  obtain ⟨u,hu,eq1⟩ := positive_quotient cq (fun eq => hn ⟨d,eq.symm⟩) first
  have ne : k*(C*e) ≠ 1 := fun eq =>
    hk.not_ge (Nat.le_of_dvd (by decide) (show k ∣ 1 from ⟨C*e,eq.symm⟩))
  obtain ⟨v,hv,eq2⟩ := positive_quotient (show 1 < q by omega) ne second
  have coeff : u + C*v + u*v*q = 2*C*s + C*s^2*q := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q by omega)
    apply Nat.add_left_cancel (n := C)
    calc
      _ = (C + u*q) * (1 + v*q) := by ring
      _ = C * (s*q+1)^2 := by rw [← eq1, ← eq2, ← hg, mul_pow, hde]; ring
      _ = _ := by ring
  rcases collision_dichotomy hc hu hv big coeff with slope | ⟨Δ,collision⟩
  · left
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k by omega)
    rw [eq1, slope, mul_left_comm k C i, hg]
    ring
  · exact Or.inr ⟨e,u,v,Δ,hde,eq1,eq2,collision⟩

/-- Every competing successful multiplier which does not absorb C
supplies a positive collision, with the same q and s as its gap. -/
theorem collision_of_multiplier {k p i s q C : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (hi : 0 < i) (hs : 0 < s) (hc : 0 < C) (hn : ¬ k ∣ C) (hg : k*i = s*q+1)
    (small : k*i-1 < p) (res : q ∣ p+C) (big : 2*C*s < q)
    (hit : AtMultiplier k p i) : C ∣ i ∨ ∃ u v Δ : ℕ, MultiplierCollision C s q u v Δ := by
  obtain ⟨d,hd,test⟩ := (atMultiplier_iff hk hp hi small).mp hit
  have div : q ∣ k*i-1 := by rw [hg,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  rcases collision_of_divisor (by omega : 1 < k) hs hc hn hg res big hd (div.trans test)
      with standard | ⟨_,u,v,Δ,_,_,_,collision⟩
  · rw [standard, pow_two] at hd
    exact Or.inl (Nat.dvd_of_mul_dvd_mul_right hi hd)
  · exact Or.inr ⟨u,v,Δ,collision⟩

#print axioms collision_dichotomy
#print axioms collision_congruence
#print axioms collision_q_unique
#print axioms collision_of_divisor
#print axioms collision_of_multiplier

end ErdosStraus.PrimeMultiplierFrontier
