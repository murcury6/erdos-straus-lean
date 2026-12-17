import ErdosStraus.Reductions
import Mathlib.Data.Nat.Factorial.Basic

namespace ErdosStraus

private theorem egyptian_combine {k n a u b v l t : ℕ} (ha : Egyptian a u l)
    (hb : Egyptian b v t) (he : (k : ℚ)/n = (a : ℚ)/u + (b : ℚ)/v) :
    Egyptian k n (l+t) := by
  obtain ⟨xs,hx,px,ex⟩ := ha
  obtain ⟨ys,hy,py,ey⟩ := hb
  refine ⟨xs++ys, by simp [hx,hy], ?_, by rw [unitSum_append,←ex,←ey,he]⟩
  intro d hd
  exact (List.mem_append.mp hd).elim (px d) (py d)

private theorem child_identity (a b t : ℕ) :
    (((a+b : ℕ) : ℚ) / ((a+b)*t+1 : ℕ)) =
    (a : ℚ)/(a*t+1 : ℕ) + (b : ℚ)/(((a+b)*t+1)*(a*t+1) : ℕ) := by
  push_cast
  field_simp
  ring

/-- For n=(a+b)t+1, put D=at+1. Both a/D and b/D can be used as a smaller problem. -/
theorem child_transfer_left {a b t l : ℕ} (h : Egyptian a (a*t+1) l) :
    Egyptian (a+b) ((a+b)*t+1) (l+b) := by
  exact egyptian_combine h (egyptian_equal_terms b (by positivity)) (child_identity a b t)

theorem child_transfer_right {a b t l : ℕ} (h : Egyptian b (a*t+1) l) :
    Egyptian (a+b) ((a+b)*t+1) (a+l) := by
  exact egyptian_combine (egyptian_equal_terms a (by positivity))
    (egyptian_scale (m := (a+b)*t+1) (by positivity) h) (child_identity a b t)

abbrev Fails (k n : ℕ) : Prop := ¬ Egyptian k n (k-1)

/-- Adding copies of 1/n propagates success upward in the numerator at fixed n. -/
theorem failure_lower_numerator {k i n : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hn : 0 < n)
    (h : Fails k n) : Fails i n := by
  intro e
  have hh := egyptian_combine e (egyptian_equal_terms (k-i) hn)
    (k := i+(k-i)) (n := n) (by push_cast; ring)
  exact h (by simpa [show i+(k-i)=k by omega,show i-1+(k-i)=k-1 by omega] using hh)

/-- Every intermediate numerator has three failed children, including the
unchanged denominator and the two generally different affine denominators. -/
theorem failure_intermediate_children {k i t : ℕ} (hi : 2 ≤ i) (hik : i < k)
    (h : Fails k (k*t+1)) :
    Fails i (k*t+1) ∧ Fails i (i*t+1) ∧ Fails i ((k-i)*t+1) := by
  have hsum : i+(k-i) = k := by omega
  have hsum' : k-i+i = k := by omega
  refine ⟨?_,?_,?_⟩
  · exact failure_lower_numerator (by omega) (by omega) (by positivity) h
  · intro e
    exact h (by simpa [hsum,show i-1+(k-i)=k-1 by omega] using
      (child_transfer_left (b := k-i) e))
  · intro e
    exact h (by simpa [hsum',show (k-i)+(i-1)=k-1 by omega] using
      (child_transfer_right (a := k-i) e))

/-- Failure propagates to each positive divisor of its denominator. -/
theorem failure_at_divisor {k d n : ℕ} (hn : 0 < n) (hd : d ∣ n) (h : Fails k n) :
    Fails k d := fun e => h (egyptian_of_dvd hn hd e)

/-- A modulus necessary for failure at numerator k. -/
def Necessary (k M : ℕ) : Prop := ∀ n : ℕ, 2 ≤ n → Fails k n → M ∣ n-1

theorem necessary_succ {k M : ℕ} (hk : 2 ≤ k) (hM : Necessary k M) :
    Necessary (k+1) ((k+1)*M) := by
  intro n hn hf
  let t := n/(k+1)
  have he : n = (k+1)*t+1 := by
    have hh := Nat.mod_add_div n (k+1)
    rw [failure_mod_one (by omega) hn hf] at hh
    simpa [t,Nat.add_comm] using hh.symm
  have ht : 0 < t := Nat.pos_of_ne_zero (fun ht => by
    rw [ht, Nat.mul_zero, Nat.zero_add] at he
    omega)
  have hl : Fails k (1*t+1) := by
    have h' : Fails (k+1) ((k+1)*t+1) := he ▸ hf
    simpa using (failure_intermediate_children hk (Nat.lt_succ_self k) h').2.2
  have hm := hM (t+1) (by omega) (by simpa using hl)
  simp only [Nat.add_sub_cancel] at hm
  simpa [he] using (Nat.mul_dvd_mul_left (k+1) hm)

/-- A necessary modulus at numerator b multiplies by (b+1)...(b+m) at b+m. -/
theorem necessary_ascFactorial {b M : ℕ} (hb : 2 ≤ b) (hM : Necessary b M) (m : ℕ) :
    Necessary (b+m) (M * (b+1).ascFactorial m) := by
  induction m with
  | zero => simpa using hM
  | succ m ih =>
    have hh := necessary_succ (by omega : 2 ≤ b+m) ih
    rw [Nat.ascFactorial_succ]
    convert hh using 1; ring

theorem necessary_factorial_from_six {B k : ℕ} (hB : Necessary 6 B) (hk : 6 ≤ k) :
    Necessary k (B * (k.factorial / (6 : ℕ).factorial)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← Nat.ascFactorial_eq_div]
  exact necessary_ascFactorial (by decide) hB m

theorem egyptian_of_necessary_bound {k M n : ℕ} (hM : Necessary k M)
    (hn : 2 ≤ n) (hb : n ≤ M) : Egyptian k n (k-1) := by
  by_contra hf
  have := Nat.le_of_dvd (show 0 < n-1 by omega) (hM n hn hf)
  omega

/-- At k≥11, every affine child 1+at, 1≤a≤k, fails at six. -/
theorem failure_six_all_children {k a t : ℕ} (hk : 11 ≤ k) (ha : 1 ≤ a) (hak : a ≤ k)
    (h : Fails k (k*t+1)) : Fails 6 (a*t+1) := by
  by_cases he : a = k
  · subst a
    exact failure_lower_numerator (by decide) (by omega) (by positivity) h
  by_cases h6 : 6 ≤ a
  · exact failure_lower_numerator (by decide) h6 (by positivity)
      (failure_intermediate_children (by omega : 2 ≤ a) (by omega) h).2.1
  · have hc := (failure_intermediate_children (by omega : 2 ≤ k-a) (by omega) h).2.2
    rw [show k-(k-a)=a by omega] at hc
    exact failure_lower_numerator (by decide) (by omega) (by positivity) hc

/-- At every prime divisor of every one of those k children, the modulus at six is forced. -/
theorem prime_factors_of_all_children {B k a t p : ℕ} (hB : Necessary 6 B)
    (hk : 11 ≤ k) (ha : 1 ≤ a) (hak : a ≤ k) (h : Fails k (k*t+1))
    (hp : p.Prime) (hd : p ∣ a*t+1) : B ∣ p-1 :=
  hB p hp.two_le (failure_at_divisor (by positivity) hd (failure_six_all_children hk ha hak h))

/-- The product of the selected indices in the interval b+1,...,b+m. -/
def selectedProduct (pick : ℕ → Bool) (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 =>
    if pick (b+m+1) then (b+m+1) * selectedProduct pick b m else selectedProduct pick b m

/-- Each subset of intervening levels gives a failed child at the base numerator.
Writing the quotient through a witness also proves that it is integral. -/
theorem failure_selected_levels {b : ℕ} (hb : 2 ≤ b) (pick : ℕ → Bool)
    (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (h : Fails (b+m) n) :
    ∃ t : ℕ, n = selectedProduct pick b m * t + 1 ∧ Fails b (t+1) := by
  induction m generalizing n with
  | zero =>
    refine ⟨n-1,by simp [selectedProduct]; omega,?_⟩
    simpa [show n-1+1=n by omega] using h
  | succ m ih =>
    let k := b+m+1
    have hk : 2 ≤ k := by dsimp [k]; omega
    change Fails k n at h
    cases he : pick (b+m+1) with
    | false =>
      simpa [selectedProduct,he] using ih hn (failure_lower_numerator
        (by omega : 1 ≤ b+m) (by dsimp [k]; omega) (by omega) h)
    | true =>
      let u := n/k
      have hu : n=k*u+1 := by
        have hh := Nat.mod_add_div n k
        rw [failure_mod_one hk hn h] at hh
        simpa [u,Nat.add_comm] using hh.symm
      have hu' : 0 < u := Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero,Nat.zero_add] at hu; omega)
      have hc := (failure_intermediate_children (by omega : 2 ≤ b+m)
        (by dsimp [k]; omega : b+m<k) (hu ▸ h)).2.2
      have hk' : k - (b+m) = 1 := by dsimp [k]; omega
      rw [hk',one_mul] at hc
      obtain ⟨t,ht,hf⟩ := ih (by omega : 2 ≤ u+1) hc
      have hprod : u = selectedProduct pick b m * t := by omega
      refine ⟨t,?_,hf⟩
      simp only [selectedProduct,he,if_true]
      rw [hu,hprod]
      dsimp [k]; ring

end ErdosStraus



