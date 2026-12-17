import ErdosStraus.SecondConstruction

namespace ErdosStraus

/-- A positive divisor of the squared denominator determines both terms. -/
theorem nine_binary_iff_divisor {m : ℕ} (hm : m % 9 = 2) :
    Egyptian 9 m 2 ↔ ∃ e : ℕ, e ∣ m^2 ∧ e % 9 = 7 := by
  have hmpos : 0 < m := by omega
  constructor
  · rintro ⟨ds, hlen, hpos, h⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
    have hx := hpos x (by simp)
    have hy := hpos y (by simp)
    have eqn : 9*x*y = m*x + m*y := by
      simp only [unitSum_cons, unitSum_nil, add_zero, Nat.cast_ofNat] at h
      have hx' : (x : ℚ) ≠ 0 := by positivity
      have hy' : (y : ℚ) ≠ 0 := by positivity
      have hm' : (m : ℚ) ≠ 0 := by positivity
      field_simp at h
      exact_mod_cast (show 9*(x : ℚ)*y = m*x + m*y by linarith only [h])
    have hmx : m ≤ 9*x := by
      by_contra! hlt
      have := Nat.mul_le_mul_right y hlt.le
      have := Nat.mul_pos hmpos hx
      omega
    have hmy : m ≤ 9*y := by
      by_contra! hlt
      have hle := Nat.mul_le_mul_right x hlt.le
      have := Nat.mul_pos hmpos hy
      nlinarith only [hle, eqn, this]
    refine ⟨9*x-m, ⟨9*y-m, ?_⟩, by omega⟩
    zify [hmx, hmy] at eqn ⊢
    nlinarith only [eqn]
  · rintro ⟨e, ⟨f, hfac⟩, he⟩
    have hmod : m^2 % 9 = (e*f)%9 := congrArg (· % 9) hfac
    rw [Nat.pow_mod m, hm, Nat.mul_mod, he] at hmod
    have hf : f % 9 = 7 := by omega
    let x := (m + e) / 9
    let y := (m + f) / 9
    have hx : 9*x = m+e := by dsimp [x]; omega
    have hy : 9*y = m+f := by dsimp [y]; omega
    have hxpos : 0 < x := by omega
    have hypos : 0 < y := by omega
    have hx' : e = 9*x-m := by omega
    have hy' : f = 9*y-m := by omega
    have hmx : m ≤ 9*x := by omega
    have hmy : m ≤ 9*y := by omega
    rw [hx', hy'] at hfac
    have eqn : 9*x*y = m*x+m*y := by
      zify [hmx, hmy] at hfac ⊢
      nlinarith only [hfac]
    refine ⟨[x,y], rfl, by simpa using And.intro hxpos hypos, ?_⟩
    simp only [unitSum_cons, unitSum_nil, add_zero, Nat.cast_ofNat]
    have hQ : 9*(x : ℚ)*y = m*x+m*y := by exact_mod_cast eqn
    field_simp
    linarith only [hQ]

/-- For a denominator twice an integer equal to one modulo nine, its prime
factors decide the two-term problem for numerator nine. -/
theorem nine_binary_iff_factor {v : ℕ} (hv : v % 9 = 1) :
    Egyptian 9 (2*v) 2 ↔ ∃ q : ℕ, q.Prime ∧ q ∣ v ∧ q % 9 ≠ 1 := by
  rw [nine_binary_iff_divisor (by omega : (2*v) % 9 = 2)]
  constructor
  · rintro ⟨e, hd, he⟩
    by_contra! hnone
    rw [show (2*v)^2 = 4 * v^2 by ring] at hd
    obtain ⟨s, t, hs, ht, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ht1 := Geometric.divisor_residue (by decide : 1 < 9)
      (pow_pos (by omega : 0 < v) 2)
      (fun q hq hqv => hnone q hq (hq.dvd_of_dvd_pow hqv)) ht
    have hs4 : s ≤ 4 := Nat.le_of_dvd (by decide) hs
    rw [Nat.mul_mod, ht1] at he
    omega
  · rintro ⟨q, hq, ⟨t, rfl⟩, hq1⟩
    have hq3 : ¬ 3 ∣ q := by
      intro h
      have : 3 ∣ q*t := dvd_mul_of_dvd_left h _
      omega
    have hcases : q%9=2 ∨ q%9=4 ∨ q%9=5 ∨ q%9=7 ∨ q%9=8 := by omega
    rcases hcases with h | h | h | h | h
    · refine ⟨4*q^2, ⟨t^2, by ring⟩, ?_⟩
      rw [Nat.mul_mod, Nat.pow_mod q, h]
    · exact ⟨q^2, ⟨4*t^2, by ring⟩, by rw [Nat.pow_mod q, h]⟩
    · exact ⟨q^2, ⟨4*t^2, by ring⟩, by rw [Nat.pow_mod q, h]⟩
    · exact ⟨q, ⟨4*q*t^2, by ring⟩, h⟩
    · exact ⟨2*q, ⟨2*q*t^2, by ring⟩, by rw [Nat.mul_mod, h]⟩

/-- The first denominator (p+9)/5 leaves a binary problem. At primes equal to one
modulo ninety, the cofactor (p+9)/10 decides whether this first denominator works. -/
theorem three_with_nine_shift_iff {p : ℕ} (hp : p.Prime) (hc : p % 90 = 1) :
    (∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧
      (5:ℚ)/p = unitSum (((p+9)/5)::ds)) ↔
        ∃ q : ℕ, q.Prime ∧ q ∣ (p+9)/10 ∧ q%9≠1 := by
  let U := (p+9)/10
  let x := (p+9)/5
  have hUmod : U%9=1 := by dsimp [U]; omega
  have hpm : p%9=1 := by omega
  have hmod : (p*U)%9=1 := by rw [Nat.mul_mod, hUmod, hpm]
  have hU : 0 < U := by omega
  have hx : x = 2*U := by dsimp [x,U]; omega
  have hp' := hp.pos
  have hid : 10*U = p+9 := by dsimp [U]; omega
  have hidQ : 10*(U : ℚ) = p+9 := by exact_mod_cast hid
  have split : (5 : ℚ)/p = 1/(x : ℚ) + 9/((2*(p*U):ℕ):ℚ) := by
    rw [hx]
    push_cast
    field_simp
    linarith only [hidQ]
  have hbinary : Egyptian 9 (2*(p*U)) 2 ↔ ∃ q : ℕ, q.Prime ∧ q ∣ U ∧ q%9≠1 := by
    rw [nine_binary_iff_factor hmod]
    constructor
    · rintro ⟨q,hq,hd,hq9⟩
      rcases hq.dvd_mul.mp hd with hd | hd
      · have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
        exact (hq9 (e ▸ hpm)).elim
      · exact ⟨q,hq,hd,hq9⟩
    · rintro ⟨q,hq,hd,hq9⟩
      exact ⟨q,hq,dvd_mul_of_dvd_right hd p,hq9⟩
  constructor
  · rintro ⟨ds,hlen,hpos,heq⟩
    change (5:ℚ)/p = unitSum (x::ds) at heq
    rw [unitSum_cons,split,add_right_inj] at heq
    exact hbinary.mp ⟨ds,hlen,hpos,heq⟩
  · intro h
    obtain ⟨ds,hlen,hpos,heq⟩ := hbinary.mpr h
    refine ⟨ds,hlen,hpos,?_⟩
    change (5:ℚ)/p = unitSum (x::ds)
    rw [unitSum_cons,split]
    exact congrArg (1/(x:ℚ) + ·) heq

#print axioms three_with_nine_shift_iff

/-- At x=6 the prescribed first denominator 38 fails, yet a different
three-term representation exists. This is an actual exception to fixed-first
coverage on the quadratic family, not an exception to the ternary assertion. -/
theorem prime_181_fixed_first_exception :
    (¬ ∃ ds : List ℕ, ds.length = 2 ∧ (∀ d ∈ ds, 0 < d) ∧
      (5:ℚ)/181 = unitSum (38::ds)) ∧ Egyptian 5 181 3 := by
  constructor
  · intro h
    obtain ⟨q,hq,hd,hr⟩ := (three_with_nine_shift_iff (p:=181) (by norm_num) (by decide)).mp h
    change q ∣ 19 at hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp hd
    exact hr (by decide)
  · refine ⟨[39,507,91767],rfl,?_,?_⟩
    · simp
    · norm_num

end ErdosStraus
