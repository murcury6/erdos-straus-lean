import ErdosStraus.CompositeShiftFrontier

namespace ErdosStraus.BinaryNine

/-- Classes 1, 2, 3 stand for the inverse pairs {2,5}, {4,7}, and the singleton {8}. -/
def kind (a : ZMod 9) : Fin 4 :=
  match a.val with
  | 2 | 5 => 1
  | 4 | 7 => 2
  | 8 => 3
  | _ => 0

def countGenerators (l : List ℕ) : ℕ := l.countP (fun q => kind q == 1)
def containsKind (l : List ℕ) (i : Fin 4) : Bool := l.any (fun q => kind q == i)

/-- Positive binary solutions occur precisely for these three factor patterns. -/
def passes (l : List ℕ) : Prop :=
  containsKind l 3 = true ∨
    (containsKind l 2 = true ∧ 0 < countGenerators l) ∨ 3 ≤ countGenerators l

private def reachable (n : ℕ) (r : ZMod 9) : Prop :=
  ∃ d : ℕ, d ∣ n^2 ∧ (d : ZMod 9) = n*r

private theorem reachable_prime {n q : ℕ} (hq : q.Prime) (hu : (q : ZMod 9)^6 = 1)
    (r : ZMod 9) : reachable (n*q) r ↔
      reachable n (r*q) ∨ reachable n r ∨ reachable n (r*(q : ZMod 9)^5) := by
  unfold reachable
  simp only [mul_pow, Nat.cast_mul]
  have cancel (a b : ZMod 9) (h : a*q = b*q) : a = b := by
    calc a = a*(q:ZMod 9)^6 := by rw [hu, mul_one]
         _ = (a*q)*(q:ZMod 9)^5 := by ring
         _ = (b*q)*(q:ZMod 9)^5 := by rw [h]
         _ = b*(q:ZMod 9)^6 := by ring
         _ = b := by rw [hu, mul_one]
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hq).mp hb
    interval_cases i
    · exact Or.inl ⟨a,ha,by simpa [mul_assoc,mul_comm,mul_left_comm] using he⟩
    · right; left
      exact ⟨a,ha,cancel _ _ (by simpa [mul_assoc,mul_comm,mul_left_comm] using he)⟩
    · right; right
      push_cast at he
      have hh : (a:ZMod 9)*q = n*r := cancel _ _ (by
        simpa [pow_two,mul_assoc,mul_comm,mul_left_comm] using he)
      refine ⟨a,ha,?_⟩
      calc (a:ZMod 9) = a*(q:ZMod 9)^6 := by rw [hu,mul_one]
           _ = (a*q)*(q:ZMod 9)^5 := by ring
           _ = n*(r*(q:ZMod 9)^5) := by rw [hh]; ring
  · rintro (⟨a,ha,he⟩ | ⟨a,ha,he⟩ | ⟨a,ha,he⟩)
    · exact ⟨a,dvd_mul_of_dvd_left ha _,by rw [he]; ring⟩
    · exact ⟨a*q,Nat.mul_dvd_mul ha ⟨q,by ring⟩,by push_cast; rw [he]; ring⟩
    · refine ⟨a*q^2,Nat.mul_dvd_mul ha dvd_rfl,?_⟩
      push_cast
      rw [he]
      calc _ = ((n:ZMod 9)*q*r)*(q:ZMod 9)^6 := by ring
           _ = _ := by rw [hu,mul_one]

private def cap (n : ℕ) : Fin 4 := ⟨min 3 n, by omega⟩

private def won (j : Fin 4) (b c : Bool) : Bool :=
  c || (b && decide (0 < j.val)) || decide (j.val = 3)

private def mask (j : Fin 4) (b : Bool) (r : ZMod 9) : Bool :=
  decide (r = 1) || ((kind r == 1) && decide (0 < j.val)) ||
    ((kind r == 2) && (b || decide (2 ≤ j.val)))

private def lower (j : Fin 4) (b c : Bool) (r : ZMod 9) : Bool :=
  if won j b c then r = -1 else mask j b r

private def upper (j : Fin 4) (b c : Bool) (r : ZMod 9) : Bool :=
  won j b c || mask j b r

private def ext (f : ZMod 9 → Bool) (a r : ZMod 9) : Bool :=
  f (r*a) || f r || f (r*a^5)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem step : ∀ (j : Fin 4) (b c : Bool) (a r : ZMod 9), a^6 = 1 →
    let j' := cap (j.val + if kind a = 1 then 1 else 0)
    let b' := (kind a == 2) || b
    let c' := (kind a == 3) || c
    (lower j' b' c' r → ext (lower j b c) a r) ∧
    (ext (upper j b c) a r → upper j' b' c' r) := by decide +kernel

private theorem bounds (l : List ℕ) (hp : ∀ q ∈ l, q.Prime ∧ (q : ZMod 9)^6 = 1) :
    let j := cap (countGenerators l)
    let b := containsKind l 2
    let c := containsKind l 3
    ∀ r : ZMod 9, (lower j b c r → reachable l.prod r) ∧
      (reachable l.prod r → upper j b c r) := by
  induction l with
  | nil =>
    change ∀ r : ZMod 9, (lower 0 false false r → reachable 1 r) ∧
      (reachable 1 r → upper 0 false false r)
    intro r
    have hh : reachable 1 r ↔ r=1 := by simp [reachable,eq_comm]
    rw [hh]
    clear hh
    revert r
    decide +kernel
  | cons q l ih =>
    obtain ⟨hq,hu⟩ := hp q (by simp)
    specialize ih (fun p h => hp p (List.mem_cons_of_mem _ h))
    let j := cap (countGenerators l)
    let b := containsKind l 2
    let c := containsKind l 3
    have hj : cap (countGenerators (q::l)) =
        cap (j.val + if kind (q:ZMod 9) = 1 then 1 else 0) := by
      apply Fin.ext
      by_cases h : kind (q:ZMod 9)=1
      all_goals simp [j,cap,countGenerators,h]
      all_goals omega
    dsimp only
    intro r
    rw [List.prod_cons, Nat.mul_comm q l.prod, reachable_prime hq hu, hj]
    obtain ⟨hl,hh⟩ := step j b c q r hu
    simp only [ext,Bool.or_eq_true] at hl hh
    constructor
    · intro h
      rcases hl h with (h|h)|h
      · exact Or.inl ((ih _).1 h)
      · exact Or.inr (Or.inl ((ih _).1 h))
      · exact Or.inr (Or.inr ((ih _).1 h))
    · rintro (h|h|h)
      · exact hh (Or.inl (Or.inl ((ih _).2 h)))
      · exact hh (Or.inl (Or.inr ((ih _).2 h)))
      · exact hh (Or.inr ((ih _).2 h))

/-- Huang–Vaughan's binary exception predicate for every reduced denominator at nine. -/
theorem binary_nine_iff {n : ℕ} (hn : 0 < n) (hc : n.Coprime 9) :
    Egyptian 9 n 2 ↔ passes n.primeFactorsList := by
  let l := n.primeFactorsList
  have hprod : l.prod = n := Nat.prod_primeFactorsList hn.ne'
  have allUnits : ∀ a b : ZMod 9, a*b=1 → a^6=1 := by decide +kernel
  have hp (q : ℕ) (hq : q∈l) : q.Prime ∧ (q : ZMod 9)^6=1 := by
    have hcop := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hq)
    let u := ZMod.unitOfCoprime q hcop
    exact ⟨Nat.prime_of_mem_primeFactorsList hq, allUnits u (↑u⁻¹) u.val_inv⟩
  rw [CompositeShift.binary_iff_divisor (by decide) hn hc]
  rw [← mul_neg_one (n : ZMod 9)]
  change reachable n (-1) ↔ passes l
  have hh := bounds l hp (-1)
  rw [hprod] at hh
  have ends : ∀ (j : Fin 4) (b c : Bool),
      (upper j b c (-1) → won j b c) ∧ (won j b c → lower j b c (-1)) := by decide +kernel
  have he := ends (cap (countGenerators l)) (containsKind l 2) (containsKind l 3)
  have test : won (cap (countGenerators l)) (containsKind l 2) (containsKind l 3) ↔ passes l := by
    cases h₂ : containsKind l 2 <;> cases h₃ : containsKind l 3 <;>
      simp [won,passes,cap,h₂,h₃]
  exact ⟨fun h => test.mp (he.1 (hh.2 h)),fun h => hh.1 (he.2 (test.mpr h))⟩

/-- Denominators divisible by three exactly once reduce to the numerator-three criterion. -/
theorem nine_over_three_mul_iff {m : ℕ} (hm : 0 < m) (hc : ¬ 3 ∣ m) :
    Egyptian 9 (3*m) 2 ↔ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q%3=2 := by
  have heq : (9:ℚ)/(3*m) = 3/m := by field_simp; ring
  have reduce : Egyptian 9 (3*m) 2 ↔ Egyptian 3 m 2 := by
    simp only [Egyptian,Nat.cast_mul,Nat.cast_ofNat,heq]
  rw [reduce,CompositeShift.binary_iff_divisor (by decide) hm
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hc).symm)]
  have castOfMod {v : ℕ} {a : ZMod 3} (h : v%3=a.val) : (v : ZMod 3)=a :=
    ZMod.val_injective 3 (by simpa [ZMod.val_natCast] using h)
  constructor
  · rintro ⟨d,hd,he⟩
    by_contra! hnone
    have allOne : Geometric.AllPrimeFactorsOne 3 m := by
      intro q hq hqm
      have hn := hnone q hq hqm
      have h₃ : ¬3∣q := fun hh => hc (hh.trans hqm)
      omega
    have m1 : (m : ZMod 3)=1 := castOfMod
      (Geometric.divisor_residue (by decide) hm allOne (dvd_refl m))
    have d1 : (d : ZMod 3)=1 := castOfMod
      (Geometric.divisor_residue (by decide) (pow_pos hm 2)
        (fun q hq hd' => allOne q hq (hq.dvd_of_dvd_pow hd')) hd)
    rw [d1,m1] at he
    exact (by decide : (1:ZMod 3) ≠ -1) he
  · rintro ⟨q,_,hq,hq3⟩
    refine ⟨m*q,by simpa [pow_two] using Nat.mul_dvd_mul_left m hq,?_⟩
    have hneg : (q : ZMod 3) = -1 := castOfMod hq3
    push_cast
    rw [hneg,mul_neg_one]

/-- Numerators reducing to one always have two positive terms. -/
theorem nine_over_nine_mul {m : ℕ} (hm : 0<m) : Egyptian 9 (9*m) 2 := by
  have base : Egyptian 9 9 2 := by
    refine ⟨[2,2], rfl, ?_, ?_⟩ <;> norm_num
  simpa [Nat.mul_comm] using egyptian_scale hm base

/-- The two disjoint exceptional families on reduced denominators.
In the second family the nonidentity factors are exactly one or two
generators, including repeated occurrences of a prime. -/
theorem reduced_exception_families {n : ℕ} (hn : 0<n) (hc : n.Coprime 9) :
    let l := n.primeFactorsList
    ¬Egyptian 9 n 2 ↔
      (containsKind l 3 = false ∧ countGenerators l = 0) ∨
      (containsKind l 3 = false ∧ containsKind l 2 = false ∧
        (countGenerators l = 1 ∨ countGenerators l = 2)) := by
  dsimp only
  rw [binary_nine_iff hn hc]
  unfold passes
  cases ha : containsKind n.primeFactorsList 3 <;>
    cases hb : containsKind n.primeFactorsList 2 <;>
    simp <;> omega

/-- A single decision criterion covering positive denominators, including
the two possible cancellations of the numerator. -/
theorem binary_nine_all {n : ℕ} (hn : 0<n) :
    Egyptian 9 n 2 ↔
      if 9 ∣ n then True else if 3 ∣ n then
        ∃ q : ℕ, q.Prime ∧ q ∣ n/3 ∧ q%3=2
      else passes n.primeFactorsList := by
  split_ifs with h₉ h₃
  · obtain ⟨m,rfl⟩ := h₉
    exact iff_true_intro (nine_over_nine_mul (by omega))
  · obtain ⟨m,rfl⟩ := h₃
    simpa using nine_over_three_mul_iff (m:=m) (by omega) (by omega)
  · have h := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h₃).symm
    exact binary_nine_iff hn (h.pow_right 2)

end ErdosStraus.BinaryNine
