import ErdosStraus.BinaryCompletionCount
import ErdosStraus.ThreeShiftFrontier

namespace ErdosStraus
namespace Nineteen

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- The absolute value of the centered discrete logarithm to base 2 modulo 19.
The unused value at zero is set to zero. -/
def weight (q : ZMod 19) : ℕ :=
  match q.val with
  | 2 | 10 => 1
  | 4 | 5 => 2
  | 8 | 12 => 3
  | 16 | 6 => 4
  | 13 | 3 => 5
  | 7 | 11 => 6
  | 14 | 15 => 7
  | 9 | 17 => 8
  | 18 => 9
  | _ => 0

private def reachable (N : ℕ) (z : ZMod 19) : Prop :=
  (N:ZMod 19)*z ∈ (N^2).divisors.image (fun D : ℕ => (D:ZMod 19))

private lemma reachable_iff (N : ℕ) (hN : N ≠ 0) (z : ZMod 19) :
    reachable N z ↔ ∃ D : ℕ, D ∣ N^2 ∧ (D:ZMod 19) = N*z := by
  simp [reachable, hN]

private lemma reachable_prime {N q : ℕ} (hN : 0 < N) (hp : q.Prime)
    (hq : (q:ZMod 19) ≠ 0) (z : ZMod 19) :
    reachable (N*q) z ↔ reachable N (z*q) ∨ reachable N z ∨ reachable N (z/q) := by
  simp only [reachable_iff _ (Nat.mul_pos hN hp.pos).ne',reachable_iff _ hN.ne',mul_pow,Nat.cast_mul]
  constructor
  · rintro ⟨D,hd,he⟩
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
    interval_cases i
    · left
      refine ⟨a,ha,?_⟩
      simpa [mul_assoc,mul_comm,mul_left_comm] using he
    · right; left
      refine ⟨a,ha,?_⟩
      push_cast at he
      apply mul_right_cancel₀ hq
      simpa [mul_assoc,mul_comm,mul_left_comm] using he
    · right; right
      refine ⟨a,ha,?_⟩
      push_cast at he
      have h : (a:ZMod 19)*q = N*z := by
        apply mul_right_cancel₀ hq
        simpa [pow_two,mul_assoc,mul_comm,mul_left_comm] using he
      rw [← mul_div_assoc]
      exact (eq_div_iff hq).mpr h
  · rintro (⟨a,ha,he⟩ | ⟨a,ha,he⟩ | ⟨a,ha,he⟩)
    · exact ⟨a,dvd_mul_of_dvd_left ha _,by rw [he]; ring⟩
    · exact ⟨a*q,Nat.mul_dvd_mul ha (by exact ⟨q,by ring⟩),by push_cast; rw [he]; ring⟩
    · refine ⟨a*q^2,Nat.mul_dvd_mul ha dvd_rfl,?_⟩
      push_cast; rw [he]; field_simp

-- States 0 through 6 track the total weight below the threshold. State 7
-- tracks a factor of weight 6 in the absence of any weight outside {0,6}.
-- State 8 records that -1 is already reachable.
private def classify (n : ℕ) (six : Bool) : Fin 9 :=
  if six then if n=0 then 7 else 8 else if hn : n<7 then ⟨n,by omega⟩ else 8

private def step (s : Fin 9) (w : ℕ) : Fin 9 :=
  if s=8 then 8 else if s=7 then (if w=0 ∨ w=6 then 7 else 8)
  else classify (s.val + if w=6 then 0 else w) (w=6)

private def mask (s : Fin 9) (z : ZMod 19) : Bool :=
  z≠0 && (if s=7 then weight z % 6 ≠ 3 else weight z ≤ s.val+2)

private def lower (s : Fin 9) (z : ZMod 19) : Bool := if s=8 then z = -1 else mask s z
private def upper (s : Fin 9) (z : ZMod 19) : Bool := s=8 || mask s z

private def extend (f : ZMod 19 → Bool) (a z : ZMod 19) : Bool :=
  f (z*a) || f z || f (z*a^17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private lemma transitions : ∀ (s : Fin 9) (a z : ZMod 19), a ≠ 0 →
    (lower (step s (weight a)) z → extend (lower s) a z) ∧
    (extend (upper s) a z → upper (step s (weight a)) z) := by decide +kernel

private def offWeight (l : List ℕ) : ℕ :=
  (l.map (fun q => let w := weight (q:ZMod 19); if w=6 then 0 else w)).sum

private def hasSix (l : List ℕ) : Bool := l.any (fun q => weight (q:ZMod 19)=6)

private lemma classify_step (n w : ℕ) (b : Bool) :
    step (classify n b) w = classify (n + if w=6 then 0 else w) (decide (w=6) || b) := by
  cases b <;> by_cases h : n<7 <;> by_cases hw : w=6 <;> by_cases hn : n=0 <;>
    simp [classify,step,h,hw,hn,Fin.ext_iff] <;> (try split_ifs) <;> omega

private lemma state_bounds (l : List ℕ) (hp : ∀ q ∈ l, q.Prime ∧ (q:ZMod 19) ≠ 0) :
    let s := classify (offWeight l) (hasSix l)
    ∀ z : ZMod 19, (lower s z → reachable (4*l.prod) z) ∧
      (reachable (4*l.prod) z → upper s z) := by
  induction l with
  | nil =>
    change ∀ z : ZMod 19, (lower 0 z → reachable 4 z) ∧ (reachable 4 z → upper 0 z)
    unfold reachable
    decide +kernel
  | cons q l ih =>
    obtain ⟨hq,hqn⟩ := hp q (by simp)
    have hpl := fun p h => hp p (List.mem_cons_of_mem _ h)
    specialize ih hpl
    let s := classify (offWeight l) (hasSix l)
    have hs : classify (offWeight (q::l)) (hasSix (q::l)) = step s (weight q) := by
      rw [classify_step]
      simp [offWeight,hasSix,Nat.add_comm]
    have hpos : 0 < l.prod := Nat.pos_of_ne_zero (List.prod_ne_zero (fun h => (hpl 0 h).1.ne_zero rfl))
    dsimp only
    intro z
    rw [hs, List.prod_cons, show 4*(q*l.prod)=(4*l.prod)*q by ring,
      reachable_prime (Nat.mul_pos (by decide) hpos) hq hqn]
    obtain ⟨hl,hu⟩ := transitions s q z hqn
    have hinv : (q:ZMod 19)^17 = (q:ZMod 19)⁻¹ := by
      apply mul_right_cancel₀ hqn
      rw [← pow_succ, inv_mul_cancel₀ hqn]
      exact ZMod.pow_card_sub_one_eq_one hqn
    simp only [extend,Bool.or_eq_true,hinv,← div_eq_mul_inv] at hl hu
    constructor
    · intro h
      rcases hl h with (h|h)|h
      · exact Or.inl ((ih _).1 h)
      · exact Or.inr (Or.inl ((ih _).1 h))
      · exact Or.inr (Or.inr ((ih _).1 h))
    · rintro (h|h|h)
      · exact hu (Or.inl (Or.inl ((ih _).2 h)))
      · exact hu (Or.inl (Or.inr ((ih _).2 h)))
      · exact hu (Or.inr ((ih _).2 h))

/-- Sum the absolute discrete logarithms with the given multiplicities. -/
def weightSum : List ℕ → ℕ
  | [] => 0
  | q::l => weight (q:ZMod 19) + weightSum l

/-- Some prime residue lies outside the subgroup {1,7,11} and the total
absolute discrete-logarithm weight is at least seven. -/
def passes (l : List ℕ) : Prop :=
  (∃ q ∈ l, weight (q:ZMod 19) ≠ 0 ∧ weight (q:ZMod 19) ≠ 6) ∧
  7 ≤ weightSum l

private lemma off_pos (l : List ℕ) :
    0 < offWeight l ↔ ∃ q ∈ l, weight (q:ZMod 19) ≠ 0 ∧ weight (q:ZMod 19) ≠ 6 := by
  induction l with
  | nil => simp [offWeight]
  | cons q l ih =>
    rw [show offWeight (q::l) = (if weight q=6 then 0 else weight q)+offWeight l by rfl]
    simp only [Nat.add_pos_iff_pos_or_pos, ih, List.mem_cons, exists_eq_or_imp]
    by_cases h : weight q=6 <;> simp [h,Nat.pos_iff_ne_zero]

private lemma total_weight (l : List ℕ) :
    let n := weightSum l
    offWeight l ≤ n ∧ (hasSix l = true → offWeight l + 6 ≤ n) ∧
      (hasSix l = false → n = offWeight l) := by
  induction l with
  | nil => simp [offWeight,hasSix,weightSum]
  | cons q l ih =>
    let w := weight (q:ZMod 19)
    let n := weightSum l
    let a := offWeight l
    change a ≤ n ∧ (hasSix l=true → a+6≤n) ∧ (hasSix l=false → n=a) at ih
    change (if w=6 then 0 else w)+a ≤ w+n ∧
      ((decide (w=6) || hasSix l)=true → (if w=6 then 0 else w)+a+6 ≤ w+n) ∧
      ((decide (w=6) || hasSix l)=false → w+n = (if w=6 then 0 else w)+a)
    by_cases hw : w=6 <;> cases hs : hasSix l <;>
      simp [hw,hs] at * <;> omega

private lemma classify_hit (l : List ℕ) : classify (offWeight l) (hasSix l) = 8 ↔ passes l := by
  unfold passes
  rw [← off_pos]
  obtain ⟨_,hs,hn⟩ := total_weight l
  cases h : hasSix l with
  | false =>
    rw [hn h]
    by_cases ht : offWeight l < 7 <;> simp [classify,ht,Fin.ext_iff] <;> omega
  | true =>
    have h6 := hs h
    by_cases hz : offWeight l=0
    · simp [classify,hz]
    · simp [classify,hz]; omega

private lemma binary_iff_reachable (N : ℕ) (hN : 0 < N) (hc : N.Coprime 19) :
    Egyptian 19 N 2 ↔ reachable N (-1) := by
  have hpair : Egyptian 19 N 2 ↔ Nonempty (BinaryCompletions 19 N) := by
    constructor
    · rintro ⟨ds,hlen,hpos,he⟩
      obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp hlen
      exact ⟨⟨(y,z),hpos _ (by simp),hpos _ (by simp),by simpa using he⟩⟩
    · rintro ⟨⟨⟨y,z⟩,hy,hz,he⟩⟩
      exact ⟨[y,z],rfl,by simpa using And.intro hy hz,by simpa using he⟩
  rw [hpair, (binaryCompletionEquiv (by decide : 0<19) hN hc).nonempty_congr,
    reachable_iff _ hN.ne']
  constructor
  · rintro ⟨⟨e,he⟩⟩
    obtain ⟨hD,hdiv⟩ := Finset.mem_filter.mp he
    have heq := (ZMod.natCast_eq_zero_iff (e+N) 19).mpr hdiv
    push_cast at heq
    exact ⟨e,Nat.dvd_of_mem_divisors hD,by simpa using eq_neg_of_add_eq_zero_left heq⟩
  · rintro ⟨D,hd,he⟩
    exact ⟨⟨D,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,pow_ne_zero _ hN.ne'⟩,
      (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [he]; ring)⟩⟩⟩

private theorem binary_list (l : List ℕ)
    (hp : ∀ q ∈ l, q.Prime ∧ (q:ZMod 19) ≠ 0) :
    Egyptian 19 (4*l.prod) 2 ↔ passes l := by
  have hpos : 0 < l.prod := Nat.pos_of_ne_zero (List.prod_ne_zero
    (fun h => (hp 0 h).1.ne_zero rfl))
  have hcop : (4*l.prod).Coprime 19 := by
    apply Nat.coprime_mul_iff_left.mpr
    refine ⟨by decide,?_⟩
    exact (Nat.coprime_list_prod_left_iff.mpr (fun q hq =>
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr
        (fun h => (hp q hq).2 ((ZMod.natCast_eq_zero_iff ..).mpr h)) |>.symm))
  rw [binary_iff_reachable _ (Nat.mul_pos (by decide) hpos) hcop,← classify_hit]
  let s := classify (offWeight l) (hasSix l)
  have ha := state_bounds l hp (-1)
  have hneg : ∀ i : Fin 9, (upper i (-1) → i=8) ∧ (i=8 → lower i (-1)) := by decide +kernel
  exact ⟨fun h => (hneg s).1 (ha.2 h),fun h => ha.1 ((hneg s).2 h)⟩

/-- Exact binary classification for nineteen over four times an arbitrary
positive integer coprime to nineteen. -/
theorem binary_four_iff {v : ℕ} (hv : 0 < v) (hc : v.Coprime 19) :
    Egyptian 19 (4*v) 2 ↔ passes v.primeFactorsList := by
  have h := binary_list v.primeFactorsList (fun q hq => ⟨Nat.prime_of_mem_primeFactorsList hq,
    fun hz => (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mp hc.symm
      (((ZMod.natCast_eq_zero_iff ..).mp hz).trans (Nat.dvd_of_mem_primeFactorsList hq))⟩)
  simpa [Nat.prod_primeFactorsList hv.ne'] using h

end Nineteen

/-- For every prime p equal to 1 modulo 380, the prime factors of
(p+19)/20 decide exactly whether fixing the first denominator to (p+19)/5
allows a three-term expansion. -/
theorem three_with_nineteen_shift_iff {p : ℕ} (hp : p.Prime) (hmod : p%380=1) :
    (∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧
      (5:ℚ)/p = unitSum (((p+19)/5)::ds)) ↔
      Nineteen.passes ((p+19)/20).primeFactorsList := by
  let v := (p+19)/20
  have hv : 0 < v := by dsimp [v]; omega
  have hv19 : v%19 = 1 := by dsimp [v]; omega
  have hp19 : (p:ZMod 19) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff p 1 19).mpr (by change p%19=1; omega)
  have hfactor : ∀ q ∈ p :: v.primeFactorsList, q.Prime ∧ (q:ZMod 19) ≠ 0 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hp,by rw [hp19]; decide⟩
    · refine ⟨Nat.prime_of_mem_primeFactorsList hq, fun h => ?_⟩
      have := ((ZMod.natCast_eq_zero_iff ..).mp h).trans (Nat.dvd_of_mem_primeFactorsList hq)
      omega
  have hbin := Nineteen.binary_list (p::v.primeFactorsList) hfactor
  have hpw : Nineteen.weight (p:ZMod 19)=0 := hp19 ▸ (by decide)
  have hb : Egyptian 19 (4*(p*v)) 2 ↔ Nineteen.passes v.primeFactorsList := by
    simpa [Nat.prod_primeFactorsList hv.ne',Nineteen.passes,Nineteen.weightSum,hpw] using hbin
  have hx : (p+19)/5 = 4*v := by dsimp [v]; omega
  have eqN : 20*v=p+19 := by dsimp [v]; omega
  have eqQ : 20*(v:ℚ)=p+19 := by exact_mod_cast eqN
  have hpp := hp.pos
  have split : (5:ℚ)/p = 1/((4*v:ℕ):ℚ) + 19/((4*(p*v):ℕ):ℚ) := by
    push_cast
    field_simp
    linarith only [eqQ]
  rw [← hb,hx]
  constructor
  · rintro ⟨ds,hl,hd,hs⟩
    rw [unitSum_cons,split,add_right_inj] at hs
    exact ⟨ds,hl,hd,hs⟩
  · rintro ⟨ds,hl,hd,hs⟩
    exact ⟨ds,hl,hd,split.trans (congrArg (1/((4*v:ℕ):ℚ)+·) hs)⟩

/-- The reflected first denominator n(19n+1)/5 works precisely when the
cofactor (19n+1)/20 passes the same weight test. Primality is unnecessary. -/
theorem three_with_reflected_nineteen_iff {n : ℕ} (hn : n%20=1) :
    (∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧
      (5:ℚ)/n = unitSum ((n*((19*n+1)/5))::ds)) ↔
      Nineteen.passes ((19*n+1)/20).primeFactorsList := by
  let w := (19*n+1)/20
  have hpos : 0 < n := by omega
  have hw : 0 < w := by dsimp [w]; omega
  have hx : (19*n+1)/5 = 4*w := by dsimp [w]; omega
  have he : 20*w = 19*n+1 := by dsimp [w]; omega
  have hc : w.Coprime 19 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr
    (by omega)).symm
  have he' : 20*(w:ℚ)=19*n+1 := by exact_mod_cast he
  have split : (5:ℚ)/n = 1/((n*(4*w):ℕ):ℚ) + 19/((4*w:ℕ):ℚ) := by
    push_cast; field_simp; linarith only [he']
  rw [← Nineteen.binary_four_iff hw hc,hx]
  constructor
  · rintro ⟨ds,hl,hd,hs⟩
    rw [unitSum_cons,split,add_right_inj] at hs
    exact ⟨ds,hl,hd,hs⟩
  · rintro ⟨ds,hl,hd,hs⟩
    exact ⟨ds,hl,hd,split.trans (congrArg (1/((n*(4*w):ℕ):ℚ)+·) hs)⟩

/-- The remaining prime implication after adding both reflected nineteen shifts. -/
theorem targets_iff_four_shift_primes : (FiveTarget ∧ SixTarget) ↔
    ∀ p : ℕ, p.Prime → B5 ∣ p-1 → BothShiftsAvoidThree p →
      (∀ q : ℕ, q.Prime → q ∣ (p+9)/10 → q%9=1) →
      ¬ Nineteen.passes ((p+19)/20).primeFactorsList →
      ¬ Nineteen.passes ((19*p+1)/20).primeFactorsList → Egyptian 5 p 4 := by
  constructor
  · intro h p hp _ _ _ _ _
    exact h.1 p hp.two_le
  · intro h
    apply targets_iff_three_shift_primes.mpr
    intro p hp hB htwo hnine
    by_cases hn : Nineteen.passes ((p+19)/20).primeFactorsList
    · have h380 : 380 ∣ B5 := by
        rw [B5_eq_primorial]
        change 20*19 ∣ 18918900 * _
        apply Nat.mul_dvd_mul (by decide : 20 ∣ 18918900)
        apply List.dvd_prod
        simp [show Nat.Prime 19 by decide]
      have hmod := h380.trans hB
      have hp' := hp.pos
      obtain ⟨ds,hl,hd,hs⟩ := (three_with_nineteen_shift_iff hp (by omega)).mpr hn
      apply egyptian_split (by decide : 0 < 3)
      refine ⟨(p+19)/5::ds,by simp [hl],?_,hs⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hd _ ha
    · by_cases hr : Nineteen.passes ((19*p+1)/20).primeFactorsList
      · have h20 : 20 ∣ B5 := by
          rw [B5_eq_primorial]
          exact dvd_mul_of_dvd_left (by decide : 20 ∣ 18918900) _
        have hmod := h20.trans hB
        have hp' := hp.pos
        obtain ⟨ds,hl,hd,hs⟩ := (three_with_reflected_nineteen_iff (by omega : p%20=1)).mpr hr
        apply egyptian_split (by decide : 0 < 3)
        refine ⟨_::ds,by simp [hl],?_,hs⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.mul_pos hp' (by omega)
        · exact hd _ ha
      · exact h p hp hB htwo hnine hn hr

/-- The earlier two cofactor tests and the nine shift all miss this prime.
The nineteen shift supplies a ternary representation with first denominator 4108. -/
theorem nineteen_separates_20521 :
    Nat.Prime 20521 ∧ BothShiftsAvoidThree 20521 ∧
    (∀ q : ℕ, q.Prime → q ∣ (20521+9)/10 → q%9=1) ∧
    (5:ℚ)/20521 = unitSum [4108,4801914,58361724] := by
  refine ⟨by norm_num,?_,?_,by norm_num⟩
  · rintro ⟨q,hq,h3,hd|hd⟩
    · change q ∣ 16417 at hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16417)).mp hd
      omega
    · change q ∣ 5*821 at hd
      rcases hq.dvd_mul.mp hd with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h
        omega
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 821)).mp h
        omega
  · intro q hq hd
    change q ∣ 2053 at hd
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2053)).mp hd
    decide

#print axioms Nineteen.binary_four_iff
#print axioms three_with_nineteen_shift_iff
#print axioms three_with_reflected_nineteen_iff
#print axioms targets_iff_four_shift_primes
#print axioms nineteen_separates_20521
end ErdosStraus
