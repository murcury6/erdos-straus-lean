import ErdosStraus.PrimeFrontierExtension

namespace ErdosStraus
namespace CompositeShift

/-- The cofactor of a fixed first term is tested via its positive binary completions. -/
def WithFirst (k n T : ℕ) : Prop :=
  ∃ ds : List ℕ, ds.length=2 ∧ (∀ d ∈ ds, 0<d) ∧ (k:ℚ)/n = unitSum (T::ds)

theorem withFirst_iff_binary {k n T c m : ℕ}
    (he : (k:ℚ)/n = 1/(T:ℚ)+(c:ℚ)/m) : WithFirst k n T ↔ Egyptian c m 2 := by
  unfold WithFirst Egyptian
  simp only [unitSum_cons, he, add_right_inj]

/-- The ordinary and reflected shifts give two exact binary tests for the same shift c. -/
theorem paired_first_terms {n s c u v : ℕ} (hn : 0<n) (hs : 0<s)
    (hu : (5*s)*u=n+c) (hv : (5*s)*v=c*n+1) :
    (WithFirst 5 n (s*u) ↔ Egyptian c (s*(n*u)) 2) ∧
    (WithFirst 5 n (n*(s*v)) ↔ Egyptian c (s*v) 2) := by
  have hu0 : u≠0 := by rintro rfl; simp at hu; omega
  have hv0 : v≠0 := by rintro rfl; simp at hv
  have h₁ : (5:ℚ)*(s:ℚ)*u=n+c := by exact_mod_cast hu
  have h₂ : (5:ℚ)*(s:ℚ)*v=c*n+1 := by exact_mod_cast hv
  constructor <;> apply withFirst_iff_binary <;> push_cast <;> field_simp <;> linarith

theorem binary_iff_divisor {c N : ℕ} (hc : 0<c) (hN : 0<N) (hcop : N.Coprime c) :
    Egyptian c N 2 ↔ ∃ e : ℕ, e ∣ N^2 ∧ (e:ZMod c) = -(N:ZMod c) := by
  have hpair : Egyptian c N 2 ↔ Nonempty (BinaryCompletions c N) := by
    constructor
    · rintro ⟨ds,hlen,hpos,he⟩
      obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp hlen
      exact ⟨⟨(y,z),hpos _ (by simp),hpos _ (by simp),by simpa using he⟩⟩
    · rintro ⟨⟨⟨y,z⟩,hy,hz,he⟩⟩
      exact ⟨[y,z],rfl,by simpa using And.intro hy hz,by simpa using he⟩
  rw [hpair,(binaryCompletionEquiv hc hN hcop).nonempty_congr]
  constructor
  · rintro ⟨⟨e,he⟩⟩
    obtain ⟨hd,hm⟩ := Finset.mem_filter.mp he
    exact ⟨e,Nat.dvd_of_mem_divisors hd,eq_neg_of_add_eq_zero_left
      (by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hm)⟩
  · rintro ⟨e,hd,hm⟩
    exact ⟨⟨e,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,pow_ne_zero _ hN.ne'⟩,
      (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [hm]; simp)⟩⟩⟩

private theorem closed_on_prime_support {c n : ℕ} {P : ZMod c → Prop}
    (h1 : P 1) (hm : ∀ x y, P x → P y → P (x*y)) (hn : 0<n)
    (hp : ∀ q : ℕ, q.Prime → q ∣ n → P q) : P n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simpa using h1
  | prime p h => exact hp p h dvd_rfl
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact hm _ _ (ha (Nat.pos_of_mul_pos_right hn) (fun q hq hd =>
      hp q hq (dvd_mul_of_dvd_left hd b))) (hb (Nat.pos_of_mul_pos_left hn)
        (fun q hq hd => hp q hq (dvd_mul_of_dvd_right hd a)))

def FactorIn {m : ℕ} (P : ZMod m → Prop) (v : ℕ) : Prop := ∃ q : ℕ, q.Prime ∧ q ∣ v ∧ P q

private theorem factorIn_prime_mul {m p v : ℕ} {P : ZMod m → Prop} (hp : p.Prime)
    (hn : ¬ P (p:ZMod m)) : FactorIn P (p*v) ↔ FactorIn P v := by
  constructor
  · rintro ⟨q,hq,hd,hr⟩
    rcases hq.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      exact (hn hr).elim
    · exact ⟨q,hq,h,hr⟩
  · rintro ⟨q,hq,hd,hr⟩
    exact ⟨q,hq,dvd_mul_of_dvd_right hd p,hr⟩

def Fourteen (v : ℕ) := FactorIn (fun a : ZMod 14 => a≠1) v

private theorem coprime_of_mod_one {n m : ℕ} (h : n%m=1) : n.Coprime m := by
  rw [Nat.Coprime,Nat.gcd_comm n m,Nat.gcd_rec m n,h,Nat.gcd_one_left]

/-- In the cofactor class 1 modulo 14 a single nonidentity prime residue decides existence. -/
theorem fourteen_binary_iff {v : ℕ} (hv : v%14=1) : Egyptian 14 (3*v) 2 ↔ Fourteen v := by
  have hp : 0<v := by omega
  have hvc : v.Coprime 14 := coprime_of_mod_one hv
  have hz : (v:ZMod 14)=1 := (ZMod.natCast_eq_natCast_iff v 1 14).mpr hv
  rw [binary_iff_divisor (by decide) (by positivity)
    (Nat.coprime_mul_iff_left.mpr ⟨by decide,hvc⟩)]
  constructor
  · rintro ⟨e,hd,he⟩
    by_contra h
    have hall (q : ℕ) (hq : q.Prime) (hdq : q∣v) : q%14=1 := by
      have z : (q:ZMod 14)=1 := by by_contra hh; exact h ⟨q,hq,hdq,hh⟩
      exact (ZMod.natCast_eq_natCast_iff q 1 14).mp z
    rw [show (3*v)^2=9*v^2 by ring] at hd
    obtain ⟨u,t,hu,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ht1 := Geometric.divisor_residue (by decide : 1<14) (pow_pos hp 2)
      (fun q hq hqv => hall q hq (hq.dvd_of_dvd_pow hqv)) ht
    have zt : (t:ZMod 14)=1 := (ZMod.natCast_eq_natCast_iff t 1 14).mpr ht1
    push_cast at he
    rw [zt,hz,mul_one,mul_one] at he
    have he' : u%14=11 := (ZMod.natCast_eq_natCast_iff u 11 14).mp he
    have hle := Nat.le_of_dvd (by decide : 0<9) hu
    omega
  · rintro ⟨q,hq,⟨t,rfl⟩,hneq⟩
    have hq14 : q.Coprime 14 := hvc.coprime_dvd_left (dvd_mul_right q t)
    have hq1 : q%14≠1 := fun h => hneq ((ZMod.natCast_eq_natCast_iff q 1 14).mpr h)
    have h2 : ¬2∣q := fun h => (by have := Nat.dvd_gcd h (by decide : 2∣14); rw [hq14] at this; omega)
    have h7 : ¬7∣q := fun h => (by have := Nat.dvd_gcd h (by decide : 7∣14); rw [hq14] at this; omega)
    have cases : q%14=3 ∨ q%14=5 ∨ q%14=9 ∨ q%14=11 ∨ q%14=13 := by omega
    have htgt : -((3*(q*t):ℕ):ZMod 14)=11 := by rw [Nat.cast_mul,hz]; decide
    rw [htgt]
    rcases cases with h|h|h|h|h
    · exact ⟨9*q^2,⟨t^2,by ring⟩,(ZMod.natCast_eq_natCast_iff _ 11 14).mpr
        (by change (9*q^2)%14=11; rw [Nat.mul_mod,Nat.pow_mod q,h])⟩
    · exact ⟨q^2,⟨9*t^2,by ring⟩,(ZMod.natCast_eq_natCast_iff _ 11 14).mpr
        (by change (q^2)%14=11; rw [Nat.pow_mod q,h])⟩
    · exact ⟨9*q,⟨q*t^2,by ring⟩,(ZMod.natCast_eq_natCast_iff _ 11 14).mpr
        (by change (9*q)%14=11; rw [Nat.mul_mod,h])⟩
    · exact ⟨q,⟨9*q*t^2,by ring⟩,(ZMod.natCast_eq_natCast_iff _ 11 14).mpr h⟩
    · exact ⟨3*q,⟨3*q*t^2,by ring⟩,(ZMod.natCast_eq_natCast_iff _ 11 14).mpr
        (by change (3*q)%14=11; rw [Nat.mul_mod,h])⟩

private def slice (k : Fin 4) (z : ZMod 24) : Prop :=
  match k.val with
  | 0 => z=1 ∨ z=5
  | 1 => z=7 ∨ z=11
  | 2 => z=13 ∨ z=17
  | _ => z=19 ∨ z=23

private instance (k : Fin 4) (z : ZMod 24) : Decidable (slice k z) := by unfold slice; split <;> infer_instance

/-- The three nonidentity classes of the unit group modulo the subgroup {1,5}. -/
def TwentyFour (v : ℕ) : Prop :=
  FactorIn (fun z : ZMod 24 => z=19 ∨ z=23) v ∨
    (FactorIn (fun z : ZMod 24 => z=7 ∨ z=11) v ∧
     FactorIn (fun z : ZMod 24 => z=13 ∨ z=17) v)

private def allowed (i : Bool) (z : ZMod 24) : Prop :=
  slice 0 z ∨ (if i then slice 1 z else slice 2 z)

private instance (i : Bool) (z : ZMod 24) : Decidable (allowed i z) := by
  unfold allowed; cases i <;> infer_instance

private theorem closed24 : ∀ (i : Bool) (a b : ZMod 24),
    allowed i a → allowed i b → allowed i (a*b) := by decide +kernel
private theorem minus24 : ∀ (i : Bool) (a : ZMod 24), allowed i a → ¬allowed i (-a) := by decide +kernel

/-- For every v coprime to 24 the multiplicity of its prime factors is immaterial.
The quotient group of the eight units by {1,5} is a Klein four group. -/
theorem twentyFour_binary_iff {v : ℕ} (hv : 0<v) (hc : v.Coprime 24) :
    Egyptian 24 (5*v) 2 ↔ TwentyFour v := by
  change _ ↔ FactorIn (slice 3) v ∨ FactorIn (slice 1) v ∧ FactorIn (slice 2) v
  rw [binary_iff_divisor (by decide) (by positivity)
    (Nat.coprime_mul_iff_left.mpr ⟨by decide,hc⟩)]
  constructor
  · rintro ⟨e,he,hz⟩
    by_contra h
    have h3 : ¬ FactorIn (slice 3) v := fun hh => h (Or.inl hh)
    have block (i : Bool) (hh : ¬FactorIn (slice (if i then 2 else 1)) v) : False := by
      have hunit : ∀ z : ZMod 24, IsUnit z →
          ¬slice 3 z → ¬slice (if i then 2 else 1) z → allowed i z := by
        cases i <;> decide +kernel
      have hf (q : ℕ) (hq : q.Prime) (hd : q ∣ 5*v) : allowed i q := by
        rcases hq.dvd_mul.mp hd with hd | hd
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp hd
          cases i <;> decide
        exact hunit q ((ZMod.isUnit_iff_coprime ..).mpr (hc.coprime_dvd_left hd))
          (fun hz => h3 ⟨q,hq,hd,hz⟩) (fun hz => hh ⟨q,hq,hd,hz⟩)
      have h1 : allowed i 1 := by cases i <;> decide
      have hN := closed_on_prime_support h1 (closed24 i) (show 0<5*v by positivity) hf
      have he' := closed_on_prime_support h1 (closed24 i)
        (Nat.pos_of_dvd_of_pos he (by positivity)) (fun q hq hd => hf q hq (hq.dvd_of_dvd_pow (hd.trans he)))
      rw [hz] at he'
      exact minus24 i _ hN he'
    by_cases h1 : FactorIn (slice 1) v
    · exact block true (fun h2 => h (Or.inr ⟨h1,h2⟩))
    · exact block false h1
  · have witness (d : ℕ) (hd : d ∣ v) (h : slice 3 (d:ZMod 24)) :
        ∃ e : ℕ, e ∣ (5*v)^2 ∧ (e:ZMod 24) = -((5*v:ℕ):ZMod 24) := by
      have use (D : ℕ) (hD : D ∣ 5*v) (hneg : (D:ZMod 24) = -1) :
          ∃ e : ℕ, e ∣ (5*v)^2 ∧ (e:ZMod 24) = -((5*v:ℕ):ZMod 24) := by
        refine ⟨(5*v)*D,by rw [pow_two]; exact Nat.mul_dvd_mul_left _ hD,?_⟩
        rw [Nat.cast_mul,hneg]; ring
      rcases (show (d:ZMod 24)=19 ∨ (d:ZMod 24)=23 from h) with hd19 | hd23
      · exact use (5*d) (Nat.mul_dvd_mul_left _ hd) (by rw [Nat.cast_mul,hd19]; decide)
      · exact use d (dvd_mul_of_dvd_right hd 5) hd23
    rintro (⟨q,_,hd,hr⟩ | ⟨⟨q,hq,hd,hr⟩,⟨p,hp,he,ht⟩⟩)
    · exact witness q hd hr
    · have hcross : ∀ x y : ZMod 24, slice 1 x → slice 2 y → x≠y ∧ slice 3 (x*y) := by decide +kernel
      have hh := hcross _ _ hr ht
      exact witness (q*p) (((Nat.coprime_primes hq hp).mpr (fun heq => hh.1 (heq ▸ rfl))).mul_dvd_of_dvd_of_dvd hd he)
        (by simpa using hh.2)

private theorem twentyFour_prime_mul {p v : ℕ} (hp : p.Prime) (h : (p:ZMod 24)=1) :
    TwentyFour (p*v) ↔ TwentyFour v := by
  unfold TwentyFour
  rw [factorIn_prime_mul hp (by rw [h]; decide : ¬((p:ZMod 24)=19 ∨ (p:ZMod 24)=23)),
    factorIn_prime_mul hp (by rw [h]; decide : ¬((p:ZMod 24)=7 ∨ (p:ZMod 24)=11)),
    factorIn_prime_mul hp (by rw [h]; decide : ¬((p:ZMod 24)=13 ∨ (p:ZMod 24)=17))]

/-- The ordinary and reflected fourteen shifts have identical nonidentity factor tests. -/
theorem fourteen_pair {p : ℕ} (hp : p.Prime) (hmod : p%210=1) :
    (WithFirst 5 p ((p+14)/5) ↔ Fourteen ((p+14)/15)) ∧
    (WithFirst 5 p (p*((14*p+1)/5)) ↔ Fourteen ((14*p+1)/15)) := by
  let u := (p+14)/15
  let v := (14*p+1)/15
  have hu : 15*u=p+14 := by dsimp [u]; omega
  have hv : 15*v=14*p+1 := by dsimp [v]; omega
  have H := paired_first_terms (n:=p) (s:=3) (c:=14) hp.pos (by decide) hu hv
  have hu14 : u%14=1 := by dsimp [u]; omega
  have hp14 : p%14=1 := by omega
  have hpu : (p*u)%14=1 := by rw [Nat.mul_mod,hp14,hu14]
  have hz : (p:ZMod 14)=1 := (ZMod.natCast_eq_natCast_iff p 1 14).mpr hp14
  have hf : Fourteen (p*u) ↔ Fourteen u := factorIn_prime_mul hp (not_not.mpr hz)
  rw [show (p+14)/5=3*u by omega,show (14*p+1)/5=3*v by omega]
  exact ⟨H.1.trans ((fourteen_binary_iff hpu).trans hf),
    H.2.trans (fourteen_binary_iff (v:=v) (by dsimp [v]; omega))⟩

/-- The ordinary and reflected twenty-four shifts test the cofactor's support
in two independent quadratic characters. -/
theorem twentyFour_pair {p : ℕ} (hp : p.Prime) (hmod : p%600=1) :
    (WithFirst 5 p ((p+24)/5) ↔ TwentyFour ((p+24)/25)) ∧
    (WithFirst 5 p (p*((24*p+1)/5)) ↔ TwentyFour ((24*p+1)/25)) := by
  let u := (p+24)/25
  let v := (24*p+1)/25
  have hu : 25*u=p+24 := by dsimp [u]; omega
  have hv : 25*v=24*p+1 := by dsimp [v]; omega
  have H := paired_first_terms (n:=p) (s:=5) (c:=24) hp.pos (by decide) hu hv
  have hu24 : u%24=1 := by dsimp [u]; omega
  have hp24 : p%24=1 := by omega
  have hv24 : v%24=1 := by dsimp [v]; omega
  have hpu : (p*u)%24=1 := by rw [Nat.mul_mod,hp24,hu24]
  have hz : (p:ZMod 24)=1 := (ZMod.natCast_eq_natCast_iff p 1 24).mpr hp24
  rw [show (p+24)/5=5*u by omega,show (24*p+1)/5=5*v by omega]
  exact ⟨H.1.trans ((twentyFour_binary_iff (by omega : 0<p*u) (coprime_of_mod_one hpu)).trans
    (twentyFour_prime_mul hp hz)),H.2.trans (twentyFour_binary_iff (by omega) (coprime_of_mod_one hv24))⟩

/-- The reflected nine shift only requires n=1 modulo ten. -/
theorem reflected_nine_iff {n : ℕ} (hn : n%10=1) :
    WithFirst 5 n (n*((9*n+1)/5)) ↔ ∃ q : ℕ, q.Prime ∧ q ∣ (9*n+1)/10 ∧ q%9≠1 := by
  let v := (9*n+1)/10
  have hv : 10*v=9*n+1 := by dsimp [v]; omega
  have H := paired_first_terms (n:=n) (s:=2) (c:=9) (u:=(n+9)/10) (by omega)
    (by decide) (by change 10*((n+9)/10)=n+9; omega) hv
  rw [show (9*n+1)/5=2*v by omega]
  exact H.2.trans (nine_binary_iff_factor (v:=v) (by dsimp [v]; omega))

/-- Five more opportunities to produce a ternary expansion at a prime in
the residual progression. -/
def additionalTest (p : ℕ) : Prop :=
  (∃ q : ℕ, q.Prime ∧ q ∣ (9*p+1)/10 ∧ q%9≠1) ∨
    Fourteen ((p+14)/15) ∨ Fourteen ((14*p+1)/15) ∨
    TwentyFour ((p+24)/25) ∨ TwentyFour ((24*p+1)/25)

private theorem four_of_first {n T : ℕ} (hT : 0<T) (h : WithFirst 5 n T) : Egyptian 5 n 4 := by
  obtain ⟨ds,hlen,hd,he⟩ := h
  apply egyptian_split (by decide : 0<3)
  exact ⟨T::ds,by simp [hlen],fun a hm => (List.mem_cons.mp hm).elim (fun ha => ha ▸ hT) (hd a),he⟩

theorem targets_of_additionalTest {p : ℕ} (hp : p.Prime) (hB : B5 ∣ p-1)
    (h : additionalTest p) : Egyptian 5 p 4 := by
  have h210 : 210 ∣ B5 := by rw [B5_eq_primorial]; exact dvd_mul_of_dvd_left (by decide : 210∣18918900) _
  have h600 : 600 ∣ B5 := by
    rw [B5_eq_primorial]
    change 300*2 ∣ 18918900 * _
    apply Nat.mul_dvd_mul (by decide : 300∣18918900)
    apply List.dvd_prod
    simp [Nat.prime_two]
  have hm := h210.trans hB
  have hn := h600.trans hB
  have hp' := hp.pos
  have H := fourteen_pair hp (by omega)
  have K := twentyFour_pair hp (by omega)
  rcases h with h|h|h|h|h
  · exact four_of_first (Nat.mul_pos hp' (by omega)) ((reflected_nine_iff (by omega)).mpr h)
  · exact four_of_first (by omega) (H.1.mpr h)
  · exact four_of_first (Nat.mul_pos hp' (by omega)) (H.2.mpr h)
  · exact four_of_first (by omega) (K.1.mpr h)
  · exact four_of_first (Nat.mul_pos hp' (by omega)) (K.2.mpr h)

end CompositeShift

/-- The universal remaining obligation after all ten ordinary/reflected tests. -/
theorem targets_iff_composite_shift_primes : (FiveTarget ∧ SixTarget) ↔
    ∀ p : ℕ, p.Prime → B5 ∣ p-1 → BothShiftsAvoidThree p →
      (∀ q : ℕ, q.Prime → q ∣ (p+9)/10 → q%9=1) →
      ¬ Nineteen.passes ((p+19)/20).primeFactorsList →
      ¬ Nineteen.passes ((19*p+1)/20).primeFactorsList →
      ¬ CompositeShift.additionalTest p → Egyptian 5 p 4 := by
  constructor
  · intro h p hp _ _ _ _ _ _; exact h.1 p hp.two_le
  · intro H
    apply targets_iff_four_shift_primes.mpr
    intro p hp hB h4 h9 h19 hr
    by_cases he : CompositeShift.additionalTest p
    · exact CompositeShift.targets_of_additionalTest hp hB he
    · exact H p hp hB h4 h9 h19 hr he

#print axioms CompositeShift.fourteen_pair
#print axioms CompositeShift.twentyFour_pair
#print axioms CompositeShift.twentyFour_binary_iff
#print axioms targets_iff_composite_shift_primes

end ErdosStraus
