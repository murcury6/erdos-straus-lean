import ErdosStraus.GeometricShape
import ErdosStraus.Normalization

namespace ErdosStraus.Geometric

/-- If the two extreme integral values x and y belong to the same rational
    progression with span e, their scale after homogenizing is an integer.
    Every intermediate value then has the displayed primitive monomial. -/
theorem rational_progression_scale {a b e x y : ℕ} (ha : 0 < a)
    (hcop : a.Coprime b) (hxy : x*b^e = y*a^e) :
    ∃ G, x = G*a^e ∧ y = G*b^e ∧ ∀ j ≤ e, ∀ d : ℕ, d*a^j = x*b^j →
      d = G*a^(e-j)*b^j := by
  have hdiv : a^e ∣ x := ((hcop.pow_left e).pow_right e).dvd_of_dvd_mul_right
    ⟨y, by simpa [mul_comm] using hxy⟩
  obtain ⟨G,hG⟩ := hdiv
  have hx : x = G*a^e := by rw [hG, mul_comm]
  refine ⟨G,hx,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (pow_pos ha e)
    rw [← hxy,hx]; ring
  · intro j hj d hd
    apply Nat.eq_of_mul_eq_mul_right (pow_pos ha j)
    rw [hd,hx,show a^e = a^(e-j)*a^j from (by rw [← pow_add,Nat.sub_add_cancel hj])]
    ring

def blockDenominators (p d : ℕ) (u : Block) : List ℕ :=
  List.replicate u.free d ++ List.replicate u.marked (p*d)

/-- List of original denominators in increasing exponent order. At exponent
    j the stripped size is G*a^(e-j)*b^j. A marked copy acquires one p. -/
def denominators (p a b G : ℕ) (u : Block) : Steps → List ℕ
  | [] => blockDenominators p G u
  | (g,v)::s => blockDenominators p (G*a^(g+span s)) u ++
      denominators p a b (G*b^g) v s

private theorem replicate_unitSum (n d : ℕ) :
    unitSum (List.replicate n d) = n/(d:ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, add_div, add_comm]

private theorem block_sum {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (u : Block) :
    unitSum (blockDenominators p d u) = (u.weight p : ℚ)/(p*d:ℕ) := by
  simp only [blockDenominators, unitSum_append, replicate_unitSum, Block.weight,
    Nat.cast_add, Nat.cast_mul]
  field_simp

theorem denominators_sum {p a b G : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hG : 0 < G) (u : Block) (s : Steps) :
    unitSum (denominators p a b G u s) =
      (polynomial p a b (u.weight p) s : ℚ) / (p*G*(a*b)^(span s):ℕ) := by
  induction s generalizing G u with
  | nil => simp [denominators,span,polynomial,block_sum hp hG]
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    rw [denominators,unitSum_append,block_sum hp (by positivity),ih (by positivity)]
    simp only [polynomial, span, pow_add, mul_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    field_simp

theorem denominators_length (p a b G : ℕ) (u : Block) (s : Steps) :
    (denominators p a b G u s).length = u.size + count s := by
  induction s generalizing G u with
  | nil => simp [denominators,blockDenominators,count,Block.size]
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    simp [denominators,blockDenominators,Block.size,count,ih,Nat.add_assoc]

private theorem block_positive {p d : ℕ} (hp : 0<p) (hd : 0<d) (u : Block) :
    ∀ x ∈ blockDenominators p d u, 0 < x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have := List.eq_of_mem_replicate hx; omega
  · have := List.eq_of_mem_replicate hx; have := Nat.mul_pos hp hd; omega

theorem denominators_positive {p a b G : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hG : 0 < G) (u : Block) (s : Steps) : ∀ x ∈ denominators p a b G u s, 0 < x := by
  induction s generalizing G u with
  | nil => exact block_positive hp hG u
  | cons x s ih =>
    rcases x with ⟨g,v⟩
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact block_positive hp (by positivity) u d h
    · exact ih (by positivity) v d h

/-- A four- or five-term problem with the extra restriction that the stripped
    sizes are on a single rational geometric progression (gaps and repeated
    exponents allowed). This algebraic superset allows a factor p in an
    unmarked denominator. See RankOne for canonical stripping. -/
def Expansion (k p t : ℕ) : Prop :=
  ∃ a b G : ℕ, ∃ u : Block, ∃ s : Steps,
    0 < b ∧ b < a ∧ a.Coprime b ∧ 0 < G ∧ 0 < u.size ∧ valid s ∧
    (denominators p a b G u s).length = t ∧
    (k:ℚ)/p = unitSum (denominators p a b G u s)

private theorem polynomial_pos {p a b c : ℕ} (hb : 0 < b) (hc : 0 < c) (s : Steps) :
    0 < polynomial p a b c s := by
  cases s with
  | nil => exact hc
  | cons x s => rcases x with ⟨g,v⟩; simp only [polynomial]; positivity

theorem shape_iff_expansion {k p t : ℕ} (hp : 0 < p) : Shape k p t ↔ Expansion k p t := by
  constructor
  · rintro ⟨a,b,u,s,hb,hba,hcop,hu,hs,hl,G,hG⟩
    have ha : 0 < a := by omega
    have hw : 0 < u.weight p := by
      unfold Block.weight; unfold Block.size at hu
      by_cases h : u.free = 0
      · simp_all
      · have := Nat.mul_pos hp (by omega : 0 < u.free); omega
    have hgp := polynomial_pos (p:=p) (a:=a) hb hw s
    have hgg : 0 < G := by by_contra! hz; rw [show G=0 by omega,mul_zero] at hG; omega
    refine ⟨a,b,G,u,s,hb,hba,hcop,hgg,hu,hs,(denominators_length ..).trans hl,?_⟩
    rw [denominators_sum hp ha hb hgg, hG]
    push_cast
    field_simp
  · rintro ⟨a,b,G,u,s,hb,hba,hcop,hgg,hu,hs,hl,he⟩
    have ha : 0 < a := by omega
    rw [denominators_sum hp ha hb hgg] at he
    refine ⟨a,b,u,s,hb,hba,hcop,hu,hs, (denominators_length ..).symm.trans hl, G, ?_⟩
    have heq := (div_eq_div_iff (by positivity : (p:ℚ)≠0) (by positivity)).mp he
    have hn : k*(p*G*(a*b)^(span s)) = polynomial p a b (u.weight p) s * p := by exact_mod_cast heq
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← hn]; ring

theorem Expansion.egyptian {k p t : ℕ} (hp : 0 < p) (h : Expansion k p t) : Egyptian k p t := by
  obtain ⟨a,b,G,u,s,hb,hba,_,hG,_,_,hlen,heq⟩ := h
  exact ⟨_,hlen,denominators_positive hp (by omega) hb hG u s,heq⟩

/-- Actual denominator lists with a rank-one ratio restriction. Group
    identical stripped sizes and order the groups by exponent. In each
    block p-free and p-multiple terms may be interleaved in the input.
    Setting the target factor to 1 gives the underlying stripped list. -/
def RankOne (p : ℕ) (ds : List ℕ) : Prop :=
  ∃ a b G : ℕ, ∃ u : Block, ∃ s : Steps,
    0 < b ∧ b < a ∧ a.Coprime b ∧ 0 < G ∧ 0 < u.size ∧ valid s ∧
    ds.Perm (denominators p a b G u s) ∧
    (denominators p a b G u s).map (strip p) = denominators 1 a b G u s

theorem unitSum_perm {xs ys : List ℕ} (h : xs.Perm ys) : unitSum xs = unitSum ys := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp [ih]
  | swap => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem expansion_of_rankOne {p k : ℕ} {ds : List ℕ} (h : RankOne p ds)
    (he : (k:ℚ)/p = unitSum ds) : Expansion k p ds.length := by
  obtain ⟨a,b,G,u,s,hb,hba,hc,hG,hu,hs,hperm,_⟩ := h
  refine ⟨a,b,G,u,s,hb,hba,hc,hG,hu,hs,hperm.length_eq.symm,he.trans ?_⟩
  exact unitSum_perm hperm

end ErdosStraus.Geometric



