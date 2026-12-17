import ErdosStraus.PrimeMultiplierComplete
import ErdosStraus.Mordell
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStraus.PrimeMultiplierResidual

open PrimeMultiplierFrontier

/-- The primes still requiring a witness after a variable multiplier cutoff. -/
def Residual (B : ℕ → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ p % 840 ∈ [1,121,169,289,361,529] ∧
    ∀ j : ℕ, 0 < j → j ≤ B p → ¬AtMultiplier 4 p j

theorem residual_of_one {B : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hc : p % 840 = 1)
    (miss : ∀ j : ℕ, 0 < j → j ≤ B p → ¬AtMultiplier 4 p j) : Residual B p :=
  ⟨hp, by simp [hc], miss⟩

private theorem mod_four {p : ℕ} (hc : p % 840 ∈ [1,121,169,289,361,529]) :
    p % 4 = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  omega

private theorem exists_multiplier {p : ℕ} (hp : p.Prime) (hc : p % 4 = 1)
    (sol : Egyptian 4 p 3) : ∃ j : ℕ, 0 < j ∧ AtMultiplier 4 p j := by
  have big := hp.two_le
  have red : ¬p ∣ 4 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
  obtain ⟨j,hj,h⟩ := (PrimeMultiplierComplete.egyptian_iff_divisor (by decide) hp red).mp sol
  refine ⟨j,hj,?_⟩
  by_cases div : p ∣ 4*j-1
  · apply (divisible_gap_iff (by decide) hp hj div).mpr
    simpa only [if_pos div] using h
  · apply (coprime_gap_iff (by decide) hp hj (hp.coprime_iff_not_dvd.mpr div)).mpr
    simpa only [if_neg div] using h

/-- The universal three-term assertion is exactly the remaining problem
above any search cutoff, even one that depends on the prime. -/
theorem universal_iff (B : ℕ → ℕ) :
    (∀ n : ℕ, 2 ≤ n → Egyptian 4 n 3) ↔
      ∀ p : ℕ, Residual B p → ∃ j : ℕ, B p < j ∧ AtMultiplier 4 p j := by
  constructor
  · rintro all p ⟨hp,hc,miss⟩
    obtain ⟨j,hj,hit⟩ := exists_multiplier hp (mod_four hc) (all p hp.two_le)
    exact ⟨j, Nat.lt_of_not_ge (fun h => miss j hj h hit), hit⟩
  · intro tail n hn
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    apply egyptian_of_dvd (by omega) (Nat.minFac_dvd n)
    by_contra bad
    obtain ⟨j,hj,hit⟩ := tail _ ⟨hp, mordell_classes hp.pos bad,
      fun _ hi _ h => bad (atMultiplier_egyptian hp.pos hi h)⟩
    exact bad (atMultiplier_egyptian hp.pos (by omega) hit)

private theorem two_multiples {p j i x : ℕ} (hp : 0 < p) (hj : 0 < j)
    (hi : 0 < i) (hx : 0 < x) (ji : j ≤ i)
    (eq : (4:ℚ)/p = 1/(p*j:ℕ) + 1/(p*i:ℕ) + 1/x) :
    4*x*(i*j) = x*(i+j) + p*(i*j) ∧ p < 4*x ∧ 4*j*x ≤ p*j + 2*x := by
  have cross : 4*x*(i*j) = x*(i+j) + p*(i*j) := by
    push_cast at eq
    field_simp at eq
    exact_mod_cast (show (4:ℚ)*x*(i*j) = x*(i+j) + p*(i*j) by linarith only [eq])
  refine ⟨cross,?_,?_⟩
  · by_contra! h
    have hle := Nat.mul_le_mul_right (i*j) h
    have hpos : 0 < x*(i+j) := by positivity
    omega
  · apply Nat.le_of_mul_le_mul_left _ hi
    nlinarith only [cross, Nat.mul_le_mul_left x (show i+j ≤ 2*i by omega)]

private theorem second_multiple {p j : ℕ} (hp : p.Prime) (hj : 0 < j)
    (cop : ¬p ∣ 4*j-1) (hit : AtMultiplier 4 p j)
    (least : ∀ i : ℕ, 0 < i → AtMultiplier 4 p i → j ≤ i) :
    ∃ i x : ℕ, j ≤ i ∧ 4*x*(i*j) = x*(i+j) + p*(i*j) ∧
      p < 4*x ∧ 4*j*x ≤ p*j + 2*x := by
  have hpos := hp.pos
  have take {i x : ℕ} (hi : 0 < p*i) (hx : 0 < x)
      (e : (4:ℚ)/p = 1/(p*j:ℕ) + 1/(p*i:ℕ) + 1/x) :
      ∃ i x : ℕ, j ≤ i ∧ 4*x*(i*j) = x*(i+j) + p*(i*j) ∧
        p < 4*x ∧ 4*j*x ≤ p*j + 2*x := by
    have hip : 0 < i := Nat.pos_of_mul_pos_left hi
    have ji := least i hip ⟨p*j,x,by positivity,hx,by rwa [add_comm (1/(p*i:ℕ) : ℚ)]⟩
    exact ⟨i,x,ji,two_multiples hpos hj hip hx ji e⟩
  obtain ⟨y,z,hy,hz,eq⟩ := hit
  have cross : (4*j-1)*(y*z) = p*j*(y+z) := by
    rw [Nat.sub_mul,one_mul, Nat.sub_eq_iff_eq_add (by
      simpa using Nat.mul_le_mul_right (y*z) (show 1 ≤ 4*j by omega))]
    push_cast at eq
    field_simp at eq
    exact_mod_cast (show (4:ℚ)*j*(y*z) = p*j*(y+z) + y*z by linarith only [eq])
  have div : p ∣ (4*j-1)*(y*z) := cross.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right p j) (y+z)
  rcases hp.dvd_mul.mp ((hp.dvd_mul.mp div).resolve_left cop) with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact take hy hz eq
  · exact take hz hy (by rwa [add_assoc, add_comm (1/(p*i:ℕ) : ℚ), ← add_assoc])

/-- A least multiplier lies in one of two disjoint ranges. In the upper
range the prime divides the gap, so the reduced divisor test is required. -/
theorem least_gap {p j : ℕ} (hp : p.Prime) (hc : p % 4 = 1)
    (hj : 0 < j) (hit : AtMultiplier 4 p j)
    (least : ∀ i : ℕ, 0 < i → AtMultiplier 4 p i → j ≤ i) :
    (6*j ≤ p+3 ∧ ¬p ∣ 4*j-1) ∨ (3*p+1 ≤ 4*j ∧ p ∣ 4*j-1) := by
  by_cases h : p ∣ 4*j-1
  · refine Or.inr ⟨?_,h⟩
    obtain ⟨a,ha⟩ := h
    have hm := congrArg (· % 4) ha
    dsimp only at hm
    rw [Nat.mul_mod p a, hc, one_mul, Nat.mod_mod] at hm
    have hle := Nat.mul_le_mul_left p (by omega : 3 ≤ a)
    omega
  · obtain ⟨i,x,_,_,low,high⟩ := second_multiple hp hj h hit least
    refine Or.inl ⟨?_,h⟩
    have hlow : p+3 ≤ 4*x := by omega
    nlinarith only [hlow,high,hj]

/-- For a first success we need only test the original divisibility
branches in the ranges where each can contribute. -/
def Certificate (p j : ℕ) : Prop :=
  (6*j ≤ p+3 ∧ ∃ d : ℕ, d ∣ j^2 ∧ 4*j-1 ∣ p*j+d) ∨
  (3*p+1 ≤ 4*j ∧ p ∣ 4*j-1 ∧ ∃ d : ℕ, d ∣ j^2 ∧ (4*j-1)/p ∣ j+d)

theorem certificate_hit {p j : ℕ} (hp : p.Prime) (hc : p % 4 = 1)
    (hj : 0 < j) (h : Certificate p j) : AtMultiplier 4 p j := by
  have := hp.two_le
  rcases h with ⟨bound, h⟩ | ⟨_,div,h⟩
  · exact (atMultiplier_iff (by decide) hp hj (by omega)).mpr h
  · exact (divisible_gap_iff (by decide) hp hj div).mpr h

theorem least_certificate {p j : ℕ} (hp : p.Prime) (hc : p % 4 = 1)
    (hj : 0 < j) (hit : AtMultiplier 4 p j)
    (least : ∀ i : ℕ, 0 < i → AtMultiplier 4 p i → j ≤ i) :
    Certificate p j := by
  rcases least_gap hp hc hj hit least with ⟨h,nd⟩ | ⟨h,div⟩
  · exact Or.inl ⟨h, (coprime_gap_iff (by decide) hp hj
      (hp.coprime_iff_not_dvd.mpr nd)).mp hit⟩
  · exact Or.inr ⟨h,div,(divisible_gap_iff (by decide) hp hj div).mp hit⟩

theorem exists_certificate {p : ℕ} (hp : p.Prime) (hc : p % 4 = 1)
    (sol : Egyptian 4 p 3) : ∃ j : ℕ, 0 < j ∧ Certificate p j := by
  classical
  have h := exists_multiplier hp hc sol
  have spec := Nat.find_spec h
  exact ⟨Nat.find h,spec.1,least_certificate hp hc spec.1 spec.2
    (fun _ hi hit => Nat.find_min' h ⟨hi,hit⟩)⟩

/-- The residual statement in divisor arithmetic only. -/
theorem universal_iff_divisor (B : ℕ → ℕ) :
    (∀ n : ℕ, 2 ≤ n → Egyptian 4 n 3) ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ [1,121,169,289,361,529] →
        (∀ j : ℕ, 0 < j → j ≤ B p → ¬Certificate p j) →
          ∃ j : ℕ, B p < j ∧ Certificate p j := by
  constructor
  · intro all p hp hc miss
    obtain ⟨j,hj,h⟩ := exists_certificate hp (mod_four hc) (all p hp.two_le)
    exact ⟨j, Nat.lt_of_not_ge (fun hle => miss j hj hle h), h⟩
  · intro tail
    apply (universal_iff B).mpr
    rintro p ⟨hp,hc,miss⟩
    obtain ⟨j,hj,h⟩ := tail p hp hc (fun _ hi hle h =>
      miss _ hi hle (certificate_hit hp (mod_four hc) hi h))
    exact ⟨j,hj,certificate_hit hp (mod_four hc) (by omega) h⟩

private theorem square_residue {N : ℕ} (hn : 0 < N) {S : List ℕ}
    (test : ∀ a : Fin N, a.val^2 % N ∈ S) (v : ℕ) : v^2 % N ∈ S := by
  rw [Nat.pow_mod]
  exact test ⟨v % N, Nat.mod_lt _ hn⟩

set_option maxHeartbeats 500000 in
private theorem separation_factor {p x d f r : ℕ}
    (hc : p % 840 ∈ [1,121,169,289,361,529]) (hx : p+3 = 4*x)
    (prod : d*f = x^2) (hs : d+f = 2*x+r) (rd : r % 3 = 2)
    (square : (x-d)^2 = d*r) (disc : (f-d)^2 = r*(r+4*x)) :
    44 ≤ r ∧ (p % 840 = 1 → 116 ≤ r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have x2 : x % 2 = 1 := by omega
  have x5 : x % 5 ≠ 0 := by omega
  have dx2 : d%2 = 1 ∧ f%2 = 1 := by
    have h : (d*f)%2 = x^2%2 := by rw [prod]
    rw [Nat.mul_mod, Nat.pow_mod, x2] at h
    have table : ∀ a b : Fin 2, (a.val*b.val)%2 = 1^2%2 →
        a.val = 1 ∧ b.val = 1 := by decide
    exact table ⟨d%2,by omega⟩ ⟨f%2,by omega⟩ h
  have dx5 : d%5 ≠ 0 := by
    intro bad
    have h : (d*f)%5 = x^2%5 := by rw [prod]
    rw [Nat.mul_mod, bad, zero_mul, Nat.pow_mod] at h
    have table : ∀ a : Fin 5, 0%5 = a.val^2%5 → a.val = 0 := by decide
    exact x5 (table ⟨x%5,by omega⟩ h)
  have r16 : r%16 ∈ [0,4,12] := by
    have test : ∀ a b : Fin 16, a.val%2 = 1 → b.val%2 = 0 →
        (a.val*b.val)%16 ∈ [0,1,4,9] → b.val ∈ [0,4,12] := by decide
    have sq := square_residue (by decide : 0 < 16) (S := [0,1,4,9]) (by decide) (x-d)
    rw [square, Nat.mul_mod] at sq
    exact test ⟨d%16,by omega⟩ ⟨r%16,by omega⟩
      (show (d%16)%2 = 1 by omega) (show (r%16)%2 = 0 by omega) sq
  have n32 : r ≠ 32 := by
    intro hr
    have t : ∀ a : Fin 64, a.val^2 % 64 ≠ 32 := by decide
    have h : (x-d)^2 % 64 ≠ 32 := by
      rw [Nat.pow_mod]
      exact t ⟨(x-d)%64,by omega⟩
    rw [square,hr] at h
    omega
  have n5 : r ≠ 20 ∧ r ≠ 80 := by
    have sq := square_residue (by decide : 0 < 25)
      (S := [0,1,4,6,9,11,14,16,19,21,24]) (by decide) (x-d)
    rw [square] at sq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sq
    constructor <;> intro hr <;> rw [hr] at sq <;> omega
  have options : r = 44 ∨ r = 68 ∨ r = 92 ∨ 116 ≤ r := by
    by_cases high : 116 ≤ r
    · exact Or.inr (Or.inr (Or.inr high))
    have t : ∀ a : Fin 116, a.val%16 ∈ [0,4,12] → a.val%3 = 2 →
        a.val ≠ 20 → a.val ≠ 32 → a.val ≠ 80 →
        a.val = 44 ∨ a.val = 68 ∨ a.val = 92 ∨ 116 ≤ a.val := by decide
    exact t ⟨r,Nat.lt_of_not_ge high⟩ r16 rd n5.1 n32 n5.2
  clear hc prod hs rd square x2 x5 dx2 dx5 r16 n5 n32
  refine ⟨by omega, ?_⟩
  intro one
  have s5 := square_residue (by decide : 0 < 5) (S := [0,1,4]) (by decide) (f-d)
  have s7 := square_residue (by decide : 0 < 7) (S := [0,1,2,4]) (by decide) (f-d)
  rw [disc] at s5 s7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at s5 s7
  rcases options with h|h|h|h
  · rw [h] at s5; omega
  · rw [h] at s7; omega
  · rw [h] at s5; omega
  · exact h

/-- At the smallest possible first denominator, the smaller multiplier
falls below its linear bound by a square-root term. The constants use
only the six Mordell classes and sharpen further on the identity class. -/
theorem minimum_separation {p x i j : ℕ}
    (hc : p % 840 ∈ [1,121,169,289,361,529]) (hx : p+3 = 4*x)
    (hj : 0 < j) (ji : j ≤ i) (eq : 3*(i*j) = x*(i+j)) :
    x < 3*j ∧ 3*j ≤ 2*x ∧ 44*(3*j-x) ≤ (2*x-3*j)^2 ∧
      (p % 840 = 1 → 116*(3*j-x) ≤ (2*x-3*j)^2) := by
  have hi : 0 < i := by omega
  have low : x < 3*j := by
    have pos : 0 < x*j := Nat.mul_pos (by omega) hj
    apply Nat.lt_of_mul_lt_mul_left (a := i)
    nlinarith only [eq,pos]
  have high : 3*j ≤ 2*x := by
    apply Nat.le_of_mul_le_mul_left _ hi
    nlinarith only [eq, Nat.mul_le_mul_left x (show i+j ≤ 2*i by omega)]
  let d := 3*j-x
  let f := 3*i-x
  have pd : 0 < d := by dsimp [d]; omega
  have dx : x-d + d = x := by dsimp [d]; omega
  have df : f-d + d = f := by dsimp [d,f]; omega
  have de : d+x = 3*j := by dsimp [d]; omega
  have fe : f+x = 3*i := by dsimp [f]; omega
  have prod : d*f = x^2 := by
    have aux : (d+x)*(f+x) = x*((d+x)+(f+x)) := by
      rw [de,fe]; nlinarith only [eq]
    nlinarith only [aux]
  have sub : (x-d)^2 + 2*x*d = x^2+d^2 := by
    have := congrArg (· ^ 2) dx
    dsimp only at this
    nlinarith only [this, congrArg (· * d) dx]
  have ge : 2*x ≤ d+f := by
    apply Nat.le_of_mul_le_mul_left _ pd
    nlinarith only [prod,sub, Nat.zero_le ((x-d)^2)]
  obtain ⟨r,rs⟩ := Nat.exists_eq_add_of_le ge
  have square : (x-d)^2 = d*r := by
    nlinarith only [prod,sub, congrArg (· * d) rs]
  have disc : (f-d)^2 = r*(r+4*x) := by
    have sum : f-d+2*d = 2*x+r := by omega
    nlinarith only [congrArg (· ^ 2) sum, congrArg (· * d) df, prod]
  have rd : r%3 = 2 := by
    have h3 : p%3 = 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
    omega
  have bounds := separation_factor hc hx prod rs rd square disc
  have sub' : 2*x-3*j = x-d := by omega
  rw [sub',square]
  exact ⟨low,high,by simpa only [mul_comm d] using Nat.mul_le_mul_left d bounds.1,
    fun one => by simpa only [mul_comm d] using Nat.mul_le_mul_left d (bounds.2 one)⟩

/-- Outside the two extreme ranges the first success must come from
the minimum first denominator, with a quantitative gap at both ends. -/
theorem least_gap_refined {p j : ℕ} (hp : p.Prime)
    (hc : p % 840 ∈ [1,121,169,289,361,529])
    (hj : 0 < j) (hit : AtMultiplier 4 p j)
    (least : ∀ i : ℕ, 0 < i → AtMultiplier 4 p i → j ≤ i) :
    14*j ≤ p+7 ∨
      (∃ x : ℕ, p+3 = 4*x ∧ x < 3*j ∧ 3*j ≤ 2*x ∧
        44*(3*j-x) ≤ (2*x-3*j)^2 ∧
        (p % 840 = 1 → 116*(3*j-x) ≤ (2*x-3*j)^2)) ∨
      (3*p+1 ≤ 4*j ∧ p ∣ 4*j-1) := by
  have hc4 := mod_four hc
  rcases least_gap hp hc4 hj hit least with ⟨_,cop⟩ | far
  · obtain ⟨i,x,ji,cross,low,high⟩ := second_multiple hp hj cop hit least
    by_cases hx : p+3 = 4*x
    · have eq : 3*(i*j) = x*(i+j) := by
        rw [←hx] at cross
        nlinarith only [cross]
      exact Or.inr (Or.inl ⟨x,hx,minimum_separation hc hx hj ji eq⟩)
    · have hlow : p+7 ≤ 4*x := by omega
      exact Or.inl (by nlinarith only [hlow,high,hj])
  · exact Or.inr (Or.inr far)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
/-- Both constants are attained by ordered pairs at the minimum
first denominator. Neither example claims global minimality of j. -/
theorem separation_sharp :
    (∃ p x i j : ℕ, p.Prime ∧ p % 840 = 289 ∧ p+3 = 4*x ∧
      0 < j ∧ j ≤ i ∧ 3*(i*j) = x*(i+j) ∧ 44*(3*j-x) = (2*x-3*j)^2) ∧
    (∃ p x i j : ℕ, p.Prime ∧ p % 840 = 1 ∧ p+3 = 4*x ∧
      0 < j ∧ j ≤ i ∧ 3*(i*j) = x*(i+j) ∧ 116*(3*j-x) = (2*x-3*j)^2) := by
  exact ⟨⟨77569,19393,13244,12628,by norm_num, by decide⟩,
    ⟨26726281,6681571,4463680,4445120,by norm_num, by decide⟩⟩

#print axioms separation_sharp
#print axioms least_gap_refined
#print axioms minimum_separation
#print axioms universal_iff
#print axioms least_gap
#print axioms universal_iff_divisor

end ErdosStraus.PrimeMultiplierResidual
