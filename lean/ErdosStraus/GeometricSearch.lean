import ErdosStraus.GeometricShape

namespace ErdosStraus
namespace Geometric

def finalWeight (p : ℕ) (c : ℕ) : Steps → ℕ
  | [] => c
  | (_,u) :: s => finalWeight p (u.weight p) s

private theorem polynomial_add (p a b d c : ℕ) (s : Steps) :
    polynomial p a b (d+c) s = d * b^(span s) + polynomial p a b c s := by
  cases s with
  | nil => simp [polynomial, span]
  | cons h s => rcases h with ⟨g,u⟩; simp [polynomial, span]; ring

theorem polynomial_end {p a b c : ℕ} {s : Steps} (hs : valid s) :
    ∃ z, polynomial p a b c s = b*z + a^(span s) * finalWeight p c s := by
  induction s generalizing c with
  | nil => exact ⟨0, by simp [span, polynomial, finalWeight]⟩
  | cons h s ih =>
    rcases h with ⟨g,u⟩
    rcases hs with ⟨hg,_,hs⟩
    obtain ⟨z,hz⟩ := ih (c := u.weight p) hs
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
    refine ⟨c*b^(g+span s) + a^(g+1)*z, ?_⟩
    simp only [span, polynomial, finalWeight, hz, pow_add, pow_succ]
    ring

private theorem weight_pos {p : ℕ} (hp : 0 < p) {u : Block} (hu : 0 < u.size) :
    0 < u.weight p := by
  unfold Block.size at hu
  unfold Block.weight
  rcases Nat.eq_zero_or_pos u.free with h | h
  · simp [h] at *; omega
  · have := Nat.mul_pos hp h; omega

/-- The binary length supplies an upper bound for the trial-division square root. -/
def trialLimit (n : ℕ) := 2^(n.log2/2+1)

private theorem sqrt_le_trialLimit (n : ℕ) : n.sqrt ≤ trialLimit n := by
  have h : n < 2^(n.log2+1) := Nat.lt_log2_self
  have hpow : 2^(n.log2+1) ≤ (trialLimit n)^2 := by
    rw [trialLimit, ← pow_mul]; apply Nat.pow_le_pow_right (by decide); omega
  nlinarith [Nat.sqrt_le n]

def divisors (n : ℕ) : List ℕ :=
  ((List.range (trialLimit n+1)).filter (fun i => 0 < i && n % i == 0)).flatMap
    (fun i => [i, n/i])

private theorem mem_divisors {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d ∈ divisors n := by
  obtain ⟨q,hq⟩ := hd
  have hdpos : 0 < d := by by_contra! h; rcases Nat.eq_zero_of_le_zero h with rfl; simp_all
  have hqpos : 0 < q := by by_contra! h; rcases Nat.eq_zero_of_le_zero h with rfl; simp_all
  simp only [divisors, List.mem_flatMap, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
  have ht := sqrt_le_trialLimit n
  by_cases h : d ≤ q
  · have he : d ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    exact ⟨d, ⟨by omega, hdpos, Nat.mod_eq_zero_of_dvd ⟨q,hq⟩⟩, Or.inl rfl⟩
  · have he : q ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith)
    refine ⟨q, ⟨by omega, hqpos, Nat.mod_eq_zero_of_dvd ⟨d, by nlinarith⟩⟩, Or.inr ?_⟩
    rw [hq, Nat.mul_div_cancel _ hqpos]

def blocks (n : ℕ) : List Block :=
  (List.range (n+1)).flatMap fun f =>
    (List.range (n-f+1)).map (fun m => ⟨f,m⟩)

private theorem mem_blocks {n : ℕ} {u : Block} (h : u.size ≤ n) : u ∈ blocks n := by
  rcases u with ⟨f,m⟩
  change f + m ≤ n at h
  simp only [blocks, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨f, by omega, m, by omega, rfl⟩

def bases (p n : ℕ) : List ℕ :=
  ((blocks n).filter (fun u => 0 < u.size)).flatMap (fun u => divisors (u.weight p))

private theorem mem_bases {p n d : ℕ} {u : Block} (hp : 0 < p)
    (hpos : 0 < u.size) (hsize : u.size ≤ n) (hd : d ∣ u.weight p) :
    d ∈ bases p n := by
  apply List.mem_flatMap.mpr
  exact ⟨u, List.mem_filter.mpr ⟨mem_blocks hsize, by simpa⟩, mem_divisors (weight_pos hp hpos) hd⟩

theorem end_mem {p n c : ℕ} {s : Steps} (hs : valid s)
    (hsize : count s ≤ n) (sne : s ≠ []) :
    ∃ u : Block, 0 < u.size ∧ u.size ≤ n ∧ finalWeight p c s = u.weight p := by
  induction s generalizing c with
  | nil => contradiction
  | cons h s ih =>
    rcases h with ⟨g,u⟩
    rcases hs with ⟨_,hu,hs⟩
    simp only [count] at hsize
    cases s with
    | nil => exact ⟨u, hu, by omega, rfl⟩
    | cons x xs => exact ih (c:=u.weight p) hs (by omega) (by simp)

/-- Gaps allowed by the next carry. For a>1 each positive gap costs at
    least one binary digit of the current positive carry. -/
def gaps (a c : ℕ) : List ℕ :=
  (List.range (c.log2+1)).filter fun g => 0 < g && c % a^g == 0

private theorem gap_mem {a c g : ℕ} (ha : 1 < a) (hc : 0 < c)
    (hg : 0 < g) (hd : a^g ∣ c) : g ∈ gaps a c := by
  have h₂ : 2^g ≤ c := le_trans (Nat.pow_le_pow_left ha _) (Nat.le_of_dvd hc hd)
  have hl := (Nat.le_log2 hc.ne').2 h₂
  simpa [gaps, Nat.lt_succ_iff, hg, Nat.mod_eq_zero_of_dvd hd] using hl

/-- The fuel counts occupied levels. Empty exponent gaps are exhausted by
    exact divisibility of the carry, regardless of their initial magnitude. -/
def search (p a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, c, rem => rem == 0 && c % k == 0
  | fuel+1, k, c, rem =>
    if rem == 0 then c % k == 0 else
    (gaps a c).any fun g =>
      ((blocks rem).filter (fun u => 0 < u.size)).any fun u =>
        search p a b fuel (k*b^g) (c/a^g*b^g + u.weight p) (rem-u.size)

private theorem search_complete {p a b : ℕ} (hp : 0 < p) (ha : 1 < a)
    (hab : a.Coprime b) {s : Steps} (hs : valid s) {fuel : ℕ} (hf : s.length ≤ fuel)
    {k c : ℕ} (hc : 0 < c)
    (hd : k*(a*b)^(span s) ∣ polynomial p a b c s) :
    search p a b fuel k c (count s) = true := by
  induction s generalizing fuel k c with
  | nil =>
    simp only [span, pow_zero, mul_one, polynomial] at hd
    cases fuel <;> simp [count, search, Nat.mod_eq_zero_of_dvd hd]
  | cons x s ih =>
    rcases x with ⟨g,u⟩
    rcases hs with ⟨hg,hu,hs⟩
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hA : a^g ∣ k*(a*b)^(g+span s) := by
        exact ⟨k*b^g*(a*b)^(span s), by rw [pow_add,mul_pow]; ring⟩
      have hsum : a^g ∣ c * b^(g+span s) + a^g * polynomial p a b (u.weight p) s := hA.trans hd
      have hac : a^g ∣ c :=
        ((hab.pow_left g).pow_right (g+span s)).dvd_of_dvd_mul_right
          ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hsum)
      have hgmem := gap_mem ha hc hg hac
      have hEq : polynomial p a b c ((g,u)::s) =
          a^g * polynomial p a b (c/a^g*b^g + u.weight p) s := by
        rw [polynomial, polynomial_add, pow_add]
        have he := Nat.div_mul_cancel hac
        calc
          _ = (c / a^g * a^g) * (b^g * b^(span s)) + a^g * polynomial p a b (u.weight p) s := by rw [he]
          _ = _ := by ring
      have hscale : k*(a*b)^(span ((g,u)::s)) =
          a^g * (k*b^g*(a*b)^(span s)) := by simp [span, pow_add, mul_pow]; ring
      rw [hEq, hscale] at hd
      have hdiv := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by omega : 0<a) g) hd
      have hr : 0 < u.size + count s := by omega
      simp only [count, search, beq_iff_eq, show ¬ (u.size + count s = 0) by omega,
        if_false, List.any_eq_true]
      refine ⟨g,hgmem,u,List.mem_filter.mpr ⟨mem_blocks (by omega), by simpa⟩, ?_⟩
      simpa using ih hs (by simpa using hf) (by have := weight_pos hp hu; omega) hdiv

private theorem length_le_count {s : Steps} (hs : valid s) : s.length ≤ count s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rcases x with ⟨g,u⟩
    rcases hs with ⟨_,hu,hs⟩
    have := ih hs
    simp only [List.length_cons, count]
    omega

/-- Exhaust all endpoint bases, multiplicities, marks and exponent gaps. -/
def check (k p t : ℕ) : Bool :=
  let bs := (bases p (t-1)).dedup
  (blocks t).any fun u =>
    if u.size = 0 then false else
    if u.size = t then u.weight p % k == 0 else
    (divisors (u.weight p)).any fun a => bs.any fun b =>
      0 < b && b < a && a.gcd b == 1 &&
        search p a b t k (u.weight p) (t-u.size)

theorem check_complete {k p t : ℕ} (hp : 0 < p) (h : Shape k p t) :
    check k p t = true := by
  obtain ⟨a,b,u,s,hb,hba,hab,hu,hs,hcnt,hd⟩ := h
  simp only [check, List.any_eq_true]
  refine ⟨u, mem_blocks (by omega), ?_⟩
  simp only [show u.size ≠ 0 by omega, if_false]
  cases s with
  | nil =>
    simp only [count, Nat.add_zero] at hcnt
    simp only [span, pow_zero, mul_one, polynomial] at hd
    simp [hcnt, Nat.mod_eq_zero_of_dvd hd]
  | cons x s =>
    rcases x with ⟨g,v⟩
    obtain ⟨hg,hv,hvs⟩ := hs
    have he : 0 < g + span s := by omega
    have hsize : u.size < t := by simp [count] at hcnt; omega
    have hsp : span ((g,v)::s) = g + span s := rfl
    have hA : a ∣ k*(a*b)^(g+span s) :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right a b) he.ne') _
    have hB : b ∣ k*(a*b)^(g+span s) :=
      dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left b a) he.ne') _
    have hdA : a ∣ u.weight p * b^(g+span s) + a^g * polynomial p a b (v.weight p) s := hA.trans hd
    have hdU : a ∣ u.weight p :=
      (hab.pow_right _).dvd_of_dvd_mul_right
        ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_pow_self _ hg.ne') _)).mpr hdA)
    obtain ⟨z,hz⟩ := polynomial_end (p:=p) (a:=a) (b:=b) (c:=u.weight p) (s:=(g,v)::s) ⟨hg,hv,hvs⟩
    have hpol := hB.trans hd
    rw [hz] at hpol
    have hlast : b ∣ finalWeight p (u.weight p) ((g,v)::s) :=
      (hab.symm.pow_right _).dvd_of_dvd_mul_left
        ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hpol)
    have hcm : count ((g,v)::s) ≤ t-1 := by omega
    obtain ⟨w,hw,hwn,heq⟩ := end_mem (s:=(g,v)::s) (c:=u.weight p) ⟨hg,hv,hvs⟩ hcm (by simp)
    rw [heq] at hlast
    simp only [hsize.ne, if_false, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    refine ⟨a, mem_divisors (weight_pos hp hu) hdU, b, ?_, ⟨⟨hb,hba⟩, hab⟩, ?_⟩
    · simpa using mem_bases hp hw hwn hlast
    · have hlen := length_le_count (s:=(g,v)::s) ⟨hg,hv,hvs⟩
      rw [show t-u.size = count ((g,v)::s) by omega]
      exact search_complete (s:=(g,v)::s) hp (by omega) hab ⟨hg,hv,hvs⟩ (by omega) (weight_pos hp hu) hd

end Geometric
end ErdosStraus





