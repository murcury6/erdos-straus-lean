import ErdosStraus.Basic

/-! Divisor-partition certificates. A successful row covers every natural parameter
on an arithmetic progression. All tests use exact natural-number arithmetic. -/
namespace ErdosStraus

namespace Certificate

/-- Common multiple and the base denominators in the two parts of a partition. -/
structure Row where
  common : ℕ
  left : List ℕ
  right : List ℕ
  deriving Repr

def weight (L : ℕ) (ds : List ℕ) : ℕ := (ds.map (L / ·)).sum

def regular (L : ℕ) (ds : List ℕ) : Bool :=
  ds.all fun d => decide (0 < d ∧ d ∣ L)

/-- If the scale is integral initially and has integral step, it is integral everywhere. -/
def Row.check (c : Row) (k length first step : ℕ) : Bool :=
  decide (0 < k ∧ 0 < c.common ∧ 0 < first ∧
    c.left.length + c.right.length = length) &&
  regular c.common c.left && regular c.common c.right &&
  decide (0 < first * weight c.common c.left + weight c.common c.right ∧
    k * c.common ∣ first * weight c.common c.left + weight c.common c.right) &&
  decide (k * c.common ∣ step * weight c.common c.left)

private theorem regular_iff {ds : List ℕ} {L : ℕ} :
    regular L ds = true ↔ ∀ d ∈ ds, 0 < d ∧ d ∣ L := by
  simp [regular]

private theorem weighted_sum {L : ℕ} (hL : 0 < L) (ds : List ℕ)
    (hr : ∀ d ∈ ds, 0 < d ∧ d ∣ L) :
    unitSum ds = (weight L ds : ℚ) / L := by
  induction ds with
  | nil => simp [unitSum, weight]
  | cons d ds ih =>
    obtain ⟨hd,hdiv⟩ := hr d (by simp)
    have hprod : ((L / d : ℕ) : ℚ) * (d : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    have htail := ih (fun x hx => hr x (by simp [hx]))
    change (1 : ℚ) / d + unitSum ds = _
    rw [htail]
    simp only [weight, List.map_cons, List.sum_cons, Nat.cast_add]
    field_simp
    nlinarith

theorem Row.sound {c : Row} {k length first step : ℕ}
    (hc : c.check k length first step = true) (j : ℕ) :
    Egyptian k (first + step * j) length := by
  simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, regular_iff] at hc
  obtain ⟨⟨⟨⟨⟨hk,hL,hfirst,hlen⟩,hl⟩,hr⟩,hinit,h0⟩,hstep⟩ := hc
  obtain ⟨a,ha⟩ := h0
  obtain ⟨b,hb⟩ := hstep
  let n := first + step*j
  let y := a + b*j
  have hn : 0 < n := by dsimp [n]; omega
  have hy : 0 < y := by
    have : 0 < a := by rw [ha] at hinit; exact Nat.pos_of_mul_pos_left hinit
    dsimp [y]; omega
  have hs : n * weight c.common c.left + weight c.common c.right =
      k * c.common * y := by
    dsimp [n,y]
    calc
      _ = (first * weight c.common c.left + weight c.common c.right) +
          (step * weight c.common c.left)*j := by ring
      _ = _ := by rw [ha,hb]; ring
  have hsQ : (n : ℚ) * (weight c.common c.left : ℚ) + (weight c.common c.right : ℚ) =
      (k : ℚ) * (c.common : ℚ) * (y : ℚ) := by exact_mod_cast hs
  refine ⟨c.left.map (y * ·) ++ c.right.map ((n*y) * ·), ?_, ?_, ?_⟩
  · simpa using hlen
  · intro d hd
    simp only [List.mem_append, List.mem_map] at hd
    rcases hd with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact Nat.mul_pos hy (hl x hx).1
    · exact Nat.mul_pos (Nat.mul_pos hn hy) (hr x hx).1
  · change (k:ℚ)/n = _
    rw [unitSum_append, unitSum_scale, unitSum_scale, weighted_sum hL _ hl, weighted_sum hL _ hr, Nat.cast_mul]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hy
    have hLq : (c.common : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
    field_simp
    nlinarith only [hsQ]

/-- Consecutive rows cover consecutive initial values separated by `gap`. -/
def run (k len gap first step : ℕ) : List Row → Bool
  | [] => true
  | c :: cs => c.check k len first step && run k len gap (first+gap) step cs

theorem run_sound {k len gap first step : ℕ} {rows : List Row}
    (h : run k len gap first step rows = true) {i : ℕ} (hi : i < rows.length) (j : ℕ) :
    Egyptian k (first + gap*i + step*j) len := by
  induction rows generalizing first i with
  | nil => simp at hi
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using Row.sound hc j
    | succ i =>
      have hi' : i < cs.length := by simpa using hi
      convert ih hs hi' using 1; ring

/-- The parameter of the incoming failure modulus is forced to be divisible by q. -/
theorem lift_of_cover {k len M q n : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hM : M ∣ n-1) (hf : ¬ Egyptian k n len)
    (cover : ∀ i < q-1, ∀ j, Egyptian k (1+M+M*i+M*q*j) len) :
    M*q ∣ n-1 := by
  obtain ⟨u,hu⟩ := hM
  by_cases hz : u % q = 0
  · obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨v, by rw [hu,hv]; ring⟩
  · let i := u % q - 1
    have hi : i < q-1 := by
      have := Nat.mod_lt u hq; dsimp [i]; omega
    have he : 1 + i + q * (u/q) = u := by
      have := Nat.mod_add_div u q; dsimp [i]; omega
    have hrep : 1+M+M*i+M*q*(u/q) = n := by
      calc
        _ = 1 + M*(1+i+q*(u/q)) := by ring
        _ = n := by rw [he,←hu]; omega
    exact False.elim (hf (hrep ▸ cover i hi (u/q)))

theorem lift {k len M q n : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hM : M ∣ n-1) (hf : ¬ Egyptian k n len) (rows : List Row)
    (count : rows.length = q-1) (h : run k len M (1+M) (M*q) rows = true) :
    M*q ∣ n-1 := by
  apply lift_of_cover hn hq hM hf
  intro i hi j
  exact run_sound h (count ▸ hi) j

end Certificate
end ErdosStraus



