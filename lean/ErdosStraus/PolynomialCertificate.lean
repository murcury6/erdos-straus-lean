import ErdosStraus.Certificate
import Mathlib.Data.Nat.ModEq

/-! Polynomial certificates on the progression `n = f + s*j`. Coefficients are
in increasing degree order. A positive integer-valued denominator is encoded
as a polynomial over the naturals divided by a fixed positive integer. -/
namespace ErdosStraus.Certificate

namespace Poly
abbrev Coeffs := List ℕ

def ev (x : ℕ) : Coeffs → ℕ
  | [] => 0
  | a::p => a + x * ev x p

def add : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (c : ℕ) (p : Coeffs) := p.map (c * ·)

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)

private theorem ev_add (x : ℕ) (p q : Coeffs) :
    ev x (add p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [add,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev]
    | cons b q => simp [add,ev,ih]; ring

private theorem ev_scale (x a : ℕ) (p : Coeffs) : ev x (scale a p) = a * ev x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons b p ih =>
    change a*b + x*ev x (scale a p) = a*(b+x*ev x p)
    rw [ih]; ring

private theorem ev_mul (x : ℕ) (p q : Coeffs) : ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => simp only [mul,ev_add,ev_scale,ev,ih]; ring

private theorem ev_mod (x m : ℕ) (p : Coeffs) :
    ev x p ≡ ev (x%m) p [MOD m] := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    exact (Nat.ModEq.refl a).add ((Nat.mod_modEq x m).symm.mul ih)

/-- Comparison also allows trailing zero coefficients. -/
def same : Coeffs → Coeffs → Bool
  | [], q => q.all (· == 0)
  | p, [] => p.all (· == 0)
  | a::p, b::q => (a == b) && same p q

private theorem ev_zero {p : Coeffs} (h : p.all (· == 0) = true) (x : ℕ) : ev x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h; simp [ev,h.1,ih h.2]

private theorem ev_same {p q : Coeffs} (h : same p q = true) (x : ℕ) : ev x p = ev x q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons a p => exact (ev_zero (p := a::p) h x).symm
  | cons a p ih =>
    cases q with
    | nil => exact ev_zero h x
    | cons b q =>
      obtain ⟨hab,ht⟩ := Bool.and_eq_true_iff.mp h
      simp [ev,beq_iff_eq.mp hab,ih ht]

structure Term where
  den : ℕ
  coeffs : Coeffs
  deriving Repr

def Term.check (z : Term) : Bool :=
  decide (0 < z.den ∧ 0 < ev 0 z.coeffs) &&
  (List.range z.den).all fun i => decide (z.den ∣ ev i z.coeffs)

private theorem Term.integral {z : Term} (h : z.check = true) (x : ℕ) :
    0 < z.den ∧ 0 < ev x z.coeffs ∧ z.den ∣ ev x z.coeffs := by
  simp only [Term.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hd,hc⟩,hr⟩ := h
  refine ⟨hd,?_,?_⟩
  · cases hz : z.coeffs with
    | nil => simp [hz,ev] at hc
    | cons a p => simp [hz,ev] at hc ⊢; omega
  · have hrem := hr (x % z.den) (Nat.mod_lt _ hd)
    exact Nat.dvd_of_mod_eq_zero ((ev_mod x z.den z.coeffs).trans (Nat.modEq_zero_iff_dvd.mpr hrem))

/-- Numerator and denominator of the sum of the rational reciprocal formulas. -/
def combine : List Term → Coeffs × Coeffs
  | [] => ([], [1])
  | z::zs =>
    let (u,v) := combine zs
    (add (scale z.den v) (mul z.coeffs u), mul z.coeffs v)

def denom (x : ℕ) (z : Term) := ev x z.coeffs / z.den

private theorem combine_sound (zs : List Term) (x : ℕ) (h : zs.all Term.check = true) :
    0 < ev x (combine zs).2 ∧
    unitSum (zs.map (denom x)) =
      (ev x (combine zs).1 : ℚ) / (ev x (combine zs).2 : ℚ) := by
  induction zs with
  | nil => simp [ev,combine]
  | cons z zs ih =>
    obtain ⟨hz,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hd,ha,hdv⟩ := Term.integral hz x
    have hx : denom x z * z.den = ev x z.coeffs := Nat.div_mul_cancel hdv
    have hxq : (denom x z : ℚ) * (z.den : ℚ) = (ev x z.coeffs : ℚ) := by exact_mod_cast hx
    have hn : 0 < denom x z := by by_contra! hh; simp [show denom x z = 0 by omega] at hx; omega
    obtain ⟨hv,he⟩ := ih hr
    simp only [combine,ev_mul,ev_add,ev_scale, List.map_cons,unitSum_cons,he,Nat.cast_mul,Nat.cast_add]
    refine ⟨Nat.mul_pos ha hv,?_⟩
    have hnn : (denom x z : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    have han : (ev x z.coeffs : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
    have hvn : (ev x (combine zs).2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
    rw [← hxq]
    field_simp


def check (k len f s : ℕ) (zs : List Term) : Bool :=
  decide (0 < f ∧ zs.length = len) && zs.all Term.check &&
  same (scale k (combine zs).2) (mul [f,s] (combine zs).1)

theorem sound {k len f s : ℕ} {zs : List Term} (h : check k len f s zs = true) (x : ℕ) :
    Egyptian k (f+s*x) len := by
  simp only [check, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hlen⟩,hr⟩,hs⟩ := h
  obtain ⟨hv,he⟩ := combine_sound zs x hr
  have hh := ev_same hs x
  simp only [ev_scale,ev_mul,ev,Nat.mul_zero,Nat.add_zero] at hh
  have hhQ : (k : ℚ) * (ev x (combine zs).2 : ℚ) =
      ((f+s*x : ℕ) : ℚ) * (ev x (combine zs).1 : ℚ) := by
    rw [Nat.mul_comm s x]; exact_mod_cast hh
  refine ⟨zs.map (denom x), by simpa using hlen,?_,?_⟩
  · intro d hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hden,hpos,hdiv⟩ := Term.integral (List.all_eq_true.mp hr z hz) x
    exact Nat.div_pos (Nat.le_of_dvd hpos hdiv) hden
  · rw [he]
    have hd : 0 < f + s*x := by omega
    have hd' : ((f+s*x : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hv' : (ev x (combine zs).2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hv
    exact (div_eq_div_iff hd' hv').mpr (by simpa [mul_comm] using hhQ)

end Poly
inductive Entry where
  | linear (row : Row)
  | polynomial (terms : List Poly.Term)

def Entry.check (c : Entry) (k len first step : ℕ) : Bool :=
  match c with
  | .linear r => r.check k len first step
  | .polynomial p => Poly.check k len first step p

theorem Entry.sound {c : Entry} {k len first step : ℕ}
    (hc : c.check k len first step = true) (j : ℕ) :
    Egyptian k (first+step*j) len := by
  cases c with
  | linear r => exact Row.sound hc j
  | polynomial p => exact Poly.sound hc j

def runMixed (k len gap first step : ℕ) : List Entry → Bool
  | [] => true
  | c :: cs => c.check k len first step && runMixed k len gap (first+gap) step cs

theorem runMixed_sound {k len gap first step : ℕ} {rows : List Entry}
    (h : runMixed k len gap first step rows = true) {i : ℕ} (hi : i < rows.length) (j : ℕ) :
    Egyptian k (first + gap*i + step*j) len := by
  induction rows generalizing first i with
  | nil => simp at hi
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using Entry.sound hc j
    | succ i =>
      have hi' : i < cs.length := by simpa using hi
      convert ih hs hi' using 1; ring

theorem liftMixed {k len M q n : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (hM : M ∣ n-1) (hf : ¬ Egyptian k n len) (rows : List Entry)
    (count : rows.length = q-1) (h : runMixed k len M (1+M) (M*q) rows = true) :
    M*q ∣ n-1 := by
  apply lift_of_cover hn hq hM hf
  intro i hi j
  exact runMixed_sound h (count ▸ hi) j

end ErdosStraus.Certificate


