import ErdosStraus.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace ErdosStraus

/-- Remove exactly one target factor from a denominator when possible. -/
def strip (p d : ℕ) : ℕ := if p ∣ d then d / p else d

def markFactor (p d : ℕ) : ℕ := if p ∣ d then p else 1
def weightFactor (p d : ℕ) : ℕ := if p ∣ d then 1 else p

theorem markFactor_mul_strip (p d : ℕ) : markFactor p d * strip p d = d := by
  by_cases h : p ∣ d
  · simpa [markFactor, strip, h, mul_comm] using Nat.div_mul_cancel h
  · simp [markFactor, strip, h]

theorem strip_pos {p d : ℕ} (hd : 0 < d) : 0 < strip p d := by
  have h := markFactor_mul_strip p d
  by_contra! he; rw [show strip p d = 0 by omega, mul_zero] at h; omega

def listGCD : List ℕ → ℕ
  | [] => 0
  | d :: ds => d.gcd (listGCD ds)

def listLCM : List ℕ → ℕ
  | [] => 1
  | d :: ds => d.lcm (listLCM ds)

theorem listGCD_dvd {x : ℕ} {ds : List ℕ} (h : x ∈ ds) : listGCD ds ∣ x := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih hx)

theorem dvd_listLCM {x : ℕ} {ds : List ℕ} (h : x ∈ ds) : x ∣ listLCM ds := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact Nat.dvd_lcm_left _ _
    · exact (ih hx).trans (Nat.dvd_lcm_right _ _)

private theorem listLCM_pos {ds : List ℕ} (h : ∀ x ∈ ds, 0 < x) : 0 < listLCM ds := by
  induction ds with
  | nil => decide
  | cons d ds ih => exact Nat.lcm_pos (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

def commonScale (p : ℕ) (ds : List ℕ) := listGCD (ds.map (strip p))
def reduced (p G d : ℕ) := strip p d / G
def commonLCM (p G : ℕ) (ds : List ℕ) := listLCM (ds.map (reduced p G))
def normalizedWeight (p G L d : ℕ) := weightFactor p d * (L / reduced p G d)

private theorem sum_normalized {p G L : ℕ} (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d)
    (hG : ∀ d ∈ ds, G ∣ strip p d) (hL : ∀ d ∈ ds, reduced p G d ∣ L) :
    unitSum ds * (p*G*L : ℕ) = ((ds.map (normalizedWeight p G L)).sum : ℕ) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := hds _ List.mem_cons_self
    have hgd := hG _ List.mem_cons_self
    have hld := hL _ List.mem_cons_self
    have hs : reduced p G d * G = strip p d := Nat.div_mul_cancel hgd
    have hlq := Nat.div_mul_cancel hld
    have hm := markFactor_mul_strip p d
    have hmw : weightFactor p d * markFactor p d = p := by
      by_cases h : p ∣ d <;> simp [weightFactor,markFactor,h]
    have hnat : normalizedWeight p G L d * d = p*G*L := by
      change weightFactor p d * (L / reduced p G d) * d = _
      calc
        _ = weightFactor p d * (L / reduced p G d) * (markFactor p d * strip p d) := congrArg _ hm.symm
        _ = (weightFactor p d * markFactor p d) * G *
              ((L / reduced p G d) * reduced p G d) := by rw [← hs]; ring
        _ = _ := by rw [hmw,hlq]
    have hone : 1/(d:ℚ) * (p*G*L : ℕ) = (normalizedWeight p G L d : ℕ) := by
      have heq : (normalizedWeight p G L d : ℚ) * d = (p*G*L : ℕ) := by exact_mod_cast hnat
      rw [← heq]; field_simp
    have ht := ih (fun x hx => hds _ (List.mem_cons_of_mem _ hx))
      (fun x hx => hG _ (List.mem_cons_of_mem _ hx)) (fun x hx => hL _ (List.mem_cons_of_mem _ hx))
    simp only [unitSum_cons, add_mul, List.map_cons, List.sum_cons, Nat.cast_add, hone, ht]

/-- The exact primitive-denominator equation. The sum on the right is pR+S,
    with R the sum of L/t at unmarked terms and S the corresponding marked sum. -/
theorem denominator_normalization {k p : ℕ} {ds : List ℕ} (hp : 0 < p)
    (hne : ds ≠ []) (hds : ∀ d ∈ ds, 0 < d) :
    let G := commonScale p ds
    let L := commonLCM p G ds
    (k:ℚ) / p = unitSum ds ↔ k*G*L = (ds.map (normalizedWeight p G L)).sum := by
  let G := commonScale p ds
  let L := commonLCM p G ds
  change (k:ℚ) / p = unitSum ds ↔ k*G*L = _
  have hG : ∀ d ∈ ds, G ∣ strip p d := fun d hd => listGCD_dvd (List.mem_map_of_mem hd)
  have hg : 0 < G := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
    have h := hG d hd
    have hpos := strip_pos (p:=p) (hds _ hd)
    by_contra! hz; rw [show G=0 by omega] at h; simp_all
  have hL : ∀ d ∈ ds, reduced p G d ∣ L := fun d hd => dvd_listLCM (List.mem_map_of_mem hd)
  have hl : 0 < L := by
    apply listLCM_pos
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have h := Nat.div_mul_cancel (hG d hd)
    have hpos := strip_pos (p:=p) (hds _ hd)
    change 0 < strip p d / G
    exact Nat.div_pos (Nat.le_of_dvd hpos (hG d hd)) hg
  have he := sum_normalized ds hds hG hL
  have hmul : (k:ℚ)/p * (p*G*L:ℕ) = (k*G*L:ℕ) := by
    push_cast; field_simp
  constructor
  · intro h; rw [← h,hmul] at he; exact_mod_cast he
  · intro h
    apply mul_right_cancel₀ (b := ((p*G*L:ℕ):ℚ)) (by positivity)
    rw [hmul,he,h]

end ErdosStraus




