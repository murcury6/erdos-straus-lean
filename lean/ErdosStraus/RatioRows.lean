import ErdosStraus.Normalization
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace ErdosStraus

private theorem listGCD_mul (G : ℕ) (xs : List ℕ) :
    listGCD (xs.map (G*·)) = G*listGCD xs := by
  induction xs with
  | nil => simp [listGCD]
  | cons d xs ih => simp [listGCD,ih,Nat.gcd_mul_left]

theorem reduced_gcd_one {p : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hpos : ∀ d ∈ ds, 0<d) :
    listGCD (ds.map (reduced p (commonScale p ds)))=1 := by
  let G := commonScale p ds
  have hdiv (d : ℕ) (hd : d∈ds) : G ∣ strip p d := listGCD_dvd (List.mem_map_of_mem hd)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hg : 0<G := by
    have h := hdiv x hx
    have := strip_pos (p:=p) (hpos x hx)
    by_contra! hz; rw [show G=0 by omega] at h; simp_all
  have he : (ds.map (reduced p G)).map (G*·) = ds.map (strip p) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro d hd
    exact Nat.mul_div_cancel' (hdiv d hd)
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [← listGCD_mul,he,Nat.mul_one]
  rfl

theorem reduced_ratio_eq {p G d f : ℕ} (hg : 0<G)
    (hd : G∣strip p d) (hf : G∣strip p f) :
    (reduced p G d:ℚ)/reduced p G f = (strip p d:ℚ)/strip p f := by
  have h₁ : (reduced p G d:ℚ)*G=strip p d := by exact_mod_cast Nat.div_mul_cancel hd
  have h₂ : (reduced p G f:ℚ)*G=strip p f := by exact_mod_cast Nat.div_mul_cancel hf
  rw [← h₁,← h₂]; exact (mul_div_mul_right _ _ (by positivity)).symm

/-- An entry is an L/t coordinate and a flag recording multiplication of
    its corresponding denominator by p. -/
abbrev RatioRow := ℕ × Bool

def rowWeight (p : ℕ) (u : RatioRow) : ℕ := (if u.2 then 1 else p)*u.1
def rowDenominator (p G L : ℕ) (u : RatioRow) : ℕ := (if u.2 then p else 1)*G*(L/u.1)

private theorem weight_denominator {p G L : ℕ} (u : RatioRow) (hd : u.1∣L) :
    rowWeight p u * rowDenominator p G L u = p*G*L := by
  rcases u with ⟨x,m⟩
  have hx : x*(L/x) = L := Nat.mul_div_cancel' hd
  cases m <;> simp [rowWeight,rowDenominator] <;> nlinarith only [congrArg (fun z => p*G*z) hx]

private theorem row_sum {p G L : ℕ} (hp : 0<p) (hg : 0<G) (hl : 0<L)
    (xs : List RatioRow) (hd : ∀ u ∈ xs, u.1 ∣ L) :
    unitSum (xs.map (rowDenominator p G L)) * (p*G*L:ℕ) = ((xs.map (rowWeight p)).sum:ℕ) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    have he := weight_denominator (p:=p) (G:=G) u (hd _ List.mem_cons_self)
    have hn : 0 < rowDenominator p G L u := by
      by_contra! h; rw [show rowDenominator p G L u = 0 by omega, mul_zero] at he
      have : 0 < p*G*L := by positivity
      omega
    have heq : (rowWeight p u:ℚ)*rowDenominator p G L u = (p*G*L:ℕ) := by exact_mod_cast he
    have hone : 1/(rowDenominator p G L u:ℚ) * (p*G*L:ℕ) = rowWeight p u := by
      rw [← heq]; field_simp
    have ht := ih fun u hu => hd _ (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons,unitSum_cons,add_mul,List.sum_cons,Nat.cast_add,hone,ht]

/-- The reverse normalization: arithmetic divisibility of pR+S by kL
    constructs the list of positive integral denominators explicitly. -/
theorem egyptian_of_ratio_divisors {k p L : ℕ} (hp : 0<p) (hl : 0<L)
    (xs : List RatioRow) (hx : xs ≠ []) (hd : ∀ u ∈ xs, u.1∣L)
    (h : k*L ∣ (xs.map (rowWeight p)).sum) : Egyptian k p xs.length := by
  obtain ⟨G,he⟩ := h
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ hx
  have hweight := weight_denominator (p:=p) (G:=1) u (hd _ hu)
  have hwu : 0 < rowWeight p u := by
    by_contra! h; rw [show rowWeight p u=0 by omega,zero_mul] at hweight
    have : 0 < p*1*L := by positivity
    omega
  have hsum : 0 < (xs.map (rowWeight p)).sum := by
    exact hwu.trans_le (List.single_le_sum (fun n _ => Nat.zero_le n) (rowWeight p u) (List.mem_map_of_mem hu))
  have hG : 0<G := by by_contra! hz; rw [show G=0 by omega,mul_zero] at he; omega
  refine ⟨xs.map (rowDenominator p G L),by simp,?_,?_⟩
  · intro d h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    have hw' := weight_denominator (p:=p) (G:=G) w (hd _ hw)
    have : 0 < p*G*L := by positivity
    by_contra! hz; rw [show rowDenominator p G L w = 0 by omega,mul_zero] at hw'; omega
  · have hsum := row_sum hp hG hl xs hd
    rw [he] at hsum
    apply mul_right_cancel₀ (b:=((p*G*L:ℕ):ℚ)) (by positivity)
    rw [hsum]; push_cast; field_simp

private def fractionNumerator : List ℕ → ℕ
  | [] => 0
  | d::ds => ds.prod + d*fractionNumerator ds

private theorem list_numerator {ds : List ℕ} (hpos : ∀ d ∈ ds, 0<d) :
    unitSum ds * (ds.prod:ℕ) = fractionNumerator ds := by
  induction ds with
  | nil => simp [fractionNumerator]
  | cons d ds ih =>
    have hd := hpos _ List.mem_cons_self
    have hi := ih (fun x hx => hpos _ (List.mem_cons_of_mem _ hx))
    simp only [unitSum_cons,List.prod_cons,Nat.cast_mul,fractionNumerator,Nat.cast_add]
    rw [← hi]; field_simp

/-- A prime target in lowest terms forces a multiple of p in every
    expansion. When k>t, there must also be a denominator prime to p. -/
theorem both_mark_classes {p k : ℕ} {ds : List ℕ} (hp : p.Prime) (hpk : ¬p∣k)
    (ht : ds.length<k) (hpos : ∀ d ∈ ds, 0<d) (he : (k:ℚ)/p=unitSum ds) :
    (∃ d∈ds, p∣d) ∧ (∃ d∈ds, ¬p∣d) := by
  constructor
  · have he' := list_numerator hpos
    rw [← he] at he'
    have hpp : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    field_simp at he'
    have hh : p∣k*ds.prod := ⟨fractionNumerator ds,by exact_mod_cast (by linarith only [he'] : (k:ℚ)*ds.prod=p*(fractionNumerator ds))⟩
    have hd := (hp.dvd_mul.mp hh).resolve_left hpk
    clear he' he hh ht hpos
    induction ds with
    | nil => simpa using hp.not_dvd_one hd
    | cons d ds ih =>
      rcases hp.dvd_mul.mp hd with h|h
      · exact ⟨d,List.mem_cons_self,h⟩
      · obtain ⟨x,hx,hxp⟩ := ih h; exact ⟨x,List.mem_cons_of_mem _ hx,hxp⟩
  · by_contra! hall
    have small {ls : List ℕ} (hs : ∀ d∈ls, p≤d) : unitSum ls ≤ (ls.length:ℚ)/p := by
      induction ls with
      | nil => simp
      | cons d ls ih =>
        have h := (one_div_le_one_div_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast hs d List.mem_cons_self) : (1:ℚ)/d ≤ 1/p)
        have := ih fun x hx => hs _ (List.mem_cons_of_mem _ hx)
        simp only [unitSum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_div]; linarith
    have hh := small (ls:=ds) (fun x hx => Nat.le_of_dvd (hpos _ hx) (hall _ hx))
    rw [← he] at hh
    have hle := (div_le_div_iff_of_pos_right (by exact_mod_cast hp.pos)).mp hh
    exact (not_le.mpr ht) (by exact_mod_cast hle)

end ErdosStraus

