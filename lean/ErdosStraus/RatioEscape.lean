import ErdosStraus.Normalization
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace ErdosStraus

private theorem reduced_pos_of_mem {p d : ℕ} {ds : List ℕ} (hd : d ∈ ds) (h : 0 < d) :
    0 < reduced p (commonScale p ds) d := by
  have divides : commonScale p ds ∣ strip p d := listGCD_dvd (List.mem_map_of_mem hd)
  have hm : reduced p (commonScale p ds) d * commonScale p ds = strip p d :=
    Nat.div_mul_cancel divides
  by_contra! hz
  rw [show reduced p (commonScale p ds) d = 0 by omega, zero_mul] at hm
  exact (strip_pos (p := p) h).ne' hm.symm

private theorem common_multiple_of_sizes {xs : List ℕ} {m : ℕ} (h : ∀ x ∈ xs, x ∣ m) :
    listLCM xs ∣ m := by
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    exact Nat.lcm_dvd (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem forget_weights {p m : ℕ} (hp : p ≡ 1 [MOD m]) (f : ℕ → ℕ) (ds : List ℕ) :
    (ds.map (fun d => weightFactor p d * f d)).sum ≡ (ds.map f).sum [MOD m] := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hw : weightFactor p d ≡ 1 [MOD m] := by
      unfold weightFactor
      split
      · rfl
      · exact hp
    simpa only [List.map_cons, List.sum_cons, one_mul] using (hw.mul_right (f d)).add ih

private theorem sum_le_length_mul (ds : List ℕ) (f : ℕ → ℕ) (m : ℕ)
    (h : ∀ d ∈ ds, f d ≤ m) : (ds.map f).sum ≤ ds.length * m := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

/-- If p is 1 modulo kM, any expansion of k/p with fewer than k terms has
a stripped, gcd-normalized denominator which does not divide M. -/
theorem reduced_size_escapes_divisors {k p M : ℕ} {ds : List ℕ}
    (hp : 0 < p) (hM : 0 < M) (hclass : p ≡ 1 [MOD k*M]) (hne : ds ≠ [])
    (ht : ds.length < k) (hpos : ∀ d ∈ ds, 0 < d) (he : (k:ℚ)/p = unitSum ds) :
    ∃ d ∈ ds, ¬ reduced p (commonScale p ds) d ∣ M := by
  by_contra! hall
  let G := commonScale p ds
  let L := commonLCM p G ds
  let f := fun d => L / reduced p G d
  have hLM : L ∣ M := by
    apply common_multiple_of_sizes
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hall d hd
  have hL : 0 < L := Nat.pos_of_dvd_of_pos hLM hM
  have hpL : p ≡ 1 [MOD k*L] := hclass.of_dvd (Nat.mul_dvd_mul_left k hLM)
  have how := (denominator_normalization hp hne hpos (k:=k)).mp he
  have hw : (ds.map (fun d => weightFactor p d * f d)).sum = k*G*L := how.symm
  have hzero : (ds.map f).sum ≡ 0 [MOD k*L] := by
    apply (forget_weights hpL f ds).symm.trans
    rw [hw]
    change k*G*L % (k*L) = 0 % (k*L)
    rw [show k*G*L = G*(k*L) by ring, Nat.mul_mod_left, Nat.zero_mod]
  have divides : k*L ∣ (ds.map f).sum := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hzero)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hdin : reduced p G d ∣ L := dvd_listLCM (List.mem_map_of_mem hd)
  have hf : 0 < f d := Nat.div_pos (Nat.le_of_dvd hL hdin) (reduced_pos_of_mem hd (hpos d hd))
  have hsum := hf.trans_le (List.single_le_sum (fun n _ => Nat.zero_le n) (f d)
    (List.mem_map_of_mem (f := f) hd))
  have upper := sum_le_length_mul ds f L (fun d _ => Nat.div_le_self _ _)
  exact (not_lt_of_ge (Nat.le_of_dvd hsum divides))
    (upper.trans_lt (Nat.mul_lt_mul_of_pos_right ht hL))

/-- Congruence modulo k times H! forces a normalized denominator larger
than H in every expansion, for any numerator and any length below it. -/
theorem reduced_size_gt_of_factorial_congruence {k p H : ℕ} {ds : List ℕ}
    (hp : 0 < p) (hclass : p ≡ 1 [MOD k*H.factorial]) (hne : ds ≠ [])
    (ht : ds.length < k) (hpos : ∀ d ∈ ds, 0 < d) (he : (k:ℚ)/p = unitSum ds) :
    ∃ d ∈ ds, H < reduced p (commonScale p ds) d := by
  obtain ⟨d, hd, hdiv⟩ := reduced_size_escapes_divisors hp (Nat.factorial_pos H) hclass hne ht hpos he
  refine ⟨d, hd, ?_⟩
  by_contra! hs
  exact hdiv (Nat.dvd_factorial (reduced_pos_of_mem hd (hpos d hd)) hs)

private theorem dvd_scaled_gcd {a M : ℕ} {xs : List ℕ} (h : ∀ x ∈ xs, a ∣ M*x) :
    a ∣ M*listGCD xs := by
  induction xs with
  | nil => simp [listGCD]
  | cons x xs ih =>
    rw [listGCD, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem dvd_scaled_of_ratio_den {a b M : ℕ} (ha : 0<a)
    (h : ((b:ℚ)/a).den ∣ M) : a ∣ M*b := by
  have hr : ((b:ℚ)/a).den = a / a.gcd b := by
    have he := Rat.den_mk (b:ℤ) (a:ℤ)
    simpa [Rat.divInt_eq_div, ha.ne', Int.gcd, Nat.gcd_comm] using he
  rw [hr] at h
  obtain ⟨c,hc⟩ := h
  obtain ⟨z,hz⟩ := Nat.gcd_dvd_right a b
  have hx := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  exact ⟨c*z, by calc
    M*b = (a / a.gcd b * c) * (a.gcd b * z) := congrArg₂ (· * ·) hc hz
    _ = (a / a.gcd b * a.gcd b) * (c*z) := by ring
    _ = a*(c*z) := by rw [hx]⟩

/-- Every list contains an actual pair whose stripped ratio has reduced
denominator escaping the prescribed common multiple. -/
theorem stripped_ratio_den_escapes {k p M : ℕ} {ds : List ℕ}
    (hp : 0<p) (hM : 0<M) (hclass : p ≡ 1 [MOD k*M]) (hne : ds ≠ [])
    (ht : ds.length < k) (hpos : ∀ d ∈ ds, 0 < d) (he : (k:ℚ)/p = unitSum ds) :
    ∃ d ∈ ds, ∃ e ∈ ds, ¬ ((strip p e : ℚ)/strip p d).den ∣ M := by
  obtain ⟨d,hd,hbad⟩ := reduced_size_escapes_divisors hp hM hclass hne ht hpos he
  refine ⟨d, hd, ?_⟩
  by_contra! hall
  let G := commonScale p ds
  have hscaled : strip p d ∣ M*G := by
    apply dvd_scaled_gcd
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact dvd_scaled_of_ratio_den (strip_pos (p:=p) (hpos d hd)) (hall e he)
  have hG : G ∣ strip p d := listGCD_dvd (List.mem_map_of_mem hd)
  have hg : 0<G := Nat.pos_of_dvd_of_pos hG (strip_pos (hpos d hd))
  obtain ⟨w,hw⟩ := hscaled
  apply hbad
  use w
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    M*G = strip p d * w := hw
    _ = (reduced p G d * G) * w := by rw [show reduced p G d * G = strip p d from Nat.div_mul_cancel hG]
    _ = reduced p G d * w * G := by ring

/-- The height obstruction concerns reduced rational ratios of actual terms,
so it is invariant under any common rescaling. -/
theorem stripped_ratio_den_gt {k p H : ℕ} {ds : List ℕ}
    (hp : 0<p) (hclass : p ≡ 1 [MOD k*H.factorial]) (hne : ds ≠ [])
    (ht : ds.length < k) (hpos : ∀ d ∈ ds, 0 < d) (he : (k:ℚ)/p = unitSum ds) :
    ∃ d ∈ ds, ∃ e ∈ ds, H < ((strip p e : ℚ)/strip p d).den := by
  obtain ⟨d,hd,e,he,hbad⟩ := stripped_ratio_den_escapes hp (Nat.factorial_pos H) hclass hne ht hpos he
  exact ⟨d,hd,e,he,lt_of_not_ge (fun h => hbad (Nat.dvd_factorial (Rat.pos _) h))⟩

end ErdosStraus
