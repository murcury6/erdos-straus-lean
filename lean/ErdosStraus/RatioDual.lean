import ErdosStraus.RatioRows

namespace ErdosStraus

private theorem lcm_least {xs : List ℕ} {n : ℕ} (h : ∀ x ∈ xs, x∣n) :
    listLCM xs ∣ n := by
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    exact Nat.lcm_dvd (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem gcd_greatest {xs : List ℕ} {n : ℕ} (h : ∀ x ∈ xs, n∣x) :
    n∣listGCD xs := by
  induction xs with
  | nil => exact dvd_zero _
  | cons x xs ih =>
    exact Nat.dvd_gcd (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem positive_lcm {xs : List ℕ} (h : ∀ x∈xs, 0<x) : 0<listLCM xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.lcm_pos (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

/-- The dual coordinates L/t are primitive and have the same lcm L. -/
theorem complementary_gcd_lcm {ts : List ℕ} (hne : ts≠[]) (hpos : ∀ x∈ts, 0<x)
    (hcop : listGCD ts=1) :
    let L := listLCM ts
    let xs := ts.map (fun t => L/t)
    listGCD xs=1 ∧ listLCM xs=L := by
  let L := listLCM ts
  let xs := ts.map (fun t => L/t)
  let C := listGCD xs
  let D := listLCM xs
  change C=1 ∧ D=L
  have hL : 0<L := positive_lcm hpos
  have hx (t : ℕ) (ht : t ∈ ts) : L/t ∈ xs := List.mem_map_of_mem ht
  have htx (t : ℕ) (ht : t∈ts) : t*(L/t)=L := Nat.mul_div_cancel' (dvd_listLCM ht)
  have hxp {x : ℕ} (hm : x∈xs) : 0<x := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact Nat.div_pos (Nat.le_of_dvd hL (dvd_listLCM ht)) (hpos _ ht)
  have hD : 0<D := positive_lcm (fun _ h => hxp h)
  have hCD (t : ℕ) (ht : t∈ts) : C∣L/t := listGCD_dvd (hx _ ht)
  obtain ⟨t₀,ht₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hC : 0<C := by
    by_contra! hz
    have hzero := hCD _ ht₀
    rw [show C=0 by omega, Nat.zero_dvd] at hzero
    exact (hxp (hx _ ht₀)).ne' hzero
  constructor
  · have hall (t : ℕ) (ht : t∈ts) : t∣L/C := by
      obtain ⟨y,hy⟩ := hCD _ ht
      have he : L = (t*y)*C := by rw [← htx t ht, hy]; ring
      exact ⟨y,by rw [he,Nat.mul_div_cancel _ hC]⟩
    have hd : L ≤ L/C := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hL
      ((hCD _ ht₀).trans ⟨t₀,by rw [Nat.mul_comm];exact (htx _ ht₀).symm⟩)) hC) (lcm_least hall)
    by_contra! hc; have := Nat.div_lt_self hL (by omega : 1<C); omega
  · have hdvd : D ∣ L := by
      apply lcm_least; intro x hx'
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx'
      exact ⟨t,by rw [Nat.mul_comm]; exact (htx t ht).symm⟩
    obtain ⟨w,hw⟩ := hdvd
    have hall (t : ℕ) (ht : t∈ts) : w∣t := by
      obtain ⟨u,hu⟩ := dvd_listLCM (hx t ht)
      change D=_ at hu
      use u
      apply Nat.eq_of_mul_eq_mul_right (hxp (hx t ht))
      calc
        t*(L/t)=L := htx _ ht
        _ = D*w := hw
        _ = _ := by rw [hu]; ring
    have hw' := gcd_greatest hall
    rw [hcop] at hw'
    simpa [Nat.dvd_one.mp hw'] using hw.symm

/-- A prime occurs in a reduced ratio exactly when it divides the lcm:
    one primitive denominator contains it and one is coprime to it. -/
theorem prime_ratio_support {q : ℕ} {ts : List ℕ} (hp : q.Prime) (hcop : listGCD ts=1) :
    q∣listLCM ts ↔ (∃ x∈ts, q∣x) ∧ (∃ y∈ts, ¬q∣y) := by
  constructor
  · intro h
    constructor
    · clear hcop
      induction ts with
      | nil => exact (hp.not_dvd_one h).elim
      | cons t ts ih =>
        rcases hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _)) with h|h
        · exact ⟨t,List.mem_cons_self,h⟩
        · obtain ⟨x,hx,hq⟩ := ih h; exact ⟨x,List.mem_cons_of_mem _ hx,hq⟩
    · by_contra! hall; exact hp.not_dvd_one (hcop ▸ gcd_greatest hall)
  · rintro ⟨⟨x,hx,hq⟩,_⟩; exact hq.trans (dvd_listLCM hx)

end ErdosStraus

