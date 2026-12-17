import ErdosStraus.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace ErdosStraus

/-- Scaling all denominators of a representation of mk/n by m gives k/n. -/
theorem divide_numerator {k n m t : ℕ} (hm : 0 < m) (h : Egyptian (m*k) n t) :
    Egyptian k n t := by
  obtain ⟨ds,hl,hp,hs⟩ := h
  refine ⟨ds.map (m*·), by simpa using hl, ?_, ?_⟩
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    exact Nat.mul_pos hm (hp d hd)
  · rw [unitSum_scale,←hs,Nat.cast_mul]
    have hmq : (m:ℚ) ≠ 0 := by positivity
    field_simp

/-- Before splitting the last two terms, the remainder is c/(AB). -/
private theorem quartet_balance {A B n c : ℚ} (hA : A ≠ 0) (hB : B ≠ 0) (hn : n ≠ 0)
    (h₁ : B+c=(c+1)*A) (h₂ : (c+1)*n+1=(c+2)*B) :
    (c+2)/n = 1/A + 1/(n*B) + c/(A*B) := by
  have e : (c+1)/B = 1/A + c/(A*B) := by field_simp; linarith only [h₁]
  calc
    _ = 1/(n*B) + (c+1)/B := by field_simp; linarith only [h₂]
    _ = _ := by rw [e]; ring

/-- A single identity for the unscaled and common-30 quartets.
Write A=d+1, B=(ug+1)d+1, n=(ug+2)d+1. -/
theorem common_quartet_identity {g u l k d A B n T : ℕ}
    (hu : 0 < u) (hl : 0 < l) (hA : A=d+1) (hB : B=(u*g+1)*d+1)
    (hn : n=(u*g+2)*d+1) (hT : g*T=A*B+1) (hk : u*l*k=u*g+2) :
    (k : ℚ)/n = 1/(u*l*A : ℕ) + 1/(u*l*n*B : ℕ) +
      1/(l*T : ℕ) + 1/(l*A*B*T : ℕ) := by
  have pa : 0 < A := by omega
  have pb : 0 < B := by omega
  have pn : 0 < n := by omega
  have pt : 0 < T := Nat.pos_of_ne_zero (fun ht => by simp [ht] at hT)
  have nzA : (A : ℚ) ≠ 0 := by positivity
  have nzB : (B : ℚ) ≠ 0 := by positivity
  have nzn : (n : ℚ) ≠ 0 := by positivity
  have nzu : (u : ℚ) ≠ 0 := by positivity
  have nzl : (l : ℚ) ≠ 0 := by positivity
  have nzt : (T : ℚ) ≠ 0 := by positivity
  have ec : (g : ℚ)*T=A*B+1 := by exact_mod_cast hT
  have ek : (u : ℚ)*l*k=u*g+2 := by exact_mod_cast hk
  have ha : (B : ℚ)+u*g=(u*g+1)*A := by rw [hB,hA]; push_cast; ring
  have hb : ((u : ℚ)*g+1)*n+1=(u*g+2)*B := by rw [hn,hB]; push_cast; ring
  have ep : (g : ℚ)/(A*B) = 1/T + 1/(A*B*T) := by
    field_simp
    linarith only [ec]
  have eb := quartet_balance nzA nzB nzn ha hb
  push_cast
  calc
    (k : ℚ)/n = ((u*g+2)/n)/(u*l) := by rw [←ek]; field_simp
    _ = (1/A + 1/(n*B) + u*(g/(A*B)))/(u*l) := by rw [eb]; ring
    _ = _ := by rw [ep]; field_simp; ring

private theorem product_test {g u d : ℕ} (h : g ∣ (d+1)^2+1) :
    g ∣ (d+1)*((u*g+1)*d+1)+1 := by
  convert Nat.dvd_add h (dvd_mul_right g (u*d*(d+1))) using 1; ring

/-- For b≥3 and A≥2, the square-divisor test gives the explicit quartet in the notes. -/
theorem common_quartet_of_square {b A : ℕ} (hb : 3 ≤ b) (hA : 2 ≤ A)
    (hdiv : b-2 ∣ A^2+1) :
    let n := b*(A-1)+1
    let B := (b-1)*(A-1)+1
    let T := (A*B+1)/(b-2)
    (b : ℚ) / n = unitSum [A,n*B,T,A*B*T] ∧ Egyptian b n 4 := by
  dsimp only
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ A)
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
  have heA : A=d+1 := by omega
  have heb : b=g+2 := by omega
  rw [heA,heb] at hdiv ⊢
  simp only [Nat.add_sub_cancel] at hdiv ⊢
  let B := (g+1)*d+1
  let n := (g+2)*d+1
  let T := ((d+1)*B+1)/g
  have dv : g ∣ (d+1)*B+1 := by simpa [B] using (product_test (u := 1) hdiv)
  have hT : g*T=(d+1)*B+1 := Nat.mul_div_cancel' dv
  have ht : 0 < T := Nat.pos_of_ne_zero (fun h => by simp [h] at hT)
  have eqn := common_quartet_identity (g:=g) (u:=1) (l:=1) (k:=g+2) (d:=d)
    (A:=d+1) (B:=B) (n:=n) (T:=T) (by decide) (by decide) rfl (by simp [B])
    (by simp [n]) hT (by simp)
  have eqsum : ((g+2 : ℕ) : ℚ)/n = unitSum [d+1,n*B,T,(d+1)*B*T] := by
    simpa [add_assoc] using eqn
  have hpos : ∀ z ∈ [d+1,n*B,T,(d+1)*B*T], 0 < z := by
    have hn : 0 < n := by dsimp [n]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    simpa using And.intro (Nat.succ_pos d)
      (And.intro (Nat.mul_pos hn hB) (And.intro ht (by positivity : 0 < (d+1)*B*T)))
  simpa [n,B,T,show g+2-1=g+1 by omega] using
    And.intro eqsum (show Egyptian (g+2) n 4 from ⟨_,rfl,hpos,eqsum⟩)

private theorem square_test_of_shift {g d n : ℕ} (odd : Odd g) (he : n=2*(g+1)*d+1)
    (h : g ∣ (n+1)^2+4) : g ∣ (d+1)^2+1 := by
  have htwo := Nat.coprime_two_right.mpr odd
  apply (htwo.mul_right htwo).dvd_of_dvd_mul_left
  have eqn : (n+1)^2+4 =
      (2*2)*((d+1)^2+1) + g*(4*g*d^2+8*d*(d+1)) := by rw [he]; ring
  rw [eqn] at h
  exact (Nat.dvd_add_left (dvd_mul_right g _)).mp h

/-- The directly testable common-quartet criterion, with its four actual denominators. -/
theorem common_thirty_of_divisors {g n : ℕ} (hn : 1 < n) (hg : g%60=29)
    (h₁ : 2*(g+1) ∣ n-1) (h₂ : g ∣ (n+1)^2+4) :
    let l := (g+1)/30
    let d := (n-1)/(2*(g+1))
    let A := d+1
    let B := (2*g+1)*d+1
    let T := (A*B+1)/g
    (30 : ℚ)/n = unitSum [2*l*A,2*l*n*B,l*T,l*A*B*T] ∧ Egyptian 30 n 4 := by
  let l := (g+1)/30
  let d := (n-1)/(2*(g+1))
  let A := d+1
  let B := (2*g+1)*d+1
  let T := (A*B+1)/g
  have hl : 0 < l := by dsimp [l]; omega
  have hld : 30*l = g+1 := by dsimp [l]; omega
  have hd : 2*(g+1)*d = n-1 := Nat.mul_div_cancel' h₁
  have hen : n=2*(g+1)*d+1 := by omega
  have hodd : Odd g := ⟨g/2,by omega⟩
  have hs := square_test_of_shift hodd hen h₂
  have hprod : g ∣ A*B+1 := product_test (u:=2) hs
  have ht : g*T=A*B+1 := Nat.mul_div_cancel' hprod
  have hT : 0 < T := Nat.pos_of_ne_zero (fun hz => by simp [hz] at ht)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have eqn := common_quartet_identity (k:=30) (u:=2) (g:=g) (d:=d) (A:=A) (B:=B)
    (T:=T) (n:=n) (by decide) hl rfl rfl (by rw [hen]; ring) ht (by omega)
  have hsum : (30 : ℚ)/n = unitSum [2*l*A,2*l*n*B,l*T,l*A*B*T] := by
    simpa [add_assoc] using eqn
  refine ⟨hsum,⟨_,rfl,?_,hsum⟩⟩
  change ∀ z ∈ [2*l*A,2*l*n*B,l*T,l*A*B*T], 0<z
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

/-- One quartet for 30 supplies quartets for both 5 and 6, and an exact quintet for 6. -/
theorem targets_of_common_thirty {n : ℕ} (h : Egyptian 30 n 4) :
    Egyptian 5 n 4 ∧ Egyptian 6 n 4 ∧ Egyptian 6 n 5 := by
  have h₅ := divide_numerator (k:=5) (m:=6) (by decide) h
  have h₆ := divide_numerator (k:=6) (m:=5) (by decide) h
  exact ⟨h₅,h₆,egyptian_split (by decide) h₆⟩

theorem common_divisor_targets {g n : ℕ} (hn : 1 < n) (hg : g%60=29)
    (h₁ : 2*(g+1) ∣ n-1) (h₂ : g ∣ (n+1)^2+4) :
    Egyptian 5 n 4 ∧ Egyptian 6 n 4 ∧ Egyptian 6 n 5 :=
  targets_of_common_thirty (common_thirty_of_divisors hn hg h₁ h₂).2

/-- On the additional class 8 ∣ n-1 the same construction provides a quartet for 60/n. -/
theorem common_sixty_of_divisors {g n : ℕ} (hn : 1 < n) (hg : g%60=29)
    (h₁ : 2*(g+1) ∣ n-1) (h₂ : g ∣ (n+1)^2+4) (h₈ : 8 ∣ n-1) :
    Egyptian 60 n 4 := by
  obtain ⟨d,hd⟩ := h₁
  have hen : n=2*(g+1)*d+1 := by omega
  have hdp : 0 < d := Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero] at hd; omega)
  have hr : (2*(g+1)*d)%8=0 := hd ▸ Nat.mod_eq_zero_of_dvd h₈
  rw [Nat.mul_mod,show (2*(g+1))%8=4 by omega] at hr
  have hd2 : 2 ∣ d := by omega
  have htwo : 2 ∣ (d+1)^2+1 := by
    obtain ⟨t,ht⟩ := hd2
    exact ⟨2*t^2+2*t+1,by rw [ht]; ring⟩
  have ho : Odd g := ⟨g/2,by omega⟩
  have hs := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd htwo
    (square_test_of_shift ho hen h₂)
  have hsq : 2*g+2-2 ∣ (d+1)^2+1 := by simpa using hs
  have raw := (common_quartet_of_square (by omega : 3 ≤ 2*g+2) (by omega : 2 ≤ d+1) hsq).2
  let l := (g+1)/30
  have hl : 0 < l := by dsimp [l]; omega
  have hb : 2*g+2=l*60 := by dsimp [l]; omega
  have he : (2*g+2)*(d+1-1)+1=n := by rw [hen,Nat.add_sub_cancel]; ring
  rw [he,hb] at raw
  exact divide_numerator hl raw

/-- Every positive divisor of the numerator inherits the same number of terms. -/
theorem egyptian_numerator_of_dvd {b k n t : ℕ} (hb : 0 < b) (hk : k ∣ b)
    (h : Egyptian b n t) : Egyptian k n t := by
  obtain ⟨m,rfl⟩ := hk
  have hm : 0 < m := Nat.pos_of_mul_pos_left hb
  exact divide_numerator hm (by simpa only [Nat.mul_comm m k] using h)

theorem targets_of_common_multiple {b n : ℕ} (hb : 0 < b) (hm : 30 ∣ b)
    (h : Egyptian b n 4) : Egyptian 5 n 4 ∧ Egyptian 6 n 4 ∧ Egyptian 6 n 5 :=
  targets_of_common_thirty (egyptian_numerator_of_dvd hb hm h)

end ErdosStraus




