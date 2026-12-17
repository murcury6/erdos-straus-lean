import ErdosStraus.Construction
import ErdosStraus.GeometricSixEnds

namespace ErdosStraus

private theorem unit_quotient {m n : ℕ} (hm : 0<m) (hd : m∣n) :
    1/((n/m:ℕ):ℚ) = m/(n:ℚ) := by
  obtain ⟨j,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm]; push_cast
  by_cases h : j=0
  · simp [h]
  · field_simp

/-- If the two integral shifts D,E multiply to (p+5)^2, the four
    denominators are X, Y, pXY/5 and XY/2. The modular and parity
    hypotheses guarantee that the latter two quotients are integral. -/
theorem shifted_five_square_divisors {p D E : ℕ} (hp : p%4200=1)
    (hde : D*E=(p+5)^2) (hD : D%25=24) (hodd : D%2=1 ∨ E%2=1) :
    Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  let X := (p+D)/5
  let Y := (p+E)/5
  have hp' : 0<p := by omega
  have h₅ : D%5=4 := by omega
  have hmod : (D%5*(E%5))%5=1 := by
    rw [← Nat.mul_mod,hde,Nat.pow_mod (p+5)]
    simp [show (p+5)%5=1 by omega]
  rw [h₅] at hmod
  have he₅ : E%5=4 := by omega
  have hx : 5*X=p+D := by dsimp [X]; omega
  have hy : 5*Y=p+E := by dsimp [Y]; omega
  have hx5 : 5∣X := by dsimp [X]; omega
  have hxpos : 0<X := by omega
  have hypos : 0<Y := by omega
  have h5 : 5∣p*X*Y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx5 _) _
  have h2 : 2∣X*Y := by
    rcases hodd with h|h
    · exact dvd_mul_of_dvd_left (by omega : 2∣X) _
    · exact dvd_mul_of_dvd_right (by omega : 2∣Y) _
  have ident : 5*X*Y=p*X+p*Y+5+2*p := by
    have hprod := congrArg₂ (·*·) hx hy
    nlinarith only [hprod,hde,congrArg (p*·) hx,congrArg (p*·) hy]
  have hid : 5*(X:ℚ)*Y=(p:ℚ)*X+p*Y+5+2*p := by exact_mod_cast ident
  have h₄ : Egyptian 5 p 4 := by
    refine ⟨[X,Y,p*X*Y/5,X*Y/2],rfl,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨hxpos,hypos,Nat.div_pos (Nat.le_of_dvd (by positivity) h5) (by decide),
        Nat.div_pos (Nat.le_of_dvd (by positivity) h2) (by decide)⟩
    · simp only [unitSum_cons,unitSum_nil,add_zero,unit_quotient (by decide : 0<5) h5,
        unit_quotient (by decide : 0<2) h2,Nat.cast_mul,Nat.cast_ofNat]
      field_simp; linarith only [hid]
  exact ⟨h₄,five_to_six hp' h₄⟩

private theorem chosen_divisor {p v w : ℕ} (hp : p%4200=1) (hpair : p+5=6*v*w)
    (hv : v%25=6 ∨ v%25=16) (ho : v%2=1 ∧ w%2=1) : Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  have hvodd : Nat.ModEq 2 v 1 := ho.1
  have hwodd : Nat.ModEq 2 w 1 := ho.2
  rcases hv with h|h
  · have hm : Nat.ModEq 25 v 6 := h
    exact shifted_five_square_divisors (D:=(3*v)^2) (E:=(2*w)^2) hp
      (by rw [hpair]; ring) ((hm.mul_left 3).pow 2) (Or.inl ((hvodd.mul_left 3).pow 2))
  · have hm : Nat.ModEq 25 v 16 := h
    exact shifted_five_square_divisors (D:=(2*v)^2) (E:=(3*w)^2) hp
      (by rw [hpair]; ring) ((hm.mul_left 2).pow 2) (Or.inr ((hwodd.mul_left 3).pow 2))

/-- A divisor of (p+5)/6 in any nonidentity class 1 mod 5 modulo 25
    supplies an expansion. Its complementary divisor exchanges 6 with
    21 and 16 with 11. -/
theorem shifted_five_of_divisor_class {p v : ℕ} (hp : p%4200=1)
    (hd : v∣(p+5)/6) (h5 : v%5=1) (h25 : v%25≠1) :
    Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  obtain ⟨w,hw⟩ := hd
  have hpair : p+5=6*v*w := by rw [mul_assoc,←hw]; omega
  have ho : (v*w)%2=1 := by rw [←hw]; omega
  rw [Nat.mul_mod] at ho
  have hodd : v%2=1 ∧ w%2=1 := by
    by_cases h : v%2=0
    · simp [h] at ho
    · have h' : v%2=1 := by omega
      rw [h',one_mul,Nat.mod_mod] at ho; exact ⟨h',ho⟩
  have hmod : (v*w)%25=1 := by rw [←hw]; omega
  rw [Nat.mul_mod] at hmod
  have ht : v%25=6 ∨ v%25=11 ∨ v%25=16 ∨ v%25=21 := by omega
  rcases ht with h|h|h|h
  · exact chosen_divisor hp hpair (Or.inl h) hodd
  · rw [h] at hmod
    exact chosen_divisor hp (by simpa [mul_comm v w,mul_assoc] using hpair : p+5=6*w*v)
      (Or.inr (by omega)) hodd.symm
  · exact chosen_divisor hp hpair (Or.inr h) hodd
  · rw [h] at hmod
    exact chosen_divisor hp (by simpa [mul_comm v w,mul_assoc] using hpair : p+5=6*w*v)
      (Or.inl (by omega)) hodd.symm

theorem failure_shifted_five_divisors {p : ℕ} (hp : p%4200=1) (hf : ¬Egyptian 5 p 4) :
    ∀ v : ℕ, v∣(p+5)/6 → v%5=1 → v%25=1 := by
  intro v hd hv
  by_contra! h
  exact hf (shifted_five_of_divisor_class hp hd hv h).1

/-- When all prime factors of (p+5)/6 are 1 mod 25, the shifted-square
    test cannot apply to this p. This only rules out this construction. -/
theorem no_shifted_square_when_all_factors_one {p : ℕ} (hp : p%4200=1)
    (hh : Geometric.AllPrimeFactorsOne 25 ((p+5)/6)) {D : ℕ} (hd : D∣(p+5)^2) : D%25≠24 := by
  let h := (p+5)/6
  have hv : p+5=6*h := by dsimp [h]; omega
  have hpos : 0<h := by dsimp [h]; omega
  rw [hv,mul_pow] at hd
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd
  have hh₂ : Geometric.AllPrimeFactorsOne 25 (h^2) := fun q hq hd => hh q hq (hq.dvd_of_dvd_pow hd)
  have hjmod := Geometric.divisor_residue (by decide : 1<25) (pow_pos hpos _) hh₂ hj
  have hi' := Nat.le_of_dvd (by decide : 0<6^2) hi
  rw [Nat.mul_mod,hjmod]
  interval_cases i <;> first | decide | exact False.elim (by revert hi; decide)

/-- The second shift is ternary. A divisor s with s+1=9k in (p+9)/5
    gives d, kp(d/s), kpd, then splitting and appending give both lengths. -/
theorem shifted_nine_ternary {p k s : ℕ} (hp : p%5=1) (hs : s+1=9*k)
    (hd : s∣(p+9)/5) : Egyptian 5 p 3 ∧ Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  obtain ⟨t,ht⟩ := hd
  have hd' : p+9=5*(s*t) := by rw [←ht]; omega
  have hpos : 0<p := by omega
  have hk : 0<k := by omega
  have hspos : 0<s := by omega
  have htpos : 0<t := by by_contra! hz; rw [show t=0 by omega,mul_zero,mul_zero] at hd'; omega
  have h₃ : Egyptian 5 p 3 := by
    refine ⟨[s*t,k*p*t,k*p*(s*t)],rfl,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]; exact ⟨by positivity,by positivity,by positivity⟩
    · simp only [unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul,Nat.cast_ofNat]
      have h₁ : (p:ℚ)+9=5*(s*t:ℕ) := by exact_mod_cast hd'
      have h₂ : (s:ℚ)+1=9*k := by exact_mod_cast hs
      push_cast at h₁
      field_simp
      nlinarith only [congrArg (fun z : ℚ => (k:ℚ)*z) h₁,h₂]
  have h₄ := egyptian_split (by decide : 0<3) h₃
  exact ⟨h₃,h₄,five_to_six hpos h₄⟩

#print axioms shifted_five_square_divisors
#print axioms failure_shifted_five_divisors
#print axioms shifted_nine_ternary

end ErdosStraus


