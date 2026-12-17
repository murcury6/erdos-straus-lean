import ErdosStraus.Construction

namespace ErdosStraus

/-- With u+1=12c, the shifted constructions use X=d(u+1)/6=2dc.
    Repeated entries give exactly five denominators. -/
theorem shifted_six_left {n u d c : ℕ} (hn : 0<n) (hd : 0<d) (hc : 0<c)
    (hs : n+6=d*u) (hu : u+1=12*c) : Egyptian 6 n 5 := by
  let v := d*c
  refine ⟨[2*v,2*n*c,n*v,n*v,n*v],rfl,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    dsimp [v]; exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩
  · simp only [v,unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul,Nat.cast_ofNat]
    have he : n+6+d=12*(d*c) := by nlinarith only [hs,congrArg (d*·) hu]
    have he' : (n:ℚ)+6+d=12*((d:ℚ)*c) := by exact_mod_cast he
    field_simp; linarith only [he']

theorem shifted_six_right {n u d c : ℕ} (hn : 0<n) (hd : 0<d) (hc : 0<c)
    (hs : 6*n+1=d*u) (hu : u+1=12*c) : Egyptian 6 n 5 := by
  let v := d*c
  refine ⟨[2*n*v,2*n*c,v,v,v],rfl,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    dsimp [v]; exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩
  · simp only [v,unitSum_cons,unitSum_nil,add_zero,Nat.cast_mul,Nat.cast_ofNat]
    have he : 6*n+1+d=12*(d*c) := by nlinarith only [hs,congrArg (d*·) hu]
    have he' : 6*(n:ℚ)+1+d=12*((d:ℚ)*c) := by exact_mod_cast he
    field_simp; linarith only [he']

private theorem six_shift_parameters {N r : ℕ} (hp : 0<N) (h7 : 7∣N)
    (hr : r%6=5) (hd : r∣N/7) :
    ∃ u d c : ℕ, 0<d ∧ 0<c ∧ N=d*u ∧ u+1=12*c := by
  obtain ⟨t,ht⟩ := hd
  have hN : N=7*(r*t) := by rw [←ht,Nat.mul_div_cancel' h7]
  have htpos : 0<t := by by_contra! hz; rw [show t=0 by omega,mul_zero,mul_zero] at hN; omega
  by_cases hu : r%12=11
  · exact ⟨r,7*t,(r+1)/12,by positivity,by omega,by rw [hN]; ring,by omega⟩
  · have hmod : (7*r)%12=11 := by omega
    exact ⟨7*r,t,(7*r+1)/12,htpos,by omega,by rw [hN]; ring,by omega⟩

/-- Either cofactor of n=1 mod 42 supplies a five-term expansion via
    any divisor congruent to 5 modulo 6 (in particular a prime divisor). -/
theorem shifted_six_of_divisor {n r : ℕ} (hn : n%42=1) (hr : r%6=5)
    (hd : r∣(n+6)/7 ∨ r∣(6*n+1)/7) : Egyptian 6 n 5 := by
  rcases hd with hd|hd
  · obtain ⟨u,d,c,hd,hc,hN,hu⟩ := six_shift_parameters (by omega) (by omega) hr hd
    exact shifted_six_left (by omega) hd hc hN hu
  · obtain ⟨u,d,c,hd,hc,hN,hu⟩ := six_shift_parameters (by omega) (by omega) hr hd
    exact shifted_six_right (by omega) hd hc hN hu

theorem failure_shifted_six_divisors {n : ℕ} (hn : n%42=1) (hf : ¬Egyptian 6 n 5) :
    ∀ r : ℕ, r∣(n+6)/7 ∨ r∣(6*n+1)/7 → r%6=1 := by
  intro r hd
  have hf5 : r%6≠5 := fun h => hf (shifted_six_of_divisor hn h hd)
  have unit {N : ℕ} (h : N%6=1) (d : r∣N) : r%6=1 := by
    have h₂ : ¬2∣r := fun k => by have := k.trans d; omega
    have h₃ : ¬3∣r := fun k => by have := k.trans d; omega
    omega
  rcases hd with hd|hd <;> exact unit (by omega) hd

theorem failure_shifted_six_prime_factors {n : ℕ} (hn : n%42=1) (hf : ¬Egyptian 6 n 5)
    {q : ℕ} (_hq : q.Prime) (hd : q∣(n+6)/7 ∨ q∣(6*n+1)/7) : q%6=1 :=
  failure_shifted_six_divisors hn hf q hd

#print axioms shifted_six_of_divisor
#print axioms failure_shifted_six_prime_factors

end ErdosStraus
