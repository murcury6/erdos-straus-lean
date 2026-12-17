import ErdosStraus.GeometricEndSpec
import ErdosStraus.GeometricShape
import Mathlib.Data.Nat.Factorization.Induction

namespace ErdosStraus.Geometric

def AllPrimeFactorsOne (m n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → q%m=1

theorem divisor_residue {m n a : ℕ} (hm : 1<m) (hn : 0<n)
    (h : AllPrimeFactorsOne m n) (ha : a ∣ n) : a%m=1 := by
  induction a using Nat.recOnMul with
  | zero => simp_all
  | one => exact Nat.mod_eq_of_lt hm
  | prime p hp => exact h _ hp ha
  | mul x y hx hy =>
    rw [Nat.mul_mod, hx ((dvd_mul_right _ _).trans ha), hy ((dvd_mul_left _ _).trans ha)]
    simpa using Nat.mod_eq_of_lt hm

private theorem ok_two {a m : ℕ} (hm : 0<m) (h : AllPrimeFactorsOne 24 m)
    (hd : a ∣ 2*m) : EndpointOK 2 a := by
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd
  have hi' := Nat.le_of_dvd (by decide : 0<2) hi
  have hj' := divisor_residue (by decide : 1<24) hm h hj
  interval_cases i <;> simp_all [EndpointOK] <;> omega

private theorem odd_divisor {j m : ℕ} (hm : m%2=1) (hj : j ∣ m) : j%2=1 := by
  by_contra! h
  have hd : 2 ∣ j := by omega
  have := Nat.mod_eq_zero_of_dvd (hd.trans hj)
  omega

private theorem ok_three {a m : ℕ} (hm : 0<m) (hodd : m%2=1)
    (h : AllPrimeFactorsOne 3 m) (hd : a ∣ 3*m) : EndpointOK 3 a := by
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd
  have hi' := Nat.le_of_dvd (by decide : 0<3) hi
  have hj' := divisor_residue (by decide : 1<3) hm h hj
  have hjo := odd_divisor hodd hj
  interval_cases i <;> simp_all [EndpointOK] <;> omega

private theorem ok_four {a m : ℕ} (hm : 0<m) (hodd : m%2=1)
    (h : AllPrimeFactorsOne 3 m) (hd : a ∣ 4*m) : EndpointOK 4 a := by
  obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd
  have hi' := Nat.le_of_dvd (by decide : 0<4) hi
  have hj' := divisor_residue (by decide : 1<3) hm h hj
  have hjo := odd_divisor hodd hj
  interval_cases i <;> simp_all [EndpointOK] <;> omega

private theorem prime_one (m : ℕ) : AllPrimeFactorsOne m 1 := by
  intro q hq hd; exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))

theorem six_endpoint_ok {a p : ℕ} (u : Block) (hp : p%720=1) (ha : 0<a)
    (hc : a.Coprime p) (hd : a ∣ u.weight p) (lo : 1≤u.size) (hi : u.size≤4)
    (hh : AllPrimeFactorsOne 24 ((p+1)/2))
    (hu : AllPrimeFactorsOne 3 ((p+2)/3)) (hv : AllPrimeFactorsOne 3 ((2*p+1)/3))
    (hw : AllPrimeFactorsOne 3 ((p+3)/4)) (hz : AllPrimeFactorsOne 3 ((3*p+1)/4)) :
    EndpointOK u.size a := by
  have ht (c : ℕ) (hd : a ∣ p*c) : a ∣ c := hc.dvd_of_dvd_mul_left hd
  have lone (hd : a ∣ 1) : EndpointOK 1 a := Nat.dvd_one.mp hd
  have two (hd : a ∣ 2) : EndpointOK 2 a := ok_two (m:=1) (by decide) (prime_one _) (by simpa)
  have three (hd : a ∣ 3) : EndpointOK 3 a := ok_three (m:=1) (by decide) (by decide) (prime_one _) (by simpa)
  have four (hd : a ∣ 4) : EndpointOK 4 a := ok_four (m:=1) (by decide) (by decide) (prime_one _) (by simpa)
  have two' (hd : a ∣ p+1) : EndpointOK 2 a :=
    ok_two (by omega) hh (by rwa [show 2*((p+1)/2) = p+1 by omega])
  have three' (hd : a ∣ p+2) : EndpointOK 3 a :=
    ok_three (by omega) (by omega) hu (by rwa [show 3*((p+2)/3)=p+2 by omega])
  have three'' (hd : a ∣ p*2+1) : EndpointOK 3 a :=
    ok_three (by omega) (by omega) hv (by rwa [show 3*((2*p+1)/3)=p*2+1 by omega])
  have hh' : AllPrimeFactorsOne 3 ((p+1)/2) := by intro q hq hd; have := hh q hq hd; omega
  have four' (hd : a ∣ p+3) : EndpointOK 4 a :=
    ok_four (by omega) (by omega) hw (by rwa [show 4*((p+3)/4)=p+3 by omega])
  have four'' (hd : a ∣ p*2+2) : EndpointOK 4 a :=
    ok_four (by omega) (by omega) hh' (by rwa [show 4*((p+1)/2)=p*2+2 by omega])
  have four''' (hd : a ∣ p*3+1) : EndpointOK 4 a :=
    ok_four (by omega) (by omega) hz (by rwa [show 4*((3*p+1)/4)=p*3+1 by omega])
  rcases u with ⟨f,m⟩
  change 1≤f+m at lo
  change f+m≤4 at hi
  change a ∣ p*f+m at hd
  change EndpointOK (f+m) a
  have hf : f≤4 := by omega
  have hm : m≤4 := by omega
  interval_cases f <;> interval_cases m <;> simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,Nat.reduceAdd] at hd ⊢ <;>
    first | omega | exact lone hd | exact two hd | exact three hd | exact four hd |
            exact lone (ht 1 (by simpa)) | exact two (ht 2 hd) |
            exact three (ht 3 hd) | exact four (ht 4 hd) | exact two' hd |
            exact three' hd | exact three'' hd | exact four' hd | exact four'' hd | exact four''' hd

end ErdosStraus.Geometric


