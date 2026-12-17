import ErdosStraus.PrimeCofactorDepth

namespace ErdosStraus.PrimeMinimumQuartet

/-- Strict four-term expansions with their smallest denominator fixed to
floor(p/5)+1 and their three largest denominators divisible by p. -/
def MinimumQuartet (p : ℕ) : Prop :=
  let T := p/5+1
  ∃ y z w : ℕ, T<y ∧ y<z ∧ z<w ∧ ¬p∣T ∧ p∣y ∧ p∣z ∧ p∣w ∧
    (5:ℚ)/p=1/T+1/y+1/z+1/w

/-- The cofactor test gives the actual three missing denominators. -/
theorem quartet_of_nested_divisors {p d r A B V : ℕ}
    (h1 : p+4=5*(A*d)) (h2 : d+3=4*(B*r)) (h3 : r+1=3*V)
    (hdr : r<d) (hpd : d<p) (hr : 1<r) : MinimumQuartet p := by
  have hA : 0<A := by by_contra! h; simp [show A=0 by omega] at h1
  have hB : 0<B := by by_contra! h; simp [show B=0 by omega] at h2
  have hV : 0<V := by omega
  have hd : 0<d := by omega
  have hp : 0<p := by omega
  have hr0 : 0<r := by omega
  have hT : p/5+1=A*d := by omega
  dsimp only [MinimumQuartet]
  rw [hT]
  let T := A*d
  let U := B*r
  have hU : 0<U := Nat.mul_pos hB hr0
  have hTpos : 0<T := Nat.mul_pos hA hd
  have ht : T<p := by dsimp [T]; omega
  have dy : d<p*U := hpd.trans_le (Nat.le_mul_of_pos_right _ hU)
  have rz : r<d*V := hdr.trans_le (Nat.le_mul_of_pos_right _ hV)
  refine ⟨p*A*U,p*T*B*V,p*T*U*V,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_lt_mul_of_pos_left dy hA
  · simpa [T,U,mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_lt_mul_of_pos_left rz (Nat.mul_pos (Nat.mul_pos hp hA) hB)
  · simpa [U,mul_assoc,mul_comm,mul_left_comm] using
      Nat.mul_lt_mul_of_pos_left hr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hTpos) hB) hV)
  · exact fun div => ht.not_ge (Nat.le_of_dvd hTpos div)
  · exact (dvd_mul_right p A).trans (dvd_mul_right ..)
  · rw [mul_assoc,mul_assoc]; exact dvd_mul_right .. 
  · rw [mul_assoc,mul_assoc]; exact dvd_mul_right ..
  · dsimp only [T,U]
    have e1 : (p:ℚ)+4=5*(A*d) := by exact_mod_cast h1
    have e2 : (d:ℚ)+3=4*(B*r) := by exact_mod_cast h2
    have e3 : (r:ℚ)+1=3*V := by exact_mod_cast h3
    push_cast
    field_simp
    linear_combination -(B:ℚ)*r*V*e1 - V*e2 - e3

/-- At any odd depth the new family contains arbitrarily large prime inputs
in the chosen identity class with an explicit minimum-first quartet. -/
theorem prime_minimum_quartets_at_odd_depth (M m : ℕ) (hM : 0<M) (odd : Odd m) (R : ℕ) :
    ∃ r>R, r.Prime ∧ r%3=2 ∧ ∀ Q : ℕ, ∃ q>Q, q.Prime ∧ q ≡ 1 [MOD M] ∧
      r∣q^m+3 ∧ (∀ i<m, ¬r∣q^i+3 ∧ ¬r∣3*q^i+1) ∧
      ∀ X : ℕ, ∃ p>X, p.Prime ∧ p ≡ 1 [MOD M] ∧ q^m∣(p+4)/5 ∧ MinimumQuartet p := by
  obtain ⟨r,rb,pr,rm,wit⟩ := PrimeCofactorDepth.prime_witnesses_at_odd_depth
    (20*M) m (by positivity) odd (max R 5)
  have big : 5<r := (le_max_right ..).trans_lt rb
  have hm : 0<m := by obtain ⟨h,he⟩ := odd; omega
  refine ⟨r,(le_max_left ..).trans_lt rb,pr,rm,?_⟩
  intro Q
  obtain ⟨q,qb,pq,qone,hit,miss,prs⟩ := wit (max Q r)
  let d := q^m
  have rd : r<d := ((le_max_right ..).trans_lt qb).trans_le
    (Nat.le_self_pow hm.ne' _)
  have co : r.Coprime 4 := pr.coprime_iff_not_dvd.mpr fun e => by
    have := Nat.le_of_dvd (by decide : 0<4) e
    omega
  have mid : M∣20*M := dvd_mul_left .. 
  have four : 4∣20*M := (by decide : 4∣20).trans (dvd_mul_right ..)
  have five : 5∣20*M := (by decide : 5∣20).trans (dvd_mul_right ..)
  have qpow : q^m ≡ 1 [MOD 4] := by
    simpa only [one_pow] using Nat.ModEq.pow m (qone.of_dvd four)
  have dm : d%4=1 := Nat.mod_eq_of_modEq qpow (by decide : 1<4)
  have hu : d+3=4*((d+3)/4) := by omega
  change r∣d+3 at hit
  have ru := co.dvd_of_dvd_mul_left (hu ▸ hit)
  obtain ⟨B,hB⟩ := ru
  refine ⟨q,(le_max_left ..).trans_lt qb,pq,qone.of_dvd mid,hit,miss,?_⟩
  intro X
  obtain ⟨p,pb,pp,pone,pdiv,_,_⟩ := prs (max X d)
  have pe := Nat.mod_eq_of_modEq (pone.of_dvd five) (by decide : 1<5)
  obtain ⟨A,hA⟩ := pdiv
  refine ⟨p,(le_max_left ..).trans_lt pb,pp,pone.of_dvd mid,⟨A,hA⟩,?_⟩
  apply quartet_of_nested_divisors (d:=d) (r:=r) (A:=A) (B:=B) (V:=(r+1)/3)
  · rw [mul_comm A d]
    change (p+4)/5=d*A at hA
    omega
  · rw [mul_comm B r,←hB]
    exact hu
  · omega
  · exact rd
  · exact (le_max_right ..).trans_lt pb
  · omega

#print axioms quartet_of_nested_divisors
#print axioms prime_minimum_quartets_at_odd_depth

end ErdosStraus.PrimeMinimumQuartet
