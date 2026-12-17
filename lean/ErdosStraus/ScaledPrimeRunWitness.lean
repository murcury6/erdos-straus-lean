import ErdosStraus.PrimePositionCounts

namespace ErdosStraus.ScaledPrimeRunWitness

open Finset PrimePositionCounts

/-- A strict three-term Egyptian representation with smallest denominator x. -/
def StrictFirst (k n x : ℕ) : Prop :=
  0 < x ∧ ∃ y z : ℕ, x < y ∧ y < z ∧ (k:ℚ)/n = 1/x + 1/y + 1/z

/-- At least T distinct strict completions with first denominator x. -/
def ManyStrictFirst (k n x T : ℕ) : Prop :=
  0 < x ∧ ∃ S : Finset (ℕ × ℕ), T ≤ S.card ∧ ∀ r ∈ S,
    x < r.1 ∧ r.1 < r.2 ∧ (k:ℚ)/n = 1/x + 1/r.1 + 1/r.2

theorem ManyStrictFirst.strictFirst {k n x T : ℕ} (h : ManyStrictFirst k n x T) (hT : 0<T) :
    StrictFirst k n x := by
  obtain ⟨hx,S,hs,each⟩ := h
  obtain ⟨⟨y,z⟩,hyz⟩ := card_pos.mp (hT.trans_le hs)
  exact ⟨hx,y,z,each (y,z) hyz⟩

theorem strict_of_typeII {k p x : ℕ} (hx : 0<x) (hc : 0<typeIICount k p x) :
    StrictFirst k p x := by
  obtain ⟨⟨⟨y,z⟩,hxy,hyz,_,_,he⟩⟩ := (Nat.card_pos_iff.mp hc).1
  exact ⟨hx,y,z,hxy,hyz,he⟩

theorem StrictFirst.egyptian {k n x : ℕ} (h : StrictFirst k n x) : Egyptian k n 3 := by
  obtain ⟨hx,y,z,hxy,hyz,he⟩ := h
  refine ⟨[x,y,z],rfl,?_,?_⟩
  · intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl <;> omega
  · simpa [add_assoc] using he

private theorem scale_equation {k p x y z : ℕ} (s : ℕ)
    (he : (k:ℚ)/p=1/x+1/y+1/z) :
    (k:ℚ)/(s*p:ℕ)=1/(s*x:ℕ)+1/(s*y:ℕ)+1/(s*z:ℕ) := by
  push_cast
  rw [show (k:ℚ)/(s*p)=((k:ℚ)/p)/s by ring,he]
  ring

theorem StrictFirst.scale_dvd {k p n x : ℕ} (h : StrictFirst k p x) (hn : 0<n) (hd : p∣n) :
    StrictFirst k n (n/p*x) := by
  have hprod := Nat.div_mul_cancel hd
  have hs := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  obtain ⟨hx,y,z,hxy,hyz,he⟩ := h
  exact ⟨Nat.mul_pos hs hx,n/p*y,n/p*z,Nat.mul_lt_mul_of_pos_left hxy hs,
    Nat.mul_lt_mul_of_pos_left hyz hs,by simpa only [hprod] using scale_equation (n/p) he⟩

/-- The count at p gives this many distinct pairs at n. Both new
denominators are divisible by n, and the first denominator is prescribed. -/
theorem scaled_typeII_pairs {k p n x : ℕ} (hn : 0<n) (hd : p∣n)
    (hc : 0<typeIICount k p x) :
    ∃ S : Finset (ℕ × ℕ), S.card = typeIICount k p x ∧ ∀ r ∈ S,
      n/p*x<r.1 ∧ r.1<r.2 ∧ n∣r.1 ∧ n∣r.2 ∧
      (k:ℚ)/n=1/(n/p*x:ℕ)+1/r.1+1/r.2 := by
  classical
  let A := {r : ℕ × ℕ // x<r.1 ∧ r.1<r.2 ∧ p∣r.1 ∧ p∣r.2 ∧
    (k:ℚ)/p=1/x+1/r.1+1/r.2}
  have ha : 0 < Nat.card A := hc
  letI := (Nat.card_pos_iff.mp ha).2
  letI := Fintype.ofFinite A
  have hprod := Nat.div_mul_cancel hd
  have hs := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  let f (r : A) : ℕ × ℕ := (n/p*r.val.1,n/p*r.val.2)
  have inj : Function.Injective f := by
    intro r s he
    exact Subtype.ext (Prod.ext (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left hs (congrArg Prod.snd he)))
  refine ⟨univ.map ⟨f,inj⟩,?_,?_⟩
  · simp only [card_map,card_univ]
    exact (Nat.card_eq_fintype_card (α:=A)).symm
  intro r hr
  obtain ⟨u,_,rfl⟩ := mem_map.mp hr
  obtain ⟨hxy,hyz,hpy,hpz,he⟩ := u.property
  refine ⟨Nat.mul_lt_mul_of_pos_left hxy hs,Nat.mul_lt_mul_of_pos_left hyz hs,?_,?_,?_⟩
  · simpa only [hprod] using (Nat.mul_dvd_mul_left (n/p) hpy)
  · simpa only [hprod] using (Nat.mul_dvd_mul_left (n/p) hpz)
  · simpa only [hprod] using scale_equation (n/p) he

theorem many_scaled_of_typeII {k p n x T : ℕ} (hn : 0<n) (hd : p∣n) (hx : 0<x)
    (hT : 0<T) (hcount : T≤typeIICount k p x) : ManyStrictFirst k n (n/p*x) T := by
  have hs := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  obtain ⟨S,sz,each⟩ := scaled_typeII_pairs hn hd (hT.trans_le hcount)
  refine ⟨Nat.mul_pos hs hx,S,sz.symm ▸ hcount,?_⟩
  intro r hr
  obtain ⟨hxy,hyz,_,_,he⟩ := each r hr
  exact ⟨hxy,hyz,he⟩

theorem scaled_position_identity {n p k j : ℕ} (hd : p∣n) (hp1 : p%k=1) (hkj : 1≤k*j) :
    k*(n/p*(p/k+j)) = n+n/p*(k*j-1) := by
  have h := Nat.mod_add_div p k
  rw [hp1] at h
  have edge : k*(p/k+j) = p+(k*j-1) := by rw [Nat.mul_add]; omega
  calc
    _ = n/p*(k*(p/k+j)) := by ring
    _ = _ := by rw [edge,Nat.mul_add,Nat.div_mul_cancel hd]

theorem scaled_first_injective {n p q k j : ℕ} (hn : 0<n) (hp : p∣n) (hq : q∣n)
    (hp1 : p%k=1) (hq1 : q%k=1) (hkj : 2≤k*j)
    (he : n/p*(p/k+j)=n/q*(q/k+j)) : p=q := by
  have h : k*(n/p*(p/k+j))=k*(n/q*(q/k+j)) := congrArg (k*·) he
  rw [scaled_position_identity hp hp1 (by omega),scaled_position_identity hq hq1 (by omega)] at h
  have hdiv : n/p=n/q := Nat.eq_of_mul_eq_mul_right (by omega : 0<k*j-1) (Nat.add_left_cancel h)
  have hprod := Nat.div_mul_cancel hp
  have hs := Nat.div_pos (Nat.le_of_dvd hn hp) (Nat.pos_of_dvd_of_pos hp hn)
  exact Nat.eq_of_mul_eq_mul_left hs (hprod.trans (by rw [hdiv,Nat.div_mul_cancel hq]))

/-- For prime divisors the first denominator already determines its source prime
whenever the unscaled first denominator lies strictly between zero and p. -/
theorem scaled_first_prime_unique {n p q x y : ℕ} (hn : 0<n) (hp : p.Prime) (hq : q.Prime)
    (hpD : p∣n) (hqD : q∣n) (hx : 0<x) (hxp : x<p) (he : n/p*x = n/q*y) : p=q := by
  have cross : q*x=p*y := Nat.eq_of_mul_eq_mul_left hn (calc
    n*(q*x) = (n/p*p)*(q*x) := by rw [Nat.div_mul_cancel hpD]
    _ = p*q*(n/p*x) := by ring
    _ = p*q*(n/q*y) := by rw [he]
    _ = (n/q*q)*(p*y) := by ring
    _ = n*(p*y) := by rw [Nat.div_mul_cancel hqD])
  obtain hq'|hx' := hp.dvd_mul.mp (show p∣q*x by rw [cross]; exact dvd_mul_right ..)
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
  · exact False.elim (hxp.not_ge (Nat.le_of_dvd hx hx'))

theorem position_bounds {p k j H : ℕ} (hk : 2≤k) (hj : 0<j) (hkj : k*j≤H+1)
    (hp : 2*(H+1)<p) : 0<p/k+j ∧ p/k+j<p := by
  have hj' : j ≤ k*j := by simpa using Nat.mul_le_mul_right j (show 1≤k by omega)
  have hdiv := Nat.mul_div_le p k
  have h2 := Nat.mul_le_mul_right (p/k) hk
  omega

#print axioms strict_of_typeII
#print axioms StrictFirst.egyptian
#print axioms StrictFirst.scale_dvd
#print axioms scaled_typeII_pairs
#print axioms many_scaled_of_typeII
#print axioms scaled_first_injective
#print axioms scaled_first_prime_unique
#print axioms position_bounds

end ErdosStraus.ScaledPrimeRunWitness
