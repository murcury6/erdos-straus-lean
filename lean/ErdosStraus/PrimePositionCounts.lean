import ErdosStraus.FourPrimeTypeIDensity
import ErdosStraus.UnorderedCompletions

namespace ErdosStraus.PrimePositionCounts

open Finset FourPrimeTypeIDensity

def twistedDivisors (h p x : ℕ) : Finset ℕ :=
  (x^2).divisors.filter fun d => h ∣ d+p*x

noncomputable def typeICount (k p x : ℕ) : ℕ :=
  Nat.card {r : ℕ × ℕ // IsTypeI k p x r.1 r.2}

noncomputable def typeIICount (k p x : ℕ) : ℕ :=
  Nat.card {r : ℕ × ℕ // x<r.1 ∧ r.1<r.2 ∧ p∣r.1 ∧ p∣r.2 ∧
    (k:ℚ)/p = 1/x+1/r.1+1/r.2}

private theorem split_at {k p h x : ℕ} (hp : 0<p) (hx : 0<x) (he : k*x=p+h) :
    (k:ℚ)/p = 1/x+(h:ℚ)/(p*x:ℕ) := by
  have e : (k:ℚ)*x=p+h := by exact_mod_cast he
  push_cast
  field_simp
  linarith only [e]

private theorem input_coprime {k p h x : ℕ} (hp : p.Prime) (hh : 0<h)
    (hlt : h<p) (he : k*x=p+h) : p.Coprime h ∧ x.Coprime h := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun d => hlt.not_ge (Nat.le_of_dvd hh d))
  exact ⟨hc,(Nat.coprime_add_self_left.mpr hc).coprime_dvd_left
    (show x∣p+h by rw [← he]; exact dvd_mul_left ..)⟩

private theorem twisted_gap {k p h x y z : ℕ} (hp : p.Prime) (hh : 0<h) (hlt : h<p)
    (hx : 0<x) (he : k*x=p+h) (hy : 0<y) (hz : 0<z) (hfree : ¬p∣y)
    (eqn : (k:ℚ)/p=1/x+1/y+1/z) :
    h*y-p*x ∈ twistedDivisors h p x ∧ h*y=p*x+(h*y-p*x) := by
  obtain ⟨hpc,hxc⟩ := input_coprime hp hh hlt he
  let b : BinaryCompletions h (p*x) := ⟨(y,z),hy,hz,by
    apply add_left_cancel (a:=1/(x:ℚ))
    rw [←split_at hp.pos hx he,←add_assoc,eqn]⟩
  have mem := (binaryCompletionEquiv hh (Nat.mul_pos hp.pos hx)
    (Nat.coprime_mul_iff_left.mpr ⟨hpc,hxc⟩) b).property
  change h*y-p*x ∈ binaryCompletionDivisors h (p*x) at mem
  obtain ⟨hdiv,hres⟩ := mem_filter.mp mem
  have Dpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdiv) (pow_pos (Nat.mul_pos hp.pos hx) 2)
  have hrec : h*y=p*x+(h*y-p*x) := by omega
  have pn : ¬p∣h*y-p*x := by
    intro bad
    have d : p∣h*y := hrec ▸ dvd_add (dvd_mul_right ..) bad
    exact (hp.dvd_mul.mp d).elim (hp.coprime_iff_not_dvd.mp hpc) hfree
  have cd := (hp.coprime_iff_not_dvd.mpr pn).symm.pow_right 2
  have hd := Nat.dvd_of_mem_divisors hdiv
  rw [mul_pow] at hd
  exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨cd.dvd_of_dvd_mul_left hd,by positivity⟩,hres⟩,hrec⟩

private theorem same_last {k p x y z w : ℕ}
    (ha : (k:ℚ)/p=1/x+1/y+1/z) (hb : (k:ℚ)/p=1/x+1/y+1/w) : z=w := by
  have he : 1/(z:ℚ)=1/(w:ℚ) := add_left_cancel (ha.symm.trans hb)
  exact_mod_cast (inv_injective (by simpa [one_div] using he) : (z:ℚ)=(w:ℚ))

/-- In a strict Type I completion at a small gap the denominator prime
to p precedes the one divisible by p. -/
theorem free_denominator_precedes {k p h x y z : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hlt : h<p) (he : k*x=p+h) (hy : 0<y) (hz : 0<z)
    (hfree : ¬p∣y) (eqn : (k:ℚ)/p=1/x+1/y+1/z) : y<z := by
  have hx : 0<x := by by_contra! hn; simp [show x=0 by omega] at he; omega
  obtain ⟨hm,hr⟩ := twisted_gap hp hh hlt hx he hy hz hfree eqn
  obtain ⟨hd,hm⟩ := mem_filter.mp hm
  have hres : ((h*y-p*x : ℕ) : ZMod h) = -(p*x:ℕ) :=
    eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ h).mpr hm)
  obtain ⟨a,b,_,hab,_,_,har,heq⟩ := FourPrimeShifts.typeI_of_divisor hp hk hh hlt he
    (Nat.dvd_of_mem_divisors hd) hres
  have hay : a=y := Nat.eq_of_mul_eq_mul_left hh (har.trans hr.symm)
  subst a
  simpa only [same_last heq eqn] using hab

/-- Exact Type I multiplicity, counting actual strictly ordered triples. -/
theorem typeI_exact {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hlt : h<p) (he : k*x=p+h) :
    typeICount k p x = (twistedDivisors h p x).card := by
  classical
  have hx : 0<x := by by_contra! hn; simp [show x=0 by omega] at he; omega
  let A := {r : ℕ × ℕ // IsTypeI k p x r.1 r.2}
  have recover (r : A) := twisted_gap hp hh hlt hx he (hx.trans r.property.1)
    (hx.trans (r.property.1.trans r.property.2.1)) r.property.2.2.1 r.property.2.2.2.2
  let f (r : A) : twistedDivisors h p x := ⟨h*r.val.1-p*x,(recover r).1⟩
  have inj : Function.Injective f := by
    intro r s hw
    have same : h*r.val.1-p*x=h*s.val.1-p*x := congrArg Subtype.val hw
    have hy : r.val.1=s.val.1 := Nat.eq_of_mul_eq_mul_left hh (by rw [(recover r).2,same,←(recover s).2])
    apply Subtype.ext
    refine Prod.ext hy (same_last (y:=s.val.1) ?_ s.property.2.2.2.2)
    simpa only [←hy] using r.property.2.2.2.2
  have surj : Function.Surjective f := by
    intro d
    obtain ⟨hd,hm⟩ := mem_filter.mp d.property
    have hres : (d.val : ZMod h)= -(p*x:ℕ) :=
      eq_neg_of_add_eq_zero_left (by simpa using (ZMod.natCast_eq_zero_iff _ h).mpr hm)
    obtain ⟨y,z,xy,yz,py,pz,hr,eqn⟩ := FourPrimeShifts.typeI_of_divisor hp hk hh hlt he
      (Nat.dvd_of_mem_divisors hd) hres
    refine ⟨⟨(y,z),xy,yz,py,pz,eqn⟩,Subtype.ext ?_⟩
    change h*y-p*x=d.val
    omega
  simpa [typeICount,A] using Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

private theorem binary_strict_card {h x : ℕ} (hh : 0<h) (hx : 0<x) (hc : x.Coprime h) :
    2*Nat.card {r : BinaryCompletions h x // r.val.1 < r.val.2} +
      (if h∣2 then 1 else 0) = (binaryCompletionDivisors h x).card := by
  classical
  letI := Fintype.ofEquiv (binaryCompletionDivisors h x) (binaryCompletionEquiv hh hx hc).symm
  let A := univ.filter (fun r : BinaryCompletions h x => r.val.1<r.val.2)
  let B := univ.filter (fun r : BinaryCompletions h x => r.val.2≤r.val.1)
  let C := univ.filter (fun r : BinaryCompletions h x => r.val.1≤r.val.2)
  let swap : BinaryCompletions h x ≃ BinaryCompletions h x :=
    Function.Involutive.toPerm (fun r => ⟨(r.val.2,r.val.1),r.property.2.1,r.property.1,
      r.property.2.2.trans (add_comm _ _)⟩) (by rintro ⟨⟨y,z⟩,_⟩; rfl)
  have hBC : B.card=C.card := Finset.card_equiv swap (by intro r; simp [B,C,swap])
  have hu : A ∪ B = univ := by ext; simp [A,B,lt_or_ge]
  have hd : A ∩ B = ∅ := by ext; simp [A,B]
  have sum := card_union_add_card_inter A B
  rw [hd,hu,card_empty,card_univ,hBC] at sum
  have hA : Nat.card {r : BinaryCompletions h x // r.val.1 < r.val.2} = A.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hC : unorderedBinaryCount h x = C.card := by
    rw [unorderedBinaryCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have t := twice_unorderedBinaryCount hh hx hc
  have b := card_binaryCompletions hh hx hc
  rw [Nat.card_eq_fintype_card] at b t
  rw [hC] at t
  rw [hA]
  omega

/-- Both remaining denominators divide through by p, leaving an unordered
strict binary completion of h/x. The middle divisor gives one diagonal
exactly when the reduced numerator h divides two. -/
theorem typeII_exact {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hlt : h<p) (he : k*x=p+h) :
    2*typeIICount k p x+(if h∣2 then 1 else 0) = (binaryCompletionDivisors h x).card := by
  have hx : 0<x := by by_contra! hn; simp [show x=0 by omega] at he; omega
  have hxp : x<p := by have := Nat.mul_le_mul_right x hk; omega
  let A := {r : BinaryCompletions h x // r.val.1<r.val.2}
  let B := {r : ℕ × ℕ // x<r.1 ∧ r.1<r.2 ∧ p∣r.1 ∧ p∣r.2 ∧
    (k:ℚ)/p=1/x+1/r.1+1/r.2}
  have eqv (u v : ℕ) :
      ((k:ℚ)/p=1/x+1/(p*u:ℕ)+1/(p*v:ℕ)) ↔ ((h:ℚ)/x=1/u+1/v) := by
    rw [split_at hp.pos hx he,add_assoc,add_right_inj]
    have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    push_cast
    rw [show (h:ℚ)/(p*x) = (h/x)/p by ring,
      show (1:ℚ)/(p*u)+1/(p*v)=(1/u+1/v)/p by ring]
    exact div_left_inj' pn
  let f (r : A) : B := by
    obtain ⟨⟨⟨u,v⟩,hu,hv,eqn⟩,huv⟩ := r
    exact ⟨(p*u,p*v),hxp.trans_le (Nat.le_mul_of_pos_right p hu),
      Nat.mul_lt_mul_of_pos_left huv hp.pos,dvd_mul_right ..,dvd_mul_right ..,
      (eqv u v).mpr eqn⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨u,v⟩,hu,hv,ea⟩,hab⟩ ⟨⟨⟨a,b⟩,ha,hb,eb⟩,hcd⟩ hw
    have hpairs : (p*u,p*v)=(p*a,p*b) := congrArg Subtype.val hw
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj hpairs).1)
      (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj hpairs).2)
  have surj : Function.Surjective f := by
    rintro ⟨⟨y,z⟩,xy,yz,⟨u,hu⟩,⟨v,hv⟩,eqn⟩
    change y=p*u at hu
    change z=p*v at hv
    subst y
    subst z
    have uv : u<v := Nat.lt_of_mul_lt_mul_left yz
    have up : 0<u := by
      by_contra! hn
      simp [show u=0 by omega] at xy
    have vp := up.trans uv
    exact ⟨⟨⟨(u,v),up,vp,(eqv u v).mp eqn⟩,uv⟩,rfl⟩
  have sz : Nat.card A = typeIICount k p x := Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  rw [← sz]
  exact binary_strict_card hh hx (input_coprime hp hh hlt he).2

/-- On any admissible shift at which p is 1 mod h the two residue classes
coincide. The finite identity includes the small-modulus diagonal. -/
theorem exact_type_ratio_of_prime_residue_one {k p h x : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hh : 0<h) (hlt : h<p) (he : k*x=p+h) (hclass : (p:ZMod h)=1) :
    typeICount k p x = 2*typeIICount k p x+(if h∣2 then 1 else 0) := by
  rw [typeI_exact hp hk hh hlt he,typeII_exact hp hk hh hlt he]
  apply congrArg Finset.card
  ext d
  simp only [twistedDivisors,binaryCompletionDivisors,mem_filter]
  simp only [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,hclass,one_mul]

#print axioms free_denominator_precedes
#print axioms typeI_exact
#print axioms typeII_exact
#print axioms exact_type_ratio_of_prime_residue_one

end ErdosStraus.PrimePositionCounts
