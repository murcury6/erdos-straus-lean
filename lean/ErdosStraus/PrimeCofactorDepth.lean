import ErdosStraus.PrimeDivisorChildren
import Mathlib.Data.Nat.ChineseRemainder

namespace ErdosStraus.PrimeCofactorDepth

open PrimeDivisorChildren

private theorem primes_in_class {D a : ℕ} (hD : 0<D) (ha : a.Coprime D) (B : ℕ) :
    ∃ p>B, p.Prime ∧ p ≡ a [MOD D] := by
  letI : NeZero D := ⟨hD.ne'⟩
  obtain ⟨p,big,pr,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime ..).mpr ha) B
  exact ⟨p,big,pr,(ZMod.natCast_eq_natCast_iff ..).mp res⟩

private theorem crt_primes {M D : ℕ} [NeZero D] (hM : 0<M) (co : M.Coprime D)
    (u : ZMod D) (unit : IsUnit u) (B : ℕ) :
    ∃ p>B, p.Prime ∧ p ≡ 1 [MOD M] ∧ (p:ZMod D)=u := by
  let a := Nat.chineseRemainder co 1 u.val
  have ud : u.val.Coprime D := (ZMod.isUnit_iff_coprime ..).mp (by simpa using unit)
  have good := Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),a.property.2.gcd_eq.trans ud⟩
  obtain ⟨p,big,pr,res⟩ := primes_in_class (Nat.mul_pos hM (NeZero.pos D)) good B
  have one := (res.of_dvd (dvd_mul_right M D)).trans a.property.1
  have endres := (res.of_dvd (dvd_mul_left D M)).trans a.property.2
  exact ⟨p,big,pr,one,by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr endres⟩

private theorem distinct_small {r a b : ℕ} (ha : a<r) (hb : b<r) (eq : (a:ZMod r)=b) :
    a=b := by
  have := (ZMod.natCast_eq_natCast_iff ..).mp eq
  simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this

private theorem first_hit {r m : ℕ} (hm : 0<m) (large : 9^(2*m)<r)
    {a : ZMod r} (root : a^m = -3) {i : ℕ} (hi : i<m) :
    a^i ≠ -3 ∧ 3*a^i ≠ -1 := by
  have square : (a^2)^m = (9:ZMod r) := by rw [← pow_mul,mul_comm,pow_mul,root]; ring
  have exchange : ((a^2)^i)^m = (9:ZMod r)^i := by rw [← pow_mul,mul_comm,pow_mul,square]
  have bound (j : ℕ) (hj : j≤2*m) : 9^j<r :=
    (Nat.pow_le_pow_right (by decide) hj).trans_lt large
  constructor
  · intro eq
    have s : (a^2)^i=(9:ZMod r) := by rw [← pow_mul,mul_comm,pow_mul,eq]; ring
    rw [s] at exchange
    have same : 9^m=9^i := distinct_small (bound _ (by omega)) (bound _ (by omega))
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using exchange)
    exact (Nat.pow_lt_pow_right (by decide : 1<9) hi).ne same.symm
  · intro eq
    have s : (9:ZMod r)*(a^2)^i=1 := by
      rw [← pow_mul,mul_comm,pow_mul]
      calc
        _ = (3*a^i)^2 := by ring
        _ = _ := by rw [eq]; ring
    have sm := congrArg (fun z : ZMod r => z^m) s
    simp only [mul_pow,one_pow,exchange,←pow_add] at sm
    have same : 9^(m+i)=1 := distinct_small (bound _ (by omega))
      ((one_le_pow₀ (by decide : 1≤(9:ℕ))).trans_lt large) (by simpa using sm)
    have strict := Nat.pow_lt_pow_right (by decide : 1<9) (show 0<m+i by omega)
    simp [same] at strict

private theorem final_primes {M m r q : ℕ} (hM : 0<M)
    (pr : r.Prime) (big : 4<r) (rm : r%3=2) (pq : q.Prime) (qb : 5*M<q)
    (root : (q:ZMod r)^m = -3) (X : ℕ) :
    ∃ p>X, p.Prime ∧ p ≡ 1 [MOD M] ∧ q^m∣(p+4)/5 ∧
      Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  let K := q^m
  have cq : q.Coprime (5*M) := pq.coprime_iff_not_dvd.mpr
    (fun d => qb.not_ge (Nat.le_of_dvd (by positivity) d))
  have cq4 : q.Coprime 4 := pq.coprime_iff_not_dvd.mpr
    (fun d => by have := Nat.le_of_dvd (by decide : 0<4) d; omega)
  have r4 : r.Coprime 4 := pr.coprime_iff_not_dvd.mpr
    (fun d => big.not_ge (Nat.le_of_dvd (by decide) d))
  letI : NeZero K := ⟨(pow_pos pq.pos m).ne'⟩
  have unit := ((ZMod.isUnit_iff_coprime 4 K).mpr (cq4.symm.pow_right m)).neg
  obtain ⟨p,bp,pp,one,res⟩ := crt_primes (Nat.mul_pos (by decide) hM)
    (cq.symm.pow_right m) (-(4:ZMod K)) unit X
  have mod5 := Nat.mod_eq_of_modEq (one.of_dvd (dvd_mul_right 5 M)) (by decide : 1<5)
  let t := p/5
  have pt : p=5*t+1 := by dsimp [t]; omega
  have dK : K∣p+4 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [res]; ring)
  rw [show p+4=5*(t+1) by omega] at dK
  have d := (cq.pow_left m).coprime_dvd_right (dvd_mul_right 5 M)
  have hit := d.dvd_of_dvd_mul_left dK
  have divr : r∣q^m+3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [root]; ring)
  obtain ⟨five,six⟩ := targets_of_divisor (Or.inl hit) r4 rm (Or.inl divr)
  exact ⟨p,bp,pp,one.of_dvd (dvd_mul_left M 5),by rwa [show (p+4)/5=t+1 by omega],
    pt ▸ five,pt ▸ six⟩

/-- A successful divisor may first appear at arbitrarily large odd power depth
for a chosen auxiliary prime. Both the cofactor prime and the input prime can
be arbitrarily large and equal to one modulo any previously prescribed M. -/
theorem prime_witnesses_at_odd_depth (M m : ℕ) (hM : 0<M) (odd : Odd m) (R : ℕ) :
    ∃ r>R, r.Prime ∧ r%3=2 ∧ ∀ B : ℕ, ∃ q>B, q.Prime ∧ q ≡ 1 [MOD M] ∧
      r∣q^m+3 ∧ (∀ i<m, ¬r∣q^i+3 ∧ ¬r∣3*q^i+1) ∧
      ∀ X : ℕ, ∃ p>X, p.Prime ∧ p ≡ 1 [MOD M] ∧ q^m∣(p+4)/5 ∧
        Egyptian 5 p 4 ∧ Egyptian 6 p 5 := by
  have hm : 0<m := by obtain ⟨h,he⟩ := odd; omega
  have co : Nat.Coprime 2 (3*m) := Nat.coprime_mul_iff_right.mpr ⟨by decide,odd.coprime_two_left⟩
  obtain ⟨r,rb,pr,rc⟩ := primes_in_class (Nat.mul_pos (by decide : 0<3) hm) co
      (max (max R M) (max 5 (9^(2*m))))
  have old := (le_max_right R M).trans_lt ((le_max_left ..).trans_lt rb)
  have big := (le_max_left 5 _).trans_lt ((le_max_right ..).trans_lt rb)
  have large := (le_max_right 5 _).trans_lt ((le_max_right ..).trans_lt rb)
  have rm := Nat.mod_eq_of_modEq (rc.of_dvd (dvd_mul_right 3 m)) (by decide : 2<3)
  have rem := Nat.mod_eq_of_modEq rc (show 2<3*m by omega)
  let b := r/(3*m)
  have rr : r=3*m*b+2 := by have := Nat.mod_add_div r (3*m); dsimp [b]; omega
  let e := 3*b*(m-1)+1
  have exp : e*m=(r-1)*(m-1)+1 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [show r-1=3*m*b+1 by omega]
    dsimp only [e]
    rw [hd]
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
    ring
  letI : Fact r.Prime := ⟨pr⟩
  let u := (-(3:ZMod r))^e
  have three : (3:ZMod r) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0<3) d
    omega
  have root : u^m = -3 := by
    dsimp [u]
    rw [← pow_mul,exp,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr three)]
    simp
  have uu : IsUnit u := (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr three)).pow e
  have cop : M.Coprime r := (pr.coprime_iff_not_dvd.mpr
    (fun d => old.not_ge (Nat.le_of_dvd hM d))).symm
  refine ⟨r,(le_max_left R M).trans_lt ((le_max_left ..).trans_lt rb),pr,rm,?_⟩
  intro B
  obtain ⟨q,qbig,pq,qone,qu⟩ := crt_primes hM cop u uu (max B (5*M))
  have qroot : (q:ZMod r)^m = -3 := by rw [qu,root]
  have hit : r∣q^m+3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; rw [qroot]; ring)
  refine ⟨q,(le_max_left ..).trans_lt qbig,pq,qone,hit,?_,
    final_primes hM pr (by omega) rm pq ((le_max_right ..).trans_lt qbig) qroot⟩
  intro i hi
  obtain ⟨left,right⟩ := first_hit hm large qroot hi
  constructor
  · intro hd
    have := (ZMod.natCast_eq_zero_iff ..).mpr hd
    push_cast at this
    exact left (eq_neg_of_add_eq_zero_left this)
  · intro hd
    have := (ZMod.natCast_eq_zero_iff ..).mpr hd
    push_cast at this
    exact right (eq_neg_of_add_eq_zero_left this)

#print axioms prime_witnesses_at_odd_depth

end ErdosStraus.PrimeCofactorDepth
