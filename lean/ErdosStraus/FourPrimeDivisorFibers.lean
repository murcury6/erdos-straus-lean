import ErdosStraus.FourPrimeShifts
import ErdosStraus.SubsetProductFibers

namespace ErdosStraus.FourPrimeDivisorFibers

open Finset BinomialShift

/-- A divisor of the prescribed first denominator in the class -1/k gives
a strict Type I completion. Its second denominator determines that divisor. -/
theorem typeI_of_twisted_divisor {k p c x d : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hc : 0<c) (hsmall : c<p) (he : k*x=p+c) (hd : d∣x)
    (hclass : (k : ZMod c)*d = -1) :
    ∃ y z : ℕ, x<y ∧ y<z ∧ ¬p∣y ∧ p∣z ∧ c*y=p*x+x^2/d ∧
      (k:ℚ)/p = 1/x + 1/y + 1/z := by
  have hd2 : d∣x^2 := hd.trans (by simp [pow_two])
  have hx2 : (x^2/d)*d=x^2 := Nat.div_mul_cancel hd2
  have prod : ((x^2/d : ℕ) : ZMod c)*d=(x : ZMod c)^2 := by
    simpa only [Nat.cast_mul,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod c)) hx2
  have shift : (k : ZMod c)*x=p := by
    have eqn := congrArg (fun n : ℕ => (n : ZMod c)) he
    simpa using eqn
  apply FourPrimeShifts.typeI_of_divisor hp hk hc hsmall he (Nat.div_dvd_of_dvd hd2)
  push_cast
  linear_combination ((x^2/d : ℕ) : ZMod c)*hclass - (k : ZMod c)*prod - (x : ZMod c)*shift

/-- A single squarefree divisor in the twisted class yields exponentially
many distinct second denominators, each supporting a strict Type I triple. -/
theorem many_typeI_of_residue_seed {k p c x d : ℕ} (hp : p.Prime) (hk : 2≤k)
    (hc : 0<c) (hsmall : c<p) (he : k*x=p+c) (a : (ZMod c)ˣ)
    (ha : (k : ZMod c)*(a : ZMod c) = -1) (hsq : Squarefree d)
    (hd : d∣x) (hseed : (d : ZMod c) = a) :
    ∃ Y : Finset ℕ, 2^((x.primeFactors\c.primeFactors).card+1) ≤ Y.card * 2^c.totient ∧
      ∀ y∈Y, ∃ z : ℕ, x<y ∧ y<z ∧ ¬p∣y ∧ p∣z ∧
        (k:ℚ)/p = 1/x + 1/y + 1/z := by
  classical
  have hx : 0<x := by by_contra! h; simp [show x=0 by omega] at he; omega
  let W := squarefreeResidueDivisors x c a
  have dv (w : W) : w.val∣x := (Nat.mem_divisors.mp (mem_filter.mp w.property).1).1
  have pick (w : W) := typeI_of_twisted_divisor hp hk hc hsmall he (dv w)
    (show (k : ZMod c)*w.val = -1 by rw [(mem_filter.mp w.property).2.2,ha])
  choose y z xy yz py pz rec eqn using pick
  have inj : Function.Injective y := by
    intro i j same
    have hdiv : x^2/i.val=x^2/j.val := by
      apply Nat.add_left_cancel (n := p*x)
      exact (rec i).symm.trans ((congrArg (c * ·) same).trans (rec j))
    have eqprod (w : W) : (x^2/w.val)*w.val=x^2 :=
      Nat.div_mul_cancel ((dv w).trans (by simp [pow_two]))
    have nonzero : 0<x^2/i.val := Nat.pos_of_dvd_of_pos
      (Nat.div_dvd_of_dvd ((dv i).trans (by simp [pow_two]))) (pow_pos hx 2)
    apply Subtype.ext
    apply Nat.eq_of_mul_eq_mul_left nonzero
    calc _ = x^2 := eqprod i
         _ = _ := by simpa only [hdiv] using (eqprod j).symm
  refine ⟨univ.image y,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact squarefree_residue_divisor_lower a hx hc hsq hd hseed
  · intro v hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact ⟨z w,xy w,yz w,py w,pz w,eqn w⟩

#print axioms typeI_of_twisted_divisor
#print axioms many_typeI_of_residue_seed

end ErdosStraus.FourPrimeDivisorFibers
