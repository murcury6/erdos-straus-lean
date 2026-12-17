import ErdosStraus.PrimePositionMarkedRun
import ErdosStraus.ExplicitRunInputs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Logic.Equiv.Fin.Basic

namespace ErdosStraus.PrimePositionQuantitativeCRT

open Finset ExplicitRunTransfer

/-- A polynomial least-prime bound on every reduced residue class.
The factor 2 includes the trivial modulus and absorbs absolute constants. -/
def PolynomialLeastPrime (A : ℕ) : Prop :=
  ∀ n a : ℕ, 0 < n → a.Coprime n →
    ∃ q : ℕ, q.Prime ∧ q ≡ a [MOD n] ∧ q ≤ (2 * n) ^ A

private abbrev Slot (H m : ℕ) := Fin H × Fin m

private def gap {H m : ℕ} (x : Slot H m) : ℕ := x.1.val + 1

/-- Distinct labels modulo an auxiliary Bertrand prime separate all marked
primes before the final CRT. Thus the least-prime input sees only small moduli. -/
private theorem labelled_primes {A H m R : ℕ} (least : PolynomialLeastPrime A)
    (hR : H ≤ R) (hH : 0 < H) :
    ∃ q : Slot H m → ℕ, Function.Injective q ∧ ∀ x,
      (q x).Prime ∧ R < q x ∧ gap x ∣ q x + 1 ∧
      q x ≤ (4 * H * (R + H*m)) ^ A := by
  classical
  obtain ⟨T,hT,large,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (R + H*m) (by omega)
  let label (x : Slot H m) := R + 1 + (finProdFinEquiv x).val
  have label_lt (x : Slot H m) : label x < T := by
    have := (finProdFinEquiv x).isLt
    change R + 1 + (finProdFinEquiv x).val < T
    omega
  have find (x : Slot H m) : ∃ q : ℕ, q.Prime ∧ q % T = label x ∧
      gap x ∣ q+1 ∧ q ≤ (4 * H * (R+H*m)) ^ A := by
    have gx : 0 < gap x := Nat.succ_pos _
    have gxH : gap x ≤ H := x.1.isLt
    have below (b : ℕ) (hb : 0 < b) (hbt : b < T) : b.Coprime T :=
      (hT.coprime_iff_not_dvd.mpr (fun hd => hbt.not_ge (Nat.le_of_dvd hb hd))).symm
    let a := Nat.chineseRemainder (below (gap x) gx (by omega)) x.1.val (label x)
    have resCop : x.1.val.Coprime (gap x) := by simp [gap,Nat.coprime_self_add_right]
    have cop : a.val.Coprime (gap x*T) := Nat.coprime_mul_iff_right.mpr
      ⟨a.property.1.gcd_eq.trans resCop,
        a.property.2.gcd_eq.trans (below _ (by dsimp [label]; omega) (label_lt x))⟩
    obtain ⟨q,hq,con,size⟩ := least _ _ (Nat.mul_pos gx hT.pos) cop
    have ch := (Nat.ModEq.of_dvd (dvd_mul_right (gap x) T) con).trans a.property.1
    have ct := (Nat.ModEq.of_dvd (dvd_mul_left T (gap x)) con).trans a.property.2
    refine ⟨q,hq,Nat.mod_eq_of_modEq ct (label_lt x),?_,size.trans ?_⟩
    · exact Nat.modEq_zero_iff_dvd.mp ((ch.add_right 1).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (gap x))))
    · apply Nat.pow_le_pow_left
      calc
        2*(gap x*T) ≤ 2*(H*(2*(R+H*m))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul gxH upper)
        _ = _ := by ring
  choose q prime residue divides bound using find
  refine ⟨q,?_,fun x => ⟨prime x,?_,divides x,bound x⟩⟩
  · intro x y h
    have eq := (residue x).symm.trans ((congrArg (· % T) h).trans (residue y))
    apply finProdFinEquiv.injective
    apply Fin.ext
    exact Nat.add_left_cancel eq
  · have := Nat.mod_le (q x) T
    rw [residue] at this
    dsimp [label] at this
    omega

/-- The full CRT modulus is the base modulus times each separating prime once. -/
private theorem assemble {H m R M : ℕ} (hM : 0 < M) (hMR : M ≤ R) (hHR : H+1 ≤ R)
    (q : Slot H m → ℕ) (inj : Function.Injective q)
    (prime : ∀ x, (q x).Prime) (big : ∀ x, R < q x) :
    let B := M * (H+1).factorial
    let Q := ∏ x, q x
    ∃ a : ℕ, a.Coprime (B*Q) ∧ a ≡ 1 [MOD B] ∧
      ∀ x, a ≡ q x-gap x [MOD q x] := by
  classical
  dsimp only
  let B := M*(H+1).factorial
  let Q := ∏ x, q x
  have baseCop : B.Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x _
    apply Nat.Coprime.symm
    apply (prime x).coprime_iff_not_dvd.mpr
    intro hd
    rcases (prime x).dvd_mul.mp hd with d|d
    · exact (big x).not_ge ((Nat.le_of_dvd hM d).trans hMR)
    · exact (big x).not_ge (((prime x).dvd_factorial.mp d).trans hHR)
  let r (x : Slot H m) := q x-gap x
  let c := Nat.chineseRemainderOfFinset r q univ (fun i _ => (prime i).ne_zero)
    (fun i _ j _ hij => (Nat.coprime_primes (prime i) (prime j)).mpr (inj.ne hij))
  let a := Nat.chineseRemainder baseCop 1 c.val
  have mark (x : Slot H m) : a.val ≡ r x [MOD q x] :=
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem q (mem_univ x)) a.property.2).trans
      (c.property x (mem_univ x))
  refine ⟨a.val,Nat.coprime_mul_iff_right.mpr ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),
    Nat.coprime_prod_right_iff.mpr fun x _ => (mark x).gcd_eq.trans ?_⟩,
    a.property.1,mark⟩
  have low : gap x ≤ H := x.1.isLt
  have gx : 0 < gap x := Nat.succ_pos _
  have hi := big x
  exact ((prime x).coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (show 0 < r x by dsimp [r]; omega) hd
    dsimp [r] at this
    omega)).symm

/-- Read the row indexed by the gap off the single residue class. -/
private theorem forces {H m M a : ℕ} (q : Slot H m → ℕ)
    (inj : Function.Injective q) (prime : ∀ x, (q x).Prime)
    (big : ∀ x, H+1 < q x) (minus : ∀ x, gap x ∣ q x + 1)
    (base : a ≡ 1 [MOD M*(H+1).factorial])
    (mark : ∀ x, a ≡ q x-gap x [MOD q x]) :
    GoodProgression H m M (M*(H+1).factorial * ∏ x, q x) a := by
  classical
  intro p hp hpc
  have cls := (Nat.ModEq.of_dvd (dvd_mul_right (M*(H+1).factorial) _) hpc).trans base
  have fact := Nat.ModEq.of_dvd (dvd_mul_left (H+1).factorial M) cls
  refine ⟨Nat.ModEq.of_dvd (dvd_mul_right M _) cls,?_⟩
  intro k j hk hj hk4 hkH
  let h := k*j-1
  have hh : 3 ≤ h := by dsimp [h]; omega
  have hhH : h ≤ H := by dsimp [h]; omega
  have kb : k ≤ k*j := by simpa using Nat.mul_le_mul_left k hj
  have oneK := Nat.ModEq.of_dvd (Nat.dvd_factorial (show 0<k by omega) (kb.trans hkH)) fact
  have oneH := Nat.ModEq.of_dvd (Nat.dvd_factorial (show 0<h by omega) (show h≤H+1 by omega)) fact
  have rp : p%k=1 := Nat.mod_eq_of_modEq oneK (by omega)
  have edge : k*(p/k+j)=p+h := by
    have := Nat.mod_add_div p k
    rw [Nat.mul_add]
    dsimp [h]
    omega
  have hsmall : h<p := by
    by_contra! hn
    have key := Nat.ModEq.of_dvd (Nat.dvd_factorial hp.pos (show p≤H+1 by omega)) fact
    simp [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at key
  have cH : (p:ZMod h)=1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 h).mpr oneH
  let row : Fin H := ⟨h-1,by omega⟩
  let embed : Fin m ↪ ℕ := ⟨fun i => q (row,i),fun _ _ eq => congrArg Prod.snd (inj eq)⟩
  let S := univ.map embed
  have size : S.card = m := by simp [S]
  rw [←size]
  apply PrimePositionMarkedRun.marked_run_counts_of_shift S hp hk hh hsmall edge cH
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_map.mp hz
  let x : Slot H m := (row,i)
  have geq : gap x = h := by change h-1+1=h; omega
  have large := big x
  have qcon := (Nat.ModEq.of_dvd ((dvd_prod_of_mem q (mem_univ x)).trans
    (dvd_mul_left (∏ y, q y) (M*(H+1).factorial))) hpc).trans (mark x)
  change (q x).Prime ∧ h ∣ q x+1 ∧ (q x).Coprime k ∧ q x ∣ p+h
  refine ⟨prime x,geq ▸ minus x,(prime x).coprime_iff_not_dvd.mpr
    (fun hd => ((kb.trans hkH).trans_lt large).not_ge (Nat.le_of_dvd (by omega) hd)),?_⟩
  rw [geq] at qcon
  have sum := qcon.add_right h
  rw [Nat.sub_add_cancel (show h≤q x by omega)] at sum
  exact Nat.modEq_zero_iff_dvd.mp (sum.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

/-- An elementary polynomial base raised to a linear exponent suffices for
every external identity progression, simultaneously in all positions. -/
theorem quantitative_positive_runs {A : ℕ} (least : PolynomialLeastPrime A) :
    PowerControlledProgressions := by
  classical
  intro M hM
  let C := 8*(M+A+4)
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro H m hH hm
  let N := H*m
  let R := M+H+1
  let b := C*N
  have HN : H ≤ N := by simpa [N] using Nat.mul_le_mul_left H hm
  have npos : 0 < N := by omega
  have MR : M ≤ R := by dsimp [R]; omega
  have HR : H+1 ≤ R := by dsimp [R]; omega
  obtain ⟨q,inj,data⟩ := labelled_primes (m:=m) (R:=R) least (by omega : H≤R) (by omega)
  obtain ⟨a,cop,base,mark⟩ := assemble hM MR HR q inj (fun x => (data x).1)
    (fun x => (data x).2.1)
  refine ⟨_,a,Nat.mul_pos (Nat.mul_pos hM (Nat.factorial_pos _))
    (Finset.prod_pos fun x _ => (data x).1.pos),cop,?_,
    forces q inj (fun x => (data x).1) (fun x => HR.trans_lt (data x).2.1)
      (fun x => (data x).2.2.1) base mark⟩
  change M*(H+1).factorial*(∏ x, q x) ≤ b^b
  have scale : M ≤ M*N := by simpa using Nat.mul_le_mul_left M npos
  have bigN : 4*(R+N) ≤ b := by
    dsimp only [b,C,R]
    nlinarith
  have bpos : 1 ≤ b := by omega
  have factBound : (H+1).factorial ≤ b^(H+1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have small : 4*H*(R+N) ≤ b^2 := by
    calc
      4*H*(R+N) = H*(4*(R+N)) := by ring
      _ ≤ b*b := Nat.mul_le_mul (by omega) bigN
      _ = _ := by ring
  have qBound : ∏ x, q x ≤ (b^(2*A))^N := by
    have uniform (x) : q x ≤ b^(2*A) := ((data x).2.2.2.trans
      (Nat.pow_le_pow_left small A)).trans_eq (pow_mul b 2 A).symm
    simpa [Slot,N] using Finset.prod_le_pow_card univ q (b^(2*A)) (fun x _ => uniform x)
  calc
    M*(H+1).factorial*(∏ x, q x) ≤ b^1*b^(H+1)*(b^(2*A))^N :=
      Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) factBound) qBound
    _ = b^(1+(H+1)+(2*A)*N) := by rw [←pow_mul,←pow_add,←pow_add]
    _ ≤ b^b := by
      apply pow_le_pow_right' bpos
      dsimp only [b,C]
      nlinarith

#print axioms quantitative_positive_runs

end ErdosStraus.PrimePositionQuantitativeCRT
