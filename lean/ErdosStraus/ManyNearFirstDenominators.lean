import ErdosStraus.PrimePositionCompositeRun
import ErdosStraus.PrimeFactorClassDensity
import ErdosStraus.ScaledPrimeRunWitness
import ErdosStraus.PrimePositionScaleCounts

namespace ErdosStraus.ManyNearFirstDenominators

open Finset QuadraticDensity ScaledPrimeRunWitness PrimePositionCounts

/-- These counts use divisibility of the two trailing denominators by n.
The first denominator can share factors with n. -/
structure ScaledWindowEntry (k j n p T R : ℕ) : Prop where
  lower : n < k*(n/p*(p/k+j))
  upper : R*(k*(n/p*(p/k+j))) < (R+1)*n
  offset : k*(n/p*(p/k+j)) = n+(n/p)*(k*j-1)
  prime_ratio : typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j)
  both_invariant : typeIICount k n (n/p*(p/k+j)) = typeIICount k p (p/k+j)
  one_lower : 2*typeIICount k n (n/p*(p/k+j)) ≤ typeICount k n (n/p*(p/k+j))
  both_many : T ≤ typeIICount k n (n/p*(p/k+j))
  completions : ManyStrictFirst k n (n/p*(p/k+j)) T

private theorem enough (T : ℕ) : 4*(T:ℤ) ≤ (3:ℤ)^(2*(T+1)) - (-1:ℤ)^(2*(T+1)) := by
  rw [pow_mul,pow_mul]
  norm_num
  induction T with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.cast_succ,pow_succ] at ih ⊢
    nlinarith [show (0:ℤ) ≤ 9^n by positivity]

private theorem near {n p k j H R : ℕ} (hn : 0<n) (hd : p∣n) (hk : 2≤k)
    (hj : 0<j) (hkj : k*j≤H+1) (hb : R*(H+1)<p) :
    n < k*(n/p*(p/k+j)) ∧ R*(k*(n/p*(p/k+j))) < (R+1)*n := by
  let d := n/p
  have eq : d*p = n := Nat.div_mul_cancel hd
  have dpos : 0<d := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
  have rem := Nat.mod_lt p (by omega : 0<k)
  have basic := Nat.mod_add_div p k
  have kj : k ≤ k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  let g := k*j-p%k
  have gp : 0<g := by dsimp [g]; omega
  have len : R*g < p := (Nat.mul_le_mul_left R
      ((Nat.sub_le _ _).trans hkj)).trans_lt hb
  have edge : k*(p/k+j) = p+g := by rw [Nat.mul_add]; dsimp [g]; omega
  have scaled : k*(n/p*(p/k+j)) = n+d*g := by
    calc
      _ = d*(k*(p/k+j)) := by dsimp [d]; ring
      _ = n+d*g := by rw [edge,mul_add,eq]
  rw [scaled]
  have hlt : R*(d*g)<n := by
    simpa [mul_left_comm,eq] using Nat.mul_lt_mul_of_pos_left len dpos
  constructor
  · exact Nat.lt_add_of_pos_right (Nat.mul_pos dpos gp)
  · rw [mul_add,add_mul,one_mul]
    omega

/-- A common set of L prime divisors of almost every input supplies the
entire triangle of first denominators, each with T strict completions.
The relative distance of each first denominator from n/k is less than 1/R. -/
theorem common_prime_windows (A M H L T R : ℕ) (hA : 0<A) (hM : 0<M) (hT : 0<T) :
    DensityOne (fun t =>
      let n := A+M*t
      ∃ S : Finset ℕ, S.card=L ∧ ∀ p∈S, p.Prime ∧ p∣n ∧ 2*(H+1)<p ∧
        ∀ k j : ℕ, 2≤k → 0<j → 4≤k*j → k*j≤H+1 →
          ScaledWindowEntry k j n p T R) := by
  obtain ⟨hD,a,ha,marks⟩ := PrimePositionCompositeRun.explicit_modulus_run H (2*(T+1))
    (H+1).factorial (Nat.factorial_pos _)
  let B := max (2*(H+1)) (R*(H+1))
  have base := PrimeFactorClassDensity.many_prime_divisors_in_progression hD ha B L A M hM
  intro ε hε
  apply (base ε hε).mono
  intro t ht
  obtain ⟨S,card,hS⟩ := ht
  refine ⟨S,card,?_⟩
  intro p hp
  obtain ⟨pr,res,big,div⟩ := hS p hp
  have first := (le_max_left _ _).trans_lt big
  have last := (le_max_right _ _).trans_lt big
  refine ⟨pr,div,first,?_⟩
  intro k j hk hj hmin hmax
  have hn : 0<A+M*t := by omega
  obtain ⟨cls,window⟩ := marks p pr res
  obtain ⟨ratio,bound⟩ := window k j hk hj hmin hmax
  have count : T ≤ typeIICount k p (p/k+j) := by
    have := (enough T).trans bound
    omega
  obtain ⟨lo,hi⟩ := near hn div hk hj hmax last
  let n := A+M*t
  have back : n/p*p=n := Nat.div_mul_cancel div
  have dpos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn div) pr.pos
  have both := PrimePositionScaleCounts.typeII_scale (k:=k) (p:=p) (x:=p/k+j) dpos
  have one := PrimePositionScaleCounts.typeI_le_scale (k:=k) (p:=p) (x:=p/k+j) dpos
  rw [back] at both one
  have kl : k≤H+1 := (show k≤k*j by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)).trans hmax
  have r1 := Nat.mod_eq_of_modEq (Nat.ModEq.of_dvd (Nat.dvd_factorial (by omega : 0<k) kl) cls)
      (show 1<k by omega)
  have edge : k*(p/k+j) = p+(k*j-1) := by
    have := Nat.mod_add_div p k
    rw [mul_add]
    omega
  have off : k*(n/p*(p/k+j)) = n+(n/p)*(k*j-1) := by
    calc
      _ = n/p*(k*(p/k+j)) := by ring
      _ = _ := by rw [edge,mul_add,back]
  exact ⟨lo,hi,off,ratio,both,by rw [both,←ratio]; exact one,count.trans_eq both.symm,
    many_scaled_of_typeII hn div (Nat.add_pos_right (p/k) hj) hT count⟩

/-- The two independent multiplicities are the number of distinct first
denominators and the number of different completions at each of them. -/
theorem many_near_firsts_in_progression (A M K L T R : ℕ) (hA : 0<A)
    (hM : 0<M) (hT : 0<T) :
    DensityOne (fun t =>
      let n := A+M*t
      ∀ k : ℕ, 2≤k → k≤K → ∃ U : Finset ℕ, U.card=L ∧ ∀ x∈U,
        n<k*x ∧ R*(k*x)<(R+1)*n ∧ ManyStrictFirst k n x T) := by
  classical
  let H := 2*K
  have base := common_prime_windows A M H L T R hA hM hT
  intro ε hε
  apply (base ε hε).mono
  intro t ht
  dsimp only
  intro k hk hK
  let n := A+M*t
  have hn : 0<n := by dsimp [n]; omega
  have kj : k*2≤H+1 := by dsimp [H]; omega
  obtain ⟨S,card,hS⟩ := ht
  let f (p : ℕ) := n/p*(p/k+2)
  refine ⟨S.image f,?_,?_⟩
  · rw [card_image_of_injOn,card]
    intro p hp q hq eq
    obtain ⟨pp,pd,pbig,_⟩ := hS p hp
    obtain ⟨qp,qd,_,_⟩ := hS q hq
    obtain ⟨xp,xlt⟩ := position_bounds hk (by decide : 0<2) kj pbig
    exact scaled_first_prime_unique hn pp qp pd qd xp xlt eq
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have entry := (hS p hp).2.2.2 k 2 hk (by decide) (by omega) kj
    exact ⟨entry.lower,entry.upper,entry.completions⟩

/-- The same density-one set of inputs meets both exact-length handoff
targets as well as the three-term Erdős-Straus assertion. -/
theorem handoff_in_progressions (A M : ℕ) (hA : 0<A) (hM : 0<M) :
    DensityOne (fun t => Egyptian 4 (A+M*t) 3 ∧ Egyptian 5 (A+M*t) 4 ∧
      Egyptian 6 (A+M*t) 5) := by
  have base := many_near_firsts_in_progression A M 5 1 1 1 hA hM (by decide)
  intro ε hε
  apply (base ε hε).mono
  intro t ht
  have three (k : ℕ) (hk : 2≤k) (hk' : k≤5) : Egyptian k (A+M*t) 3 := by
    obtain ⟨U,sz,hU⟩ := ht k hk hk'
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<U.card by omega)
    exact ((hU x hx).2.2.strictFirst (by decide)).egyptian
  have five := egyptian_split (by decide : 0<3) (three 5 (by decide) le_rfl)
  exact ⟨three 4 (by decide) (by decide),five,egyptian_add_one (by omega) five⟩

#print axioms common_prime_windows
#print axioms many_near_firsts_in_progression
#print axioms handoff_in_progressions

end ErdosStraus.ManyNearFirstDenominators
