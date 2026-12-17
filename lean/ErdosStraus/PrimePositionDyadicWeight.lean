import ErdosStraus.PrimePositionBiasBalance
import ErdosStraus.PrimeMultiplierLaw

namespace ErdosStraus.PrimePositionDyadicWeight

open Finset Filter PrimePositionCRTProduct PrimePositionResidueDensity PrimeDensityDiagonal
open PrimePositionThreePowerTower PrimePositionThreePowerDensity PrimePositionBiasBalance
open scoped Topology Classical

private theorem divisor_ratio {r x : ℕ} (prime : r.Prime) (hx : x≠0) :
    (2*x.factorization r+1)*((r*x)^2).divisors.card =
      (2*x.factorization r+3)*(x^2).divisors.card := by
  let a := x.factorization r
  let u := ordCompl[r] x
  have split : r^a*u=x := Nat.ordProj_mul_ordCompl_eq_self x r
  have cop : r.Coprime u := Nat.coprime_ordCompl prime hx
  have extract (b : ℕ) : ((r^b*u)^2).divisors.card=(2*b+1)*(u^2).divisors.card := by
    rw [mul_pow,←pow_mul,mul_comm b 2,((cop.pow_left (2*b)).pow_right 2).card_divisors_mul,
      Nat.divisors_prime_pow prime,card_map,card_range]
  have left := extract (a+1)
  rw [show r^(a+1)*u=r*x by rw [pow_succ' r a,mul_assoc,split]] at left
  have right := extract a
  rw [split] at right
  change (2*a+1)*_= (2*a+3)*_
  rw [left,right]
  ring

/-- Scaling the prescribed first denominator by a prime gives an exact
ratio of weighted counts on the nonsquare branch, for all numerators. -/
theorem prime_weight_ratio {r t k p x : ℕ} (prime : r.Prime) (hp : p.Prime) (hk : 2≤k)
    (large : gap t<p) (edge : r*k*x=p+gap t) (pc : p%3=2)
    (H : Marks t x) (H' : Marks t (r*x)) :
    (2*x.factorization r+1)*weightedCount k p (r*x) =
      (2*x.factorization r+3)*weightedCount (r*k) p x := by
  have hK : 2≤r*k := hk.trans (Nat.le_mul_of_pos_left k prime.pos)
  have edge' : k*(r*x)=p+gap t := by rw [←edge]; ring
  have gpos : 0<gap t := by unfold gap; positivity
  have hx : x≠0 := by intro z; simp [z] at edge; omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^t)
  rw [mul_left_comm (3^t),weighted_count_identity hp hk large edge' H' pc,
    mul_left_comm (3^t),weighted_count_identity hp hK large edge H pc]
  exact divisor_ratio prime hx

/-- The eligible nonsquare prime branch for the pair 4,8. -/
def branch (t p : ℕ) : Prop := p%3=2 ∧ 8∣p+gap t

/-- The observed weighted-count ratio is (2s+3)/(2s+1), with positive
denominator, independently of how the input prime was found. -/
def ratioEvent (t s p : ℕ) : Prop :=
  branch t p ∧ let x := (p+gap t)/8
    0<weightedCount 8 p x ∧
    (2*s+1)*weightedCount 4 p (2*x) = (2*s+3)*weightedCount 8 p x

private theorem injective_ratio {a b u v : ℕ} (bp : 0<b)
    (h : (2*u+1)*a=(2*u+3)*b) (h' : (2*v+1)*a=(2*v+3)*b) : u=v := by
  have eq : (2*v+1)*((2*u+3)*b)=(2*u+1)*((2*v+3)*b) := by rw [←h,←h']; ring
  rw [←mul_assoc,←mul_assoc] at eq
  have q := Nat.eq_of_mul_eq_mul_right bp eq
  nlinarith only [q]

private theorem valuation {p t x s : ℕ} (edge : 8*x=p+gap t) :
    Exact 2 (s+3) (gap t) p ↔ x.factorization 2=s := by
  have gp : 0<gap t := by unfold gap; positivity
  have xz : x≠0 := by intro z; simp [z] at edge; omega
  have hz : p+gap t≠0 := by omega
  have v : (p+gap t).factorization 2=3+x.factorization 2 := by
    rw [←edge,Nat.factorization_mul (by decide) xz,Finsupp.add_apply]
    congr 1
    rw [show (8:ℕ)=2^3 by decide,Nat.factorization_pow,Finsupp.smul_apply,
      smul_eq_mul,Nat.prime_two.factorization_self,mul_one]
  rw [Exact,Nat.prime_two.pow_dvd_iff_le_factorization hz,
    Nat.prime_two.pow_dvd_iff_le_factorization hz,v]
  omega

private theorem odd_gap (t : ℕ) : (gap t).Coprime 2 := by
  unfold gap
  exact (by decide : Nat.Coprime 3 2).pow_left _

private theorem residue_density (s t : ℕ) :
    Tendsto (primeShare (fun p => p%3=2 ∧ Exact 2 (s+3) (gap t) p)) atTop
      (𝓝 (1/((2:ℝ)^(s+4)))) := by
  have cls := exact_factor unrestricted Nat.prime_two (by decide : Nat.Coprime 2 1)
    (odd_gap t) (by omega : 0<s+3)
  have lim := cls 3 2 (by decide) (by decide) (by decide)
  simp only [true_and] at lim
  rw [show Nat.totient 3=2 by decide,Nat.cast_ofNat,div_div,
    show (2:ℝ)^(s+3)*2=2^(s+4) from (pow_succ ..).symm] at lim
  simpa only [Nat.ModEq,Nat.reduceMod,and_comm] using lim

/-- The distribution of the actual weighted-count ratio for 4/p and 8/p
has mass 2^(-s-4) at (2s+3)/(2s+1), among all primes. -/
theorem ratio_mass (t s : ℕ) :
    Tendsto (primeShare (ratioEvent t s)) atTop (𝓝 (1/(2:ℝ)^(s+4))) := by
  have gp : 0<gap t := by unfold gap; positivity
  have sparse := union_zero (PrimeMultiplierLaw.prefix_zero (gap t))
    (union_zero (missing_density_zero t (gap t) 4 gp) (missing_density_zero t (gap t) 8 gp))
  apply transfer (residue_density s t) sparse
  intro p hp clean
  obtain ⟨hl,rest⟩ := not_or.mp clean
  obtain ⟨m4,m8⟩ := not_or.mp rest
  have large : gap t<p := by omega
  let x := (p+gap t)/8
  have data (dv : 8∣p+gap t) (pc : p%3=2) :
      8*x=p+gap t ∧ 0<weightedCount 8 p x ∧
      (2*x.factorization 2+1)*weightedCount 4 p (2*x)=
        (2*x.factorization 2+3)*weightedCount 8 p x := by
    have e : 8*x=p+gap t := Nat.mul_div_cancel' dv
    have e' : 4*(2*x)=p+gap t := by omega
    have hx : x≠0 := by intro z; rw [z] at e; simp at e; omega
    have H8 := marks_of_witnesses (by decide : 0<8) gp e (Classical.not_not.mp m8)
    have H4 := marks_of_witnesses (by decide : 0<4) gp e' (Classical.not_not.mp m4)
    have positive := weighted_count_identity hp (by decide : 2≤8) large e H8 pc
    have posCard := card_pos.mpr (show (x^2).divisors.Nonempty from
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,pow_ne_zero _ hx⟩⟩)
    refine ⟨e,?_,prime_weight_ratio Nat.prime_two hp (by decide : 2≤4) large e pc H8 H4⟩
    by_contra! z
    rw [show weightedCount 8 p x=0 by omega,mul_zero] at positive
    omega
  constructor
  · rintro ⟨⟨pc,dv⟩,wp,ratio⟩
    obtain ⟨ed,_,actual⟩ := data dv pc
    exact ⟨pc,(valuation ed).mpr (injective_ratio wp actual ratio)⟩
  · rintro ⟨pc,ord⟩
    have dv : 8∣p+gap t := (pow_dvd_pow 2 (by omega : 3≤s+3)).trans ord.1
    obtain ⟨ed,wp,actual⟩ := data dv pc
    rw [(valuation ed).mp ord] at actual
    exact ⟨⟨pc,dv⟩,wp,actual⟩

/-- Conditional on the eligible branch, the weights of the successive
ratios 3, 5/3, 7/5, ... are 1/2, 1/4, 1/8, ... . -/
theorem conditional_geometric_mass (t s : ℕ) :
    Tendsto (relative (ratioEvent t s) (branch t)) atTop (𝓝 (1/(2:ℝ)^(s+1))) := by
  have cls := divisible unrestricted Nat.prime_two (by decide : Nat.Coprime 2 1) (odd_gap t) 3
  have lim := cls 3 2 (by decide) (by decide) (by decide)
  have branchLim : Tendsto (primeShare (branch t)) atTop (𝓝 (1/8)) := by
    simpa only [branch,Nat.ModEq,Nat.reduceMod,true_and,and_comm,
      show 2^3=8 by decide,show Nat.totient 8=4 by decide,show Nat.totient 3=2 by decide,
      Nat.cast_ofNat,show (1:ℝ)/4/2=1/8 by norm_num] using lim
  have law := relative_limit (by norm_num : (1:ℝ)/8≠0) (ratio_mass t s) branchLim
  simpa only [show (1/(2:ℝ)^(s+4))/(1/8)=1/2^(s+1) by rw [show s+4=s+1+3 by omega,pow_add]; ring] using law

#print axioms prime_weight_ratio
#print axioms ratio_mass
#print axioms conditional_geometric_mass

end ErdosStraus.PrimePositionDyadicWeight
