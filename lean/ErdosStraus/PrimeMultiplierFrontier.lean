import ErdosStraus.BinaryCompletionCount
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Factorial

namespace ErdosStraus.PrimeMultiplierFrontier

/-- Exactly three positive unit fractions with prescribed denominator pj.
The remaining two denominators need not be distinct. -/
def AtMultiplier (k p j : ℕ) : Prop :=
  ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (k:ℚ)/p = 1/(p*j:ℕ) + 1/y + 1/z

private theorem split {k p j y z : ℕ} (hgap : 0<k*j) (hp : 0<p) (hj : 0<j) :
    ((k:ℚ)/p = 1/(p*j:ℕ) + 1/y + 1/z) ↔
      ((k*j-1:ℕ):ℚ)/(p*j:ℕ) = 1/y + 1/z := by
  have hp' : (p:ℚ)≠0 := by positivity
  have hj' : (j:ℚ)≠0 := by positivity
  have e : (k:ℚ)/p = 1/(p*j:ℕ) + ((k*j-1:ℕ):ℚ)/(p*j:ℕ) := by
    rw [Nat.cast_sub hgap,Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
    field_simp; ring
  rw [e,add_assoc,add_left_cancel_iff]

private theorem gap_coprime {k j : ℕ} (hpos : 0<k*j) : j.Coprime (k*j-1) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  simpa [Nat.sub_sub_self hpos] using Nat.dvd_sub
    ((Nat.gcd_dvd_left j (k*j-1)).trans (dvd_mul_left j k))
    (Nat.gcd_dvd_right j (k*j-1))

private theorem no_both {k p j y z : ℕ} (hk : 4≤k) (hp : 0<p) (hj : 0<j)
    (hy : 0<y) (hz : 0<z) (eq : (k:ℚ)/p = 1/(p*j:ℕ) + 1/y + 1/z) :
    ¬ (p∣y ∧ p∣z) := by
  rintro ⟨dy,dz⟩
  have jp : p≤p*j := by simpa using Nat.mul_le_mul_left p (show 1≤j by omega)
  have yp := Nat.le_of_dvd hy dy
  have zp := Nat.le_of_dvd hz dz
  have P : (0:ℚ)<p := by positivity
  have one {u : ℕ} (h : p≤u) : (1:ℚ)/u ≤ 1/p :=
    one_div_le_one_div_of_le P (by exact_mod_cast h)
  have limit := add_le_add (add_le_add (one jp) (one yp)) (one zp)
  rw [←eq] at limit
  have lim : (k:ℚ)/p ≤ 3/p := limit.trans_eq (by ring)
  have := (div_le_div_iff_of_pos_right P).mp lim
  exact (show ¬ (k:ℚ) ≤ 3 by exact_mod_cast (show ¬ k≤3 by omega)) this

/-- A test on divisors of j² only. No search over the prime input p is
needed to determine the successful residue classes for a fixed pair k,j. -/
theorem coprime_gap_iff {k p j : ℕ} (hk : 4≤k) (hp : p.Prime) (hj : 0<j)
    (pg : p.Coprime (k*j-1)) : AtMultiplier k p j ↔
      ∃ d : ℕ, d∣j^2 ∧ k*j-1∣p*j+d := by
  let g := k*j-1
  have prod : 0<k*j := Nat.mul_pos (by omega) hj
  have big : j≤k*j := by simpa using Nat.mul_le_mul_right j (show 1≤k by omega)
  have big' : k≤k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  have gp : 0<g := by dsimp [g]; omega
  have cop := pg.mul_left (gap_coprime prod)
  have pn := Nat.mul_pos hp.pos hj
  have find {y z : ℕ} (hy : 0<y) (hz : 0<z)
      (he : (g:ℚ)/(p*j:ℕ)=1/y+1/z) (nd : ¬p∣y) :
      ∃ d : ℕ, d∣j^2 ∧ g∣p*j+d := by
    let sol : BinaryCompletions g (p*j) := ⟨(y,z),hy,hz,he⟩
    let d := g*y-p*j
    have mem := (binaryCompletionEquiv gp pn cop sol).property
    change d ∈ binaryCompletionDivisors g (p*j) at mem
    obtain ⟨hd,hm⟩ := Finset.mem_filter.mp mem
    have dvd := Nat.dvd_of_mem_divisors hd
    have dp : 0<d := Nat.pos_of_dvd_of_pos dvd (pow_pos pn _)
    have ed : p*j+d=g*y := by dsimp [d] at dp ⊢; omega
    have cop' : p.Coprime d := hp.coprime_iff_not_dvd.mpr fun bad => by
      have a := dvd_add (dvd_mul_right p j) bad
      rw [ed] at a
      exact (hp.dvd_mul.mp a).elim (hp.coprime_iff_not_dvd.mp pg) nd
    rw [mul_pow] at dvd
    exact ⟨d,(cop'.symm.pow_right 2).dvd_of_dvd_mul_left dvd,by simpa [add_comm] using hm⟩
  constructor
  · rintro ⟨y,z,hy,hz,eq⟩
    have rem := (split prod hp.pos hj).mp eq
    by_cases py : p∣y
    · exact find hz hy (by simpa [add_comm] using rem) (fun pz => no_both hk hp.pos hj hy hz eq ⟨py,pz⟩)
    · exact find hy hz rem py
  · rintro ⟨d,hd,hg⟩
    have mem : d∈binaryCompletionDivisors g (p*j) := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_,(pow_pos pn 2).ne'⟩,by simpa [add_comm] using hg⟩
      exact hd.trans (pow_dvd_pow_of_dvd (dvd_mul_left j p) 2)
    obtain ⟨⟨y,z⟩,hy,hz,he⟩ := (binaryCompletionEquiv gp pn cop).symm ⟨d,mem⟩
    exact ⟨y,z,hy,hz,(split prod hp.pos hj).mpr he⟩

/-- When the gap is smaller than p its coprimality is automatic. -/
theorem atMultiplier_iff {k p j : ℕ} (hk : 4≤k) (hp : p.Prime) (hj : 0<j)
    (hsmall : k*j-1<p) : AtMultiplier k p j ↔
      ∃ d : ℕ, d∣j^2 ∧ k*j-1∣p*j+d := by
  have big : 4≤k*j := hk.trans (by simpa using Nat.mul_le_mul_left k (show 1≤j by omega))
  exact coprime_gap_iff hk hp hj (hp.coprime_iff_not_dvd.mpr fun d =>
    hsmall.not_ge (Nat.le_of_dvd (by omega) d))

/-- When p divides the gap, cancelling p gives a different divisor test,
again involving only divisors of j squared. Together the tests cover every j. -/
theorem divisible_gap_iff {k p j : ℕ} (hk : 4≤k) (hp : p.Prime) (hj : 0<j)
    (div : p∣k*j-1) : AtMultiplier k p j ↔
      ∃ d : ℕ, d∣j^2 ∧ (k*j-1)/p∣j+d := by
  let g := k*j-1
  have big : 4≤k*j := hk.trans (by simpa using Nat.mul_le_mul_left k (show 1≤j by omega))
  have gp : 0<g := by dsimp [g]; omega
  have prod : p*(g/p)=g := Nat.mul_div_cancel' div
  have cp : 0<g/p := Nat.div_pos (Nat.le_of_dvd gp div) hp.pos
  have cop : j.Coprime (g/p) := (gap_coprime (by omega : 0<k*j)).coprime_dvd_right
    ⟨p,by simpa [Nat.mul_comm] using prod.symm⟩
  have cancel : (g:ℚ)/(p*j:ℕ) = ((g/p:ℕ):ℚ)/j := by
    have eqp : (p:ℚ)*(g/p:ℕ) = g := by exact_mod_cast prod
    rw [←eqp,Nat.cast_mul]
    have hp' : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    field_simp
  constructor
  · rintro ⟨y,z,hy,hz,eq⟩
    have rem := (split (by omega : 0<k*j) hp.pos hj).mp eq
    rw [show ((k*j-1:ℕ):ℚ)/(p*j:ℕ) = ((g/p:ℕ):ℚ)/j from cancel] at rem
    obtain ⟨d,hd⟩ := binaryCompletionEquiv cp hj cop ⟨(y,z),hy,hz,rem⟩
    obtain ⟨dvd,con⟩ := Finset.mem_filter.mp hd
    exact ⟨d,Nat.dvd_of_mem_divisors dvd,by simpa [add_comm] using con⟩
  · rintro ⟨d,hd,con⟩
    have mem : d∈binaryCompletionDivisors (g/p) j := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,pow_ne_zero _ hj.ne'⟩,by simpa [g,add_comm] using con⟩
    obtain ⟨⟨y,z⟩,hy,hz,eq⟩ := (binaryCompletionEquiv cp hj cop).symm ⟨d,mem⟩
    exact ⟨y,z,hy,hz,(split (by omega : 0<k*j) hp.pos hj).mpr (cancel.trans eq)⟩

/-- Identity residues rule out every decomposition containing pj. -/
theorem identity_excludes {k p j : ℕ} (hk : 4≤k) (hp : p.Prime) (hj : 0<j)
    (hsmall : k*j-1<p) (cls : p ≡ 1 [MOD k*j-1]) : ¬AtMultiplier k p j := by
  intro sol
  obtain ⟨d,hd,hm⟩ := (atMultiplier_iff hk hp hj hsmall).mp sol
  rw [pow_two] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨v,eq⟩ := hc
  have cj : c∣j := ⟨v,eq⟩
  have vj : v∣j := ⟨c,by simpa [mul_comm] using eq⟩
  have bp := Nat.pos_of_dvd_of_pos hb hj
  have vp := Nat.pos_of_dvd_of_pos vj hj
  have cong := (cls.mul_right j).add_right (b*c)
  simp only [one_mul] at cong
  have dvd := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hm))
  have rewrite_sum : j+b*c=c*(v+b) := by nth_rw 1 [eq]; ring
  rw [rewrite_sum] at dvd
  have cancel := ((gap_coprime (Nat.mul_pos (by omega : 0<k) hj)).symm.coprime_dvd_right cj).dvd_of_dvd_mul_left dvd
  have le := Nat.le_of_dvd (show 0<v+b by omega) cancel
  have lim := Nat.mul_le_mul_right j hk
  have := Nat.le_of_dvd hj hb
  have := Nat.le_of_dvd hj vj
  omega

/-- A divisor ratio of j suffices. This form makes the successful prime
residues accessible without selecting either trailing denominator. -/
theorem atMultiplier_of_divisor_ratio {k p j a b : ℕ} (hk : 4≤k) (hp : p.Prime) (hj : 0<j)
    (hsmall : k*j-1<p) (ha : a∣j) (hb : b∣j) (test : k*j-1∣b*p+a) : AtMultiplier k p j := by
  obtain ⟨v,eq⟩ := hb
  have hv : v∣j := ⟨b,by simpa [mul_comm] using eq⟩
  apply (atMultiplier_iff hk hp hj hsmall).mpr
  refine ⟨v*a,by simpa [pow_two] using Nat.mul_dvd_mul hv ha,?_⟩
  have id : p*j+v*a=v*(b*p+a) := by rw [eq]; ring
  exact id ▸ dvd_mul_of_dvd_right test v

theorem atMultiplier_egyptian {k p j : ℕ} (hp : 0<p) (hj : 0<j) (s : AtMultiplier k p j) :
    Egyptian k p 3 := by
  obtain ⟨y,z,hy,hz,he⟩ := s
  exact ⟨[p*j,y,z],rfl,by simp [hp,hj,hy,hz],by simpa [add_assoc] using he⟩

#print axioms coprime_gap_iff
#print axioms divisible_gap_iff
#print axioms atMultiplier_iff
#print axioms identity_excludes
#print axioms atMultiplier_of_divisor_ratio
#print axioms atMultiplier_egyptian

end ErdosStraus.PrimeMultiplierFrontier
