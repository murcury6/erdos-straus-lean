import ErdosStraus.PrimeMultiplierFrontier
import ErdosStraus.PrimePositionWindowModulus

namespace ErdosStraus.PrimeMultiplierFrontier

/-- The common modulus for the edge q+1. -/
def triangleModulus (M q : ℕ) : ℕ := M * PrimePositionWindowModulus.modulus q * q

/-- The entire search through kj≤q+1 is decided on one reduced progression
of prime denominators: its only successful pairs lie on the outer edge. -/
theorem triangle_progression {M q : ℕ} (hM : 0<M) (hq : q.Prime) (hMq : M<q) :
    let D := triangleModulus M q
    ∃ a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD D] →
      q<p ∧ p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 4≤k → 0<j → k*j≤q+1 →
        (AtMultiplier k p j ↔ k*j=q+1) := by
  let E := M * PrimePositionWindowModulus.modulus q
  have ep : 0<E := Nat.mul_pos hM (PrimePositionWindowModulus.modulus_pos _)
  have cop : E.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    rcases hq.dvd_mul.mp d with bad|bad
    · exact hMq.not_ge (Nat.le_of_dvd hM bad)
    · obtain ⟨t,ht,htd⟩ := (hq.prime.dvd_finset_prod_iff PrimePositionWindowModulus.step).mp bad
      have tlt := Finset.mem_range.mp ht
      by_cases h : IsPrimePow t
      · simp only [PrimePositionWindowModulus.step,if_pos h] at htd
        exact tlt.not_ge ((Nat.le_of_dvd (Nat.minFac_pos _) htd).trans (Nat.minFac_le h.pos))
      · simp [PrimePositionWindowModulus.step,h,hq.not_dvd_one] at htd)).symm
  let a := Nat.chineseRemainder cop 1 (q-1)
  have q2 := hq.one_lt
  have residue : (q-1).Coprime q := (hq.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (show 0<q-1 by omega) d
    omega)).symm
  refine ⟨a.val,Nat.mul_pos ep hq.pos,Nat.coprime_mul_iff_right.mpr
    ⟨a.property.1.gcd_eq.trans (Nat.coprime_one_left _),a.property.2.gcd_eq.trans residue⟩,?_⟩
  intro p hp pc
  have early := (Nat.ModEq.of_dvd (dvd_mul_right E q) pc).trans a.property.1
  have last := (Nat.ModEq.of_dvd (dvd_mul_left q E) pc).trans a.property.2
  have hlarge : q<p := by
    by_contra! small
    rcases small.lt_or_eq with lt|rfl
    · have div := PrimePositionWindowModulus.dvd_modulus hp.pos lt
      have eq := Nat.ModEq.of_dvd (div.trans (dvd_mul_left _ M)) early
      simp [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] at eq
    · change p%p=(p-1)%p at last
      rw [Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at last
      omega
  refine ⟨hlarge,Nat.ModEq.of_dvd (dvd_mul_right M _) early,?_⟩
  intro k j hk hj hmax
  have kpos : k≤k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  by_cases edge : k*j=q+1
  · simp only [edge,iff_true]
    have qs : k*j-1=q := by omega
    have qd : q∣p+1 := Nat.modEq_zero_iff_dvd.mp ((last.add_right 1).trans (by
      change (q-1+1)%q=0%q
      rw [Nat.sub_add_cancel (by omega : 1≤q)]
      simp))
    apply atMultiplier_of_divisor_ratio hk hp hj (by omega) (one_dvd j) (one_dvd j)
    simpa [qs] using qd
  · simp only [edge,iff_false]
    apply identity_excludes hk hp hj (by omega)
    have d := PrimePositionWindowModulus.dvd_modulus (show 0<k*j-1 by omega) (show k*j-1<q by omega)
    exact Nat.ModEq.of_dvd (d.trans (dvd_mul_left _ M)) early

/-- For any fixed finite range of numerators and any desired search depth,
there are unbounded primes q with arbitrarily large primes p≡1 modulo M
at which each k has exact least multiplier (q+1)/k. Thus actual solvability
and arbitrarily long failure of bounded multiplier searches coexist. -/
theorem simultaneous_exact_minima (K B M : ℕ) (hM : 0<M) :
    ∀ Q : ℕ, ∃ q : ℕ, Q<q ∧ q.Prime ∧ ∀ P : ℕ, ∃ p : ℕ,
      P<p ∧ p.Prime ∧ p ≡ 1 [MOD M] ∧ ∀ k : ℕ, 4≤k → k≤K →
        ∃ j : ℕ, B<j ∧ k*j=q+1 ∧ AtMultiplier k p j ∧
          (∀ i : ℕ, 0 < i → i < j → ¬AtMultiplier k p i) ∧ Egyptian k p 3 := by
  intro Q
  let F := K.factorial
  letI : NeZero F := ⟨(Nat.factorial_pos _).ne'⟩
  obtain ⟨q,hqbig,hq,hqres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((isUnit_one (M:=ZMod F)).neg) (max Q (max M (K*B)))
  have Qlt := (le_max_left ..).trans_lt hqbig
  have Mlt := (le_max_left M (K*B)).trans_lt ((le_max_right ..).trans_lt hqbig)
  have KBlt := (le_max_right M (K*B)).trans_lt ((le_max_right ..).trans_lt hqbig)
  have fd : F∣q+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [hqres]; simp)
  let D := triangleModulus M q
  obtain ⟨a,hD,ha,tri⟩ := triangle_progression hM hq Mlt
  letI : NeZero D := ⟨hD.ne'⟩
  refine ⟨q,Qlt,hq,?_⟩
  intro P
  obtain ⟨p,pbig,hp,pres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime (a:ℕ) D).mpr ha) (max P q)
  obtain ⟨_,base,run⟩ := tri p hp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp pres)
  refine ⟨p,(le_max_left ..).trans_lt pbig,hp,base,?_⟩
  intro k hk hK
  obtain ⟨j,eq⟩ := (Nat.dvd_factorial (show 0<k by omega) hK).trans fd
  have high : B<j := by
    by_contra! small
    have := Nat.mul_le_mul hK small
    omega
  have yes := (run k j hk (by omega) eq.ge).mpr eq.symm
  refine ⟨j,high,eq.symm,yes,?_,atMultiplier_egyptian hp.pos (by omega) yes⟩
  intro i hi hsmall has
  have lt := Nat.mul_lt_mul_of_pos_left hsmall (show 0<k by omega)
  exact (show k*i≠q+1 by omega) ((run k i hk hi (by omega)).mp has)

#print axioms triangle_progression
#print axioms simultaneous_exact_minima

end ErdosStraus.PrimeMultiplierFrontier
