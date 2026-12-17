import ErdosStraus.ConstructionDistinct
import ErdosStraus.UnboundedRatios

namespace ErdosStraus

/-- A whole reduced arithmetic progression inside 1 mod M has arbitrarily
prescribed multiplicity and ratio complexity. J and H are chosen before
the progression, and the height conclusion concerns every possible list. -/
theorem progression_many_expansions_large_ratios (M J H : ℕ) (hM : 0<M) :
    ∃ a m : ℕ, 0<a ∧ 0<m ∧ a.Coprime m ∧ ∀ t : ℕ,
      let n := a+m*t
      M ∣ n-1 ∧ HasDistinctExpansions 5 n 4 J ∧ HasDistinctExpansions 6 n 5 J ∧
        RequiresLargeRatio 5 n 4 H ∧ RequiresLargeRatio 6 n 5 H := by
  let C := 30*H.factorial*M
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨a,m,ha,hm,hcop,hfamily⟩ := progression_many_construction_divisors C J hC
  refine ⟨a,m,ha,hm,hcop,?_⟩
  intro t
  let n := a+m*t
  have hn : 0<n := by dsimp [n]; omega
  obtain ⟨hdiv,hfive,r,hinj,hr⟩ := hfamily t
  have hclass : n ≡ 1 [MOD C] := ((Nat.modEq_iff_dvd' hn).mpr hdiv).symm
  have hV : 5*((4*n+1)/5)=4*n+1 := by change n%5=1 at hfive; omega
  obtain ⟨five,six⟩ := distinct_expansions_of_construction_divisors hn hV r hinj hr
  have hd5 : 5*H.factorial ∣ C := ⟨6*M, by dsimp [C]; ring⟩
  have hd6 : 6*H.factorial ∣ C := ⟨5*M, by dsimp [C]; ring⟩
  exact ⟨(show M∣C from dvd_mul_left _ _).trans hdiv, five, six,
    requiresLargeRatio_of_congruence hn (by decide) (by decide) (hclass.of_dvd hd5),
    requiresLargeRatio_of_congruence hn (by decide) (by decide) (hclass.of_dvd hd6)⟩

/-- The same primes exhibit both unbounded multiplicity and unavoidable
height, after stripping one factor of p from every denominator it divides. -/
theorem primes_many_expansions_large_ratios (M J H N : ℕ) (hM : 0<M) :
    ∃ p > N, p.Prime ∧ M ∣ p-1 ∧ HasDistinctExpansions 5 p 4 J ∧
      HasDistinctExpansions 6 p 5 J ∧ RequiresLargeRatio 5 p 4 H ∧ RequiresLargeRatio 6 p 5 H := by
  obtain ⟨a,m,ha,hm,hcop,hall⟩ := progression_many_expansions_large_ratios M J H hM
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a m).mpr hcop) (max a N)
  have hap : a ≤ p := (le_max_left a N).trans hp.le
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hap).mp ((ZMod.natCast_eq_natCast_iff ..).mp hmod.symm)
  have heq : a+m*t=p := by omega
  exact ⟨p,(le_max_right a N).trans_lt hp,hpr,heq ▸ hall t⟩

end ErdosStraus
