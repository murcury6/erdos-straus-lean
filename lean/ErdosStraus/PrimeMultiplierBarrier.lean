import ErdosStraus.PrimeMultiplierResidues
import ErdosStraus.PrimeMultiplierResidual

namespace ErdosStraus.PrimeMultiplierResidual

open PrimeMultiplierFrontier

/-- Even allowing every gap s*q with prime q and arbitrary cofactor s through
R, the search has no uniform factor-L guarantee. These are solvable residual
primes, with an explicit certificate at the omitted minimum. -/
theorem bounded_cofactor_barrier {L : ℕ} (hl : 0 < L) (R B : ℕ) :
    ∃ j : ℕ, B < j ∧ ∀ P : ℕ, ∃ p : ℕ, P < p ∧ p % 840 = 1 ∧
      Residual (fun _ => B) p ∧ Egyptian 4 p 3 ∧ Certificate p j ∧
      ∀ i : ℕ, 0 < i → i ≤ L*j → AtMultiplier 4 p i →
        i = j ∧ ∀ s q : ℕ, s ≤ R → q.Prime → 4*i-1 ≠ s*q := by
  let W := 4*R+3
  have wp : 0 < W := by dsimp [W]; omega
  obtain ⟨j,big,cls,primes⟩ := isolated_four wp hl (R+1) (B+R*W+1)
  have wdiv : W ∣ 4*j-1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 4*j)]
    apply (cls.mul_left 4).trans
    rw [show 4*(R+1) = W+1 by dsimp [W]; omega]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl W)).add_right 1
  refine ⟨j,by omega,?_⟩
  intro P
  obtain ⟨p,high,hp,base,sol,unique⟩ := primes P
  have large := Nat.le_mul_of_pos_left j hl
  have good := (unique j (by omega) large).mpr rfl
  have least (i : ℕ) (hi : 0 < i) (hit : AtMultiplier 4 p i) : j ≤ i := by
    by_contra! lt
    exact lt.ne ((unique i hi (lt.le.trans large)).mp hit)
  refine ⟨p,high,base,residual_of_one hp base ?_,sol,
    least_certificate hp (by omega) (by omega) good least,?_⟩
  · intro i hi le hit
    have := least i hi hit
    omega
  · intro i hi le hit
    have eq := (unique i hi le).mp hit
    subst i
    refine ⟨rfl,?_⟩
    intro s q small hq gap
    have qw : W < q := by
      by_contra! h
      have := Nat.mul_le_mul small h
      omega
    have co : W.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun d => qw.not_ge (Nat.le_of_dvd wp d))).symm
    have ws : W ∣ s := co.dvd_of_dvd_mul_right (gap ▸ wdiv)
    have sp : 0 < s := by
      by_contra! no
      rw [show s = 0 by omega,zero_mul] at gap
      omega
    have := Nat.le_of_dvd sp ws
    dsimp [W] at this
    omega

#print axioms bounded_cofactor_barrier

/-- Exhausting the small branch leaves precisely the reduced divisor
branch on residual primes. The assertion of universal existence is open. -/
theorem universal_iff_far :
    (∀ n : ℕ, 2 ≤ n → Egyptian 4 n 3) ↔
      ∀ p : ℕ, p.Prime → p % 840 ∈ [1,121,169,289,361,529] →
        (∀ j : ℕ, 0 < j → 6*j ≤ p+3 → ∀ d : ℕ, d ∣ j^2 → ¬4*j-1 ∣ p*j+d) →
          ∃ j : ℕ, 3*p+1 ≤ 4*j ∧ p ∣ 4*j-1 ∧
            ∃ d : ℕ, d ∣ j^2 ∧ (4*j-1)/p ∣ j+d := by
  rw [universal_iff_divisor (fun p => (p+3)/6)]
  constructor
  · intro solve p hp hc none
    have := hp.two_le
    obtain ⟨j,late,cert⟩ := solve p hp hc (by
      intro j hj bound h
      rcases h with ⟨le,d,hd,test⟩ | ⟨far,_⟩
      · exact none j hj le d hd test
      · omega)
    rcases cert with ⟨le,_⟩ | far
    · omega
    · exact ⟨j,far⟩
  · intro solve p hp hc none
    have := hp.two_le
    obtain ⟨j,far,div,d⟩ := solve p hp hc (fun j hj bound v hv test =>
      none j hj (by omega) (Or.inl ⟨bound,v,hv,test⟩))
    exact ⟨j,by omega,Or.inr ⟨far,div,d⟩⟩

#print axioms universal_iff_far

end ErdosStraus.PrimeMultiplierResidual
