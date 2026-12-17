import ErdosStraus.QuadraticUnorderedDensity

namespace ErdosStraus.QuadraticDensity

/-- The number of unordered positive pairs completing the prescribed term 1/T. -/
noncomputable def fixedFirstCount (k n T : ℕ) : ℕ :=
  Nat.card {p : ℕ × ℕ // 0 < p.1 ∧ p.1 ≤ p.2 ∧
    (k:ℚ)/n = 1/(T:ℚ) + (1/(p.1:ℚ) + 1/(p.2:ℚ))}

theorem fixedFirstCount_eq {k n T a m : ℕ}
    (split : (k:ℚ)/n = 1/(T:ℚ) + (a:ℚ)/m) :
    fixedFirstCount k n T = unorderedBinaryCount a m := by
  apply Nat.card_congr
  refine ⟨fun p => ⟨⟨p.val,p.property.1,p.property.1.trans_le p.property.2.1,?_⟩,
    p.property.2.1⟩, fun p => ⟨p.val.val,p.val.property.1,p.property,?_⟩,
    fun _ => rfl, fun _ => rfl⟩
  · exact add_left_cancel (split.symm.trans p.property.2.2)
  · exact split.trans (congrArg (fun z : ℚ => 1/(T:ℚ) + z) p.val.property.2.2)

private theorem quadratic_fixedFirstCount (k d x : ℕ) (hk : 0 < k) (hd : 0 < d) :
    let n := 1+k*d*x^2
    let T := d*(x^2+2)
    let c := 2*k*d-1
    let N := n*T
    let g := c.gcd N
    fixedFirstCount k n T = unorderedBinaryCount (c/g) (N/g) := by
  intro n T c N g
  have hkd := Nat.mul_pos hk hd
  have hc : 0 < c := by dsimp [c]; rw [mul_assoc]; omega
  have hn : 0 < n := by dsimp [n]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hN : 0 < N := Nat.mul_pos hn hT
  have hg : 0 < g := Nat.gcd_pos_of_pos_left N hc
  have hcn : (c/g)*g=c := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hdn : (N/g)*g=N := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hcq : ((c/g:ℕ):ℚ)*g=c := by exact_mod_cast hcn
  have hdq : ((N/g:ℕ):ℚ)*g=N := by exact_mod_cast hdn
  have hv : 0 < N/g := Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right _ _)) hg
  have hreduced : ((c/g:ℕ):ℚ)/(N/g:ℕ) = (c:ℚ)/N := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← hcq,← hdq]; ring
  have he : k*T = n+c := by
    have h2 : c+1=2*(k*d) := by dsimp [c]; rw [mul_assoc]; omega
    dsimp [T,n]; nlinarith only [h2]
  have heq : (k:ℚ)*T=n+c := by exact_mod_cast he
  apply fixedFirstCount_eq
  rw [hreduced,show (N:ℚ)=n*T by dsimp [N]; push_cast; rfl]
  field_simp
  linarith only [heq]

/-- The actual number of unordered pairs completing 1/T in k/n is
asymptotic in density to τ((N/g)²)/(2 φ(c/g)) on every progression. -/
theorem quadratic_completion_asymptotic (k d A M : ℕ)
    (hk : 0 < k) (hd : 0 < d) (hM : 0 < M) {η : ℝ} (hη : 0 < η) :
    DensityOne (fun j =>
      let x := A+M*j
      let n := 1+k*d*x^2
      let T := d*(x^2+2)
      let c := 2*k*d-1
      let N := n*T
      let g := c.gcd N
      |2*(fixedFirstCount k n T : ℝ)*(c/g).totient / (((N/g)^2).divisors.card : ℝ)-1| ≤ η) := by
  apply (quadratic_fixed_first_unordered_asymptotic k d A M hk hd hM hη).mono
  intro j hj
  simpa only [quadratic_fixedFirstCount k d (A+M*j) hk hd] using hj

#print axioms quadratic_completion_asymptotic

end ErdosStraus.QuadraticDensity
