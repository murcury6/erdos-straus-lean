import ErdosStraus.GapFourCriterionFamily

namespace ErdosStraus.GapFour

open Finset BinomialShift

/-- Number of positive, strictly increasing completions at the specified first term. -/
noncomputable def strictFirstCount (p T : ℕ) : ℕ :=
  Nat.card {r : ℕ×ℕ // StrictRepresentation 5 p (T,r.1,r.2)}

private theorem strictFirstCount_eq_binary {p T : ℕ} (hp : p%20=1) (hn : 4<p)
    (hT : 5*T=p+4) : strictFirstCount p T = unorderedBinaryCount 4 (p*T) := by
  have hTp : 0<T := by omega
  have hpp : 0<p := by omega
  have hu : (5:ℚ)*T=p+4 := by exact_mod_cast hT
  have split : (5:ℚ)/p = 1/T + 4/((p*T:ℕ):ℚ) := by
    push_cast; field_simp; linarith only [hu]
  have smaller : (4:ℚ)/((p*T:ℕ):ℚ) < 1/T := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact_mod_cast (show 4*T<1*(p*T) by simpa using (Nat.mul_lt_mul_of_pos_right hn hTp))
  have hpT : (p*T)%4=1 := by rw [Nat.mul_mod,show p%4=1 by omega,show T%4=1 by omega]
  let fromStrict (r : {r : ℕ×ℕ // StrictRepresentation 5 p (T,r.1,r.2)}) :
      {r : BinaryCompletions 4 (p*T) // r.val.1 ≤ r.val.2} := by
    have h := r.property
    refine ⟨⟨r.val,h.1.trans h.2.1,(h.1.trans h.2.1).trans h.2.2.1,?_⟩,h.2.2.1.le⟩
    have he := h.2.2.2
    simp only [unitSum_cons,unitSum_nil,add_zero] at he
    exact add_left_cancel (split.symm.trans he)
  let toStrict (r : {r : BinaryCompletions 4 (p*T) // r.val.1 ≤ r.val.2}) :
      {r : ℕ×ℕ // StrictRepresentation 5 p (T,r.1,r.2)} := by
    refine ⟨r.val.val,?_⟩
    obtain ⟨⟨⟨y,z⟩,hy,hz,he⟩,hyz⟩ := r
    change (4:ℚ)/(p*T:ℕ)=1/y+1/z at he
    change y≤z at hyz
    have ht : T<y := by
      by_contra! hh
      have hh' : (1:ℚ)/T ≤ 1/y := by gcongr
      have hpz : (0:ℚ)<1/z := by positivity
      linarith only [he,smaller,hh',hpz]
    have hd : y≠z := by
      rintro rfl
      rw [← add_div, show (1:ℚ)+1=2 by norm_num] at he
      have hh := (div_eq_div_iff (by positivity) (by positivity)).mp he
      have hz' : 4*y=2*(p*T) := by exact_mod_cast hh
      omega
    refine ⟨hTp,ht,lt_of_le_of_ne hyz hd,?_⟩
    simp only [unitSum_cons,unitSum_nil,add_zero]
    exact split.trans (congrArg (1/(T:ℚ)+·) he)
  apply Nat.card_congr
  exact {
    toFun := fromStrict
    invFun := toStrict
    left_inv := by rintro ⟨⟨y,z⟩,h⟩; rfl
    right_inv := by rintro ⟨⟨⟨y,z⟩,h⟩,hle⟩; rfl
  }

private theorem bias_prime_mul {p T : ℕ} (hp : p.Prime) (hc : p%4=1)
    (hT : 0<T) (hd : ¬p∣T) : divisorBias (p*T) = 3*divisorBias T := by
  have hpf : p∉T.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  unfold divisorBias
  rw [Nat.primeFactors_mul hp.ne_zero hT.ne',hp.primeFactors,Finset.singleton_union,Finset.prod_insert hpf]
  have fp : (p*T).factorization p=1 := by
    rw [Nat.factorization_mul hp.ne_zero hT.ne', Finsupp.add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hd,add_zero]
  rw [if_pos hc,fp]
  congr 1
  apply prod_congr rfl
  intro q hq
  have no : ¬q∣p := by
    intro hx
    have he := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp hx
    exact hpf (he ▸ hq)
  rw [Nat.factorization_mul hp.ne_zero hT.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,
    zero_add]

/-- At the minimum denominator of 5/p, each unordered solution of 4/T creates
exactly three strict completions in the count. In particular the count is a
multiple of three, including zero when T has no prime factor three modulo four. -/
theorem strictFirstCount_eq_three_mul {p T : ℕ} (hp : p.Prime) (hc : p%20=1)
    (hT : 5*T=p+4) : strictFirstCount p T = 3*unorderedBinaryCount 4 T := by
  have h1 := hp.one_lt
  have hTp : 0<T := by omega
  have hsmall : T<p := by omega
  have hd : ¬p∣T := fun h => hsmall.not_ge (Nat.le_of_dvd hTp h)
  have hpc := hp.coprime_iff_not_dvd.mpr hd
  have hTm : T%4=1 := by omega
  have hpm : p%4=1 := by omega
  have hprod : (p*T)%4=1 := by rw [Nat.mul_mod,hpm,hTm]
  have hcnt := four_times_unordered_count hprod
  have hdiv : (p^2).divisors.card=3 := by
    rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range]
  rw [bias_prime_mul hp hpm hTp hd,mul_pow,(hpc.pow_left 2 |>.pow_right 2).card_divisors_mul,hdiv] at hcnt
  have hbase := four_times_unordered_count hTm
  rw [strictFirstCount_eq_binary hc (by omega) hT]
  omega

#print axioms strictFirstCount_eq_three_mul

/-- Each distinct prime factor congruent to three modulo four attenuates
the relative bias of the binary divisor count by at least a factor of three. -/
theorem bias_mul_three_pow_inert_le {N : ℕ} (hN : 0<N) :
    divisorBias N * 3^(N.primeFactors.filter (fun q => q%4=3)).card ≤ (N^2).divisors.card := by
  have hr : 3^(N.primeFactors.filter (fun q => q%4=3)).card =
      ∏ q∈N.primeFactors, if q%4=3 then 3 else 1 := by
    rw [← Finset.prod_filter]; simp
  rw [hr,divisorBias,← Finset.prod_mul_distrib,Nat.card_divisors (pow_ne_zero 2 hN.ne'),
    Nat.primeFactors_pow N (by decide)]
  apply Finset.prod_le_prod'
  intro q hq
  have h := ((Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hN.ne').mp
    (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  split_ifs <;> omega

/-- The exact normalized count, before division by the positive divisor count. -/
theorem strictFirstCount_divisor_identity {p T : ℕ} (hp : p.Prime) (hc : p%20=1)
    (hT : 5*T=p+4) :
    4*strictFirstCount p T + 3*divisorBias T = 3*(T^2).divisors.card := by
  rw [strictFirstCount_eq_three_mul hp hc hT]
  have h := four_times_unordered_count (show T%4=1 by omega)
  omega

theorem strictFirstCount_relative_error {p T : ℕ} (hp : p.Prime) (hc : p%20=1)
    (hT : 5*T=p+4) :
    |4*(strictFirstCount p T : ℝ)/(3*((T^2).divisors.card:ℝ)) - 1| ≤
      ((3:ℝ)^(T.primeFactors.filter (fun q => q%4=3)).card)⁻¹ := by
  have ht : 0<T := by omega
  let C : ℝ := (T^2).divisors.card
  let B : ℝ := divisorBias T
  let L := (T.primeFactors.filter (fun q => q%4=3)).card
  have hC : 0<C := by
    dsimp [C]
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by positivity⟩⟩ :
      0<(T^2).divisors.card)
  have hid : 4*(strictFirstCount p T:ℝ)+3*B=3*C := by
    dsimp [B,C]
    exact_mod_cast strictFirstCount_divisor_identity hp hc hT
  have hbound : B*(3:ℝ)^L ≤ C := by
    dsimp [B,C,L]
    exact_mod_cast bias_mul_three_pow_inert_le ht
  have hB : 0≤B := Nat.cast_nonneg _
  change |4*(strictFirstCount p T:ℝ)/(3*C)-1|≤((3:ℝ)^L)⁻¹
  have he : 4*(strictFirstCount p T:ℝ)/(3*C)-1= -(B/C) := by
    field_simp
    linarith only [hid]
  rw [he,abs_neg,abs_of_nonneg (div_nonneg hB hC.le),←one_div,div_le_div_iff₀ hC (by positivity),
    one_mul]
  exact hbound

#print axioms bias_mul_three_pow_inert_le
#print axioms strictFirstCount_divisor_identity
#print axioms strictFirstCount_relative_error

end ErdosStraus.GapFour
