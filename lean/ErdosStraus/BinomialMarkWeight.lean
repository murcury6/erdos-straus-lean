import ErdosStraus.ProgressionMarks
import ErdosStraus.PowerPrimeClasses

namespace ErdosStraus.BinomialShift

open Finset QuadraticDensity

/-- Signed constants are allowed. The tail makes every chosen shift smaller
than the input. Each shift prime contributes a uniform multiple of 1/ℓ to
the sum of progression weights, and that sum can be made arbitrarily large. -/
theorem many_binomial_marks (k a r t A M : ℕ) (b : ℤ) (hk : 0<k) (ha : 0<a)
    (hr : 0<r) (ht : 0<t) (hM : 0<M) (hb : b≠0)
    (hintegral : ∀ j, k ∣ a*((A+M*j)^r+t)) (W : ℝ) :
    ∃ J : ℕ, let f (j : ℕ) := (((a*(A+M*(J+j))^r : ℕ):ℤ)+b).toNat
      ∃ P : ProgressionMarks k f, (∀ j, 0<f j) ∧
        W < ∑ i ∈ P.indices, ((P.classes i).card:ℝ)/(64*P.modulus i) := by
  classical
  let d := 16*r*t*a*t
  obtain ⟨I,hI,hmass⟩ := unbounded_shift_weight k (256*d) (max (8*r*t) b.natAbs)
    hk (by dsimp [d]; positivity) W
  let c (i : ℕ) := (((a*t*i:ℕ):ℤ)-b).toNat
  let D (i : ℕ) := 8*r*t*c i
  have hbabs := Int.natAbs_eq b
  have hiB (i : ℕ) (hi : i∈I) : b.natAbs < i := (le_max_right ..).trans_lt (hI i hi).2.2
  have hil (i : ℕ) : i ≤ a*t*i := Nat.le_mul_of_pos_left _ (by positivity)
  have cCast (i : ℕ) (hi : i∈I) : (c i:ℤ)=(a*t*i:ℕ)-b := by
    have h := (hiB i hi).trans_le (hil i)
    change ((((a*t*i:ℕ):ℤ)-b).toNat:ℤ) = _
    apply Int.toNat_of_nonneg
    have habs : (b.natAbs:ℤ) < ((a*t*i:ℕ):ℤ) := by exact_mod_cast h
    exact sub_nonneg.mpr ((Int.le_natAbs.trans habs.le))
  have cPos (i : ℕ) (hi : i∈I) : 0<c i := by
    have h := (hiB i hi).trans_le (hil i)
    have he := cCast i hi
    omega
  have cCap (i : ℕ) (hi : i∈I) : c i≤2*(a*t*i) := by
    have h := (hiB i hi).trans_le (hil i)
    have he := cCast i hi
    omega
  have hco (i : ℕ) (hi : i∈I) : i.Coprime (D i) := by
    have hp := (hI i hi).1
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact (not_le_of_gt ((le_max_left ..).trans_lt (hI i hi).2.2)) (Nat.le_of_dvd (by positivity) h)
    have hh : (i:ℤ) ∣ (a*t*i:ℕ) := by exact_mod_cast (dvd_mul_left i (a*t))
    have hc : (i:ℤ) ∣ (c i:ℤ) := by exact_mod_cast h
    have he : (i:ℤ) ∣ b := by
      convert dvd_sub hh hc using 1
      rw [cCast i hi]; ring
    have habs : i ∣ b.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr he)
    exact (not_le_of_gt (hiB i hi)) (Nat.le_of_dvd (by omega) habs)
  have hex (i : ℕ) (hi : i∈I) := power_prime_classes r t i (c i) hr ht (cPos i hi)
    (hI i hi).1 (show i%4=1 from ((show i ≡ 1 [MOD 4*k] from
      (hI i hi).2.1.trans (Nat.mod_eq_of_lt (by omega)).symm).of_mul_right k)) (hco i hi)
  choose! C hcount hred hroot using hex
  let B := max k (max M (I.sup c))
  let J := B+b.natAbs+1
  let x (j : ℕ) := A+M*(J+j)
  let f (j : ℕ) := (((a*(x j)^r:ℕ):ℤ)+b).toNat
  have hx (j : ℕ) : J≤a*(x j)^r := by
    have h₁ := Nat.le_mul_of_pos_left (J+j) hM
    have h₂ : 1≤x j := by dsimp [x,J] at *; omega
    exact (show J≤x j by dsimp [x]; omega).trans
      ((le_self_pow h₂ hr.ne').trans (Nat.le_mul_of_pos_left _ ha))
  have hf (j : ℕ) : B<f j := by
    have h := hx j
    dsimp [f,J] at *; omega
  have hfcast (j : ℕ) : (f j:ℤ)=(a*(x j)^r:ℕ)+b := by
    have h := hx j
    dsimp [f,J] at *; omega
  have hsum (j i : ℕ) (hi : i∈I) : f j+c i = a*((x j)^r+t*i) := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [hfcast j,cCast i hi]
    push_cast; ring
  have hbound (i : ℕ) (hi : i∈I) : c i≤B :=
    (Finset.le_sup (f:=c) hi).trans ((le_max_right ..).trans (le_max_right ..))
  let P : ProgressionMarks k f := {
    indices := I
    shift := c
    modulus := fun i => i*D i
    classes := C
    cutoff := B
    large := le_max_left ..
    bounded := hbound
    inj := by
      intro i hi j hj he
      have hij : a*t*i=a*t*j := by
        have h₁ := cCast i hi
        have h₂ := cCast j hj
        rw [he] at h₁
        omega
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hij
    normalized := by
      intro j i hi
      refine ⟨(hbound i hi).trans_lt (hf j),?_⟩
      have hmod : i ≡ 1 [MOD 4*k] := (hI i hi).2.1.trans (Nat.mod_eq_of_lt (by omega)).symm
      have he := (((hmod.of_mul_left 4).mul_left t).add_left ((x j)^r)).mul_left a
      rw [hsum j i hi]
      exact (he.dvd_iff (dvd_refl k)).mpr (by simpa [x] using hintegral (J+j))
    reduced := by
      intro i hi
      have hD : 0<D i := by dsimp [D]; have := cPos i hi; positivity
      exact ⟨Nat.mul_pos (hI i hi).1.pos hD,hred i hi⟩
    roots := by
      intro i hi q hp hbig hclass
      obtain ⟨hc,z,hz⟩ := hroot i hi q hp hclass
      have hMq : M<q := ((le_max_left M (I.sup c)).trans (le_max_right ..)).trans_lt hbig
      obtain ⟨v,hv⟩ := index_attains hp (A+M*J) M hM hMq z
      refine ⟨v%q,Nat.mod_lt _ hp.pos,hc,?_⟩
      intro j hj
      rw [hsum j i hi]
      apply dvd_mul_of_dvd_right
      apply (ZMod.natCast_eq_zero_iff ..).mp
      have hx' : x j=(A+M*J)+M*j := by dsimp [x]; ring
      rw [Nat.cast_add,Nat.cast_pow,hx',hv j hj,hz]; simp
  }
  refine ⟨J,P,fun j => Nat.zero_le B |>.trans_lt (hf j),hmass.trans_le (Finset.sum_le_sum ?_)⟩
  intro i hi
  have hcount' : i≤4*(C i).card := by have := hcount i hi; have := (hI i hi).1.two_le; omega
  have hDi : D i≤d*i := by
    calc
      _ ≤ 8*r*t*(2*(a*t*i)) := Nat.mul_le_mul_left _ (cCap i hi)
      _ = d*i := by dsimp [d]; ring
  have hDpos : 0 < D i := by dsimp [D]; have := cPos i hi; positivity
  have hip := (hI i hi).1.pos
  change 1/((256*d:ℕ)*(i:ℝ)) ≤ ((C i).card:ℝ)/(64*(i*D i:ℕ))
  apply (div_le_div_iff₀ (by dsimp [d]; positivity) (by positivity)).mpr
  rw [one_mul]
  norm_cast
  calc
    _ ≤ 64*(i*(d*i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDi)
    _ ≤ 64*((4*(C i).card)*(d*i)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcount')
    _ = _ := by ring

end ErdosStraus.BinomialShift
