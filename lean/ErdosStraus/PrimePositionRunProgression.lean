import ErdosStraus.PrimePositionRuns
import ErdosStraus.PrimePositionMarkedRun
import ErdosStraus.PrimePositionCubicProgressions

namespace ErdosStraus.PrimePositionRunProgression

open Finset PrimePositionRuns PrimePositionCounts

private structure Class where
  modulus : ℕ
  residue : ℕ
  pos : 0<modulus
  cop : residue.Coprime modulus

private def Inside (c : Class) (p : ℕ) := p ≡ c.residue [MOD c.modulus]
private def Refines (d c : Class) := ∀ p, Inside d p → Inside c p
private def Marks (d : Class) (S : Finset ℕ) (h B : ℕ) :=
  ∀ q∈S, B<q ∧ q.Prime ∧ h∣q+1 ∧ ∀ p, Inside d p → q∣p+h

private theorem single_gap (c : Class) (h B : ℕ) (hh : 0<h) (m : ℕ) :
    ∃ d S, Refines d c ∧ S.card=m ∧ Marks d S h B := by
  classical
  induction m with
  | zero => exact ⟨c,∅,fun _ h => h,rfl,by simp [Marks]⟩
  | succ m ih =>
    obtain ⟨old,S,prev,size,marks⟩ := ih
    letI : NeZero h := ⟨hh.ne'⟩
    obtain ⟨q,hqbig,hq,hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      (isUnit_one (M:=ZMod h)).neg (max (max B h) (max old.modulus (S.sup id)))
    have qB : B<q := (le_max_left B h).trans_lt ((le_max_left ..).trans_lt hqbig)
    have qh : h<q := (le_max_right B h).trans_lt ((le_max_left ..).trans_lt hqbig)
    have qm : old.modulus<q := (le_max_left old.modulus _).trans_lt ((le_max_right ..).trans_lt hqbig)
    have qs : S.sup id<q := (le_max_right old.modulus _).trans_lt ((le_max_right ..).trans_lt hqbig)
    have fresh : q∉S := fun hs => qs.not_ge (Finset.le_sup (f:=id) hs)
    have co : old.modulus.Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun hd => qm.not_ge (Nat.le_of_dvd old.pos hd))).symm
    have resCop : (q-h).Coprime q := (hq.coprime_iff_not_dvd.mpr
      (fun hd => by have := Nat.le_of_dvd (by omega : 0<q-h) hd; omega)).symm
    let a := Nat.chineseRemainder co old.residue (q-h)
    let d : Class := ⟨old.modulus*q,a.val,Nat.mul_pos old.pos hq.pos,
      Nat.coprime_mul_iff_right.mpr ⟨a.property.1.gcd_eq.trans old.cop,a.property.2.gcd_eq.trans resCop⟩⟩
    have liftOld : Refines d old := fun p hp =>
      (Nat.ModEq.of_dvd (dvd_mul_right old.modulus q) hp).trans a.property.1
    refine ⟨d,insert q S,fun p hp => prev p (liftOld p hp),by simp [fresh,size],?_⟩
    intro r hr
    rcases mem_insert.mp hr with hr | hr
    · subst r
      refine ⟨qB,hq,?_,?_⟩
      · apply (ZMod.natCast_eq_zero_iff _ h).mp
        push_cast
        rw [hres]
        simp
      · intro p hp
        have rmod := (Nat.ModEq.of_dvd (dvd_mul_left q old.modulus) hp).trans a.property.2
        apply Nat.modEq_zero_iff_dvd.mp
        have eq := rmod.add_right h
        rw [Nat.sub_add_cancel qh.le] at eq
        exact eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    · obtain ⟨big,pr,res,div⟩ := marks r hr
      exact ⟨big,pr,res,fun p hp => div p (liftOld p hp)⟩

private theorem simultaneous (F : Finset ℕ) (c : Class) (m B : ℕ)
    (pos : ∀ h∈F, 0<h) : ∃ d, Refines d c ∧ ∀ h∈F, ∃ S, S.card=m ∧ Marks d S h B := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨c,fun _ hs => hs,by simp⟩
  | @insert h F _ ih =>
    obtain ⟨old,ref,rest⟩ := ih (fun r hr => pos r (mem_insert_of_mem hr))
    obtain ⟨d,S,liftOld,size,mark⟩ := single_gap old h B (pos h (mem_insert_self ..)) m
    refine ⟨d,fun p hp => ref p (liftOld p hp),?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hs
    · exact ⟨S,size,mark⟩
    · obtain ⟨T,sz,test⟩ := rest r hs
      refine ⟨T,sz,?_⟩
      intro q hq
      obtain ⟨big,pr,res,div⟩ := test q hq
      exact ⟨big,pr,res,fun p hp => div p (liftOld p hp)⟩

/-- In every identity progression there is a whole reduced subprogression
where every prime simultaneously doubles, with an explicit exponential
multiplicity in each of the prescribed numerator-position pairs. -/
theorem uniform_positive_runs (H m M : ℕ) (hM : 0<M) :
    ∃ D a : ℕ, 0<D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD D] →
      p ≡ 1 [MOD M] ∧ ∀ k j : ℕ, 2≤k → 0<j → 4≤k*j → k*j≤H+1 →
        typeICount k p (p/k+j) = 2*typeIICount k p (p/k+j) ∧
        (3:ℤ)^m - (-1)^m ≤ 4*(typeIICount k p (p/k+j):ℤ) := by
  let B := H+1
  let L := commonModulus B
  have lpos : 0<L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => Nat.succ_ne_zero i)
  let c : Class := ⟨M*L,1,Nat.mul_pos hM lpos,Nat.coprime_one_left _⟩
  let F := Finset.Icc 3 H
  obtain ⟨d,ref,each⟩ := simultaneous F c m B (fun h hs => by
    have := (Finset.mem_Icc.mp hs).1
    omega)
  refine ⟨d.modulus,d.residue,d.pos,d.cop,?_⟩
  intro p hp hpc
  have base := ref p hpc
  have cls : p ≡ 1 [MOD L] := Nat.ModEq.of_dvd (dvd_mul_left L M) base
  refine ⟨Nat.ModEq.of_dvd (dvd_mul_right M L) base,?_⟩
  intro k j hk hj hk4 hkH
  let h := k*j-1
  have hh : 3≤h := by dsimp [h]; omega
  have hhH : h≤H := by dsimp [h]; omega
  have kb : k ≤ k*j := by simpa using Nat.mul_le_mul_left k (show 1≤j by omega)
  have divides {n : ℕ} (hn : 0<n) (hb : n≤B) : n∣L := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Finset.dvd_lcm (f:=fun i : ℕ => i+1) (mem_range.mpr (by omega))
  have oneK := Nat.ModEq.of_dvd (divides (by omega : 0<k) (kb.trans hkH)) cls
  have oneH := Nat.ModEq.of_dvd (divides (by omega : 0<h) (by dsimp [B]; omega)) cls
  have rp : p%k=1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<k)] using oneK
  have edge : k*(p/k+j)=p+h := by
    have := Nat.mod_add_div p k
    rw [Nat.mul_add]
    dsimp [h]
    omega
  have hsmall : h<p := by
    by_contra! hn
    have hdiff := hp.one_lt
    have key := Nat.ModEq.of_dvd (divides hp.pos (by dsimp [B]; omega)) cls
    simp [Nat.ModEq,Nat.mod_eq_of_lt hdiff] at key
  have cH : (p:ZMod h)=1 := by simpa using (ZMod.natCast_eq_natCast_iff p 1 h).mpr oneH
  obtain ⟨S,sz,mark⟩ := each h (Finset.mem_Icc.mpr ⟨hh,hhH⟩)
  rw [←sz]
  apply PrimePositionMarkedRun.marked_run_counts_of_shift S hp hk hh hsmall edge cH
  intro q hq
  obtain ⟨big,pr,res,div⟩ := mark q hq
  exact ⟨pr,res,pr.coprime_iff_not_dvd.mpr (fun hd =>
    (show k<q from (kb.trans hkH).trans_lt big).not_ge (Nat.le_of_dvd (by omega) hd)),div p hpc⟩

#print axioms uniform_positive_runs

end ErdosStraus.PrimePositionRunProgression
