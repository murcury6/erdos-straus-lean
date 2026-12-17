import ErdosStraus.PrimeMultiplierSupport

namespace ErdosStraus.PrimeMultiplierFrontier

open Finset PrimeMultiplierLaw PrimeMultiplierAtoms PrimeMultiplierCompositeAtoms

private theorem search_pos (K : ℕ) : 0 < searchLcm K := by
  unfold searchLcm
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_)
  intro k hk
  have := (mem_Icc.mp hk).1
  change k ≠ 0
  omega

/-- The two progression conditions on q have a simple common solution.
With r = H*b+1 and c = e*r-1, use q₀ = e*H*b-1 = c-e. -/
private theorem auxiliary_prime {e H b : ℕ} (he : 0 < e) (hh : 0 < H)
    (hb : 0 < b) (hd : H ∣ e) (N : ℕ) :
    let r := H*b+1
    let c := e*r-1
    ∃ q : ℕ, N < q ∧ q.Prime ∧ e ∣ q+1 ∧ H*c ∣ r*q+1 := by
  intro r c
  let v := H*b
  let a := e*v-1
  have vp := Nat.mul_pos hh hb
  have ev : 0 < e*v := Nat.mul_pos he vp
  have ae : a+1 = e*v := Nat.sub_add_cancel ev
  have ce : c = a+e := by
    change e*(v+1)-1 = e*v-1+e
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have cp : 0 < c := by omega
  have ca : a.Coprime e := by
    have h : (e*v).Coprime a := (Nat.coprime_self_sub_right ev).mpr (Nat.coprime_one_right _)
    exact (h.coprime_dvd_left (dvd_mul_right _ _)).symm
  have co : a.Coprime (e*c) := Nat.coprime_mul_iff_right.mpr
    ⟨ca,by rwa [ce,Nat.coprime_self_add_right]⟩
  letI : NeZero (e*c) := ⟨(Nat.mul_pos he cp).ne'⟩
  obtain ⟨q,high,hq,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a (e*c)).mpr co) N
  have pc := (ZMod.natCast_eq_natCast_iff _ _ _).mp res
  have id : r*a+1 = c*v := by
    change (v+1)*a+1 = c*v
    rw [ce,add_mul,add_mul,one_mul,add_assoc,ae,mul_comm v a]
  refine ⟨q,high,hq,?_,?_⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    apply ((Nat.ModEq.of_dvd (dvd_mul_right e c) pc).add_right 1).trans
    exact Nat.modEq_zero_iff_dvd.mpr (by rw [ae]; exact dvd_mul_right _ _)
  · apply Nat.modEq_zero_iff_dvd.mp
    have d := Nat.mul_dvd_mul hd (dvd_refl c)
    apply (((Nat.ModEq.of_dvd d pc).mul_left r).add_right 1).trans
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨b,by rw [id]; dsimp [v]; ring⟩

/-- Every residue of the normalized product T/H occurs arbitrarily far out.
On a reduced progression of primes 1 mod M, for each k = 4,...,K the product
T = k*j gives the only successful multiplier through L*j. -/
theorem isolated_residue_progression {K M W L : ℕ}
    (_hK : 4 ≤ K) (hm : 0 < M) (hw : 0 < W) (hl : 0 < L) (A B : ℕ) :
    ∃ h : ℕ, B < h ∧ h ≡ A [MOD W] ∧
      ∃ D a N : ℕ, 0 < D ∧ a.Coprime D ∧ ∀ p : ℕ, p.Prime → N < p →
        p ≡ a [MOD D] → p ≡ 1 [MOD M] ∧ Isolated K (searchLcm K*h) L p := by
  let H := searchLcm K
  have hp : 0 < H := search_pos K
  let b := W-A%W
  have lt := Nat.mod_lt A hw
  have bp : 0 < b := by dsimp [b]; omega
  let r := H*b+1
  let R := 2*L*r
  let e := H*W*(2*L+2)
  let c := e*r-1
  have rp : 0 < r := Nat.succ_pos _
  have rr : r ≤ R := Nat.le_mul_of_pos_left r (by omega)
  have er : 2*L+2 ≤ e := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hw)
  have ep : 0 < e := by omega
  have cp : R < c := by
    have up := Nat.mul_le_mul_right r er
    rw [add_mul] at up
    dsimp [R,c]
    omega
  have ce : c+1 = e*r := Nat.sub_add_cancel (Nat.mul_pos ep rp)
  have he : H ∣ e := (dvd_mul_right H W).trans (dvd_mul_right _ _)
  have avoid : ∀ k ∈ Icc 4 K, ¬k ∣ c := by
    intro k hk bad
    have kh : k ∣ H := dvd_lcm (f:=id) hk
    have c1 : k ∣ c+1 := ce.symm ▸ (kh.trans he).trans (dvd_mul_right e r)
    have one := Nat.dvd_one.mp ((Nat.dvd_add_right bad).mp c1)
    have := (mem_Icc.mp hk).1
    omega
  obtain ⟨q,high,hq,eq1,edge⟩ := auxiliary_prime ep hp bp he (M+H*B+4*c^2*R^2)
  have len : L*(r*q+1) ≤ R*q := by
    have pq := Nat.mul_pos rp hq.pos
    calc
      _ ≤ L*(2*(r*q)) := Nat.mul_le_mul_left L (by omega)
      _ = R*q := by dsimp [R]; ring
  have rc : r ∣ c+1 := by rw [ce]; exact dvd_mul_left _ _
  obtain ⟨D,a,hd,ha,cert⟩ := cofactor_minima hm rp rr cp rc avoid hq
    (by omega) (by omega) len edge
  have de : H ∣ r*q+1 := (dvd_mul_right H c).trans edge
  obtain ⟨h,eq⟩ := de
  have hb : B < h := by
    have := Nat.le_mul_of_pos_left q rp
    exact lt_of_mul_lt_mul_left (by omega : H*B < H*h) (Nat.zero_le H)
  have cls : h ≡ A [MOD W] := by
    have d : H*W ∣ q+1 := (dvd_mul_right (H*W) _).trans eq1
    have z : H*W ∣ H*(h+b) := by
      rw [mul_add,← eq,show r*q+1+H*b = r*(q+1) by dsimp [r]; ring]
      exact dvd_mul_of_dvd_right d r
    have left : h+b ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr
      (Nat.dvd_of_mul_dvd_mul_left hp z)
    have right : A%W+b ≡ 0 [MOD W] := Nat.modEq_zero_iff_dvd.mpr (by
      rw [show A%W+b = W by dsimp [b]; omega])
    exact (Nat.ModEq.add_right_cancel' b (left.trans right.symm)).trans (Nat.mod_modEq A W)
  refine ⟨h,hb,cls,D,a,R*q,hd,ha,?_⟩
  change ∀ p : ℕ, p.Prime → R*q < p → p ≡ a [MOD D] →
    p ≡ 1 [MOD M] ∧ Isolated K (H*h) L p
  rwa [← eq]

/-- The distribution of the first common product has unbounded positive
atoms in every normalized residue class. This includes nonunits. -/
theorem positive_atoms_every_residue {K M W : ℕ}
    (hK : 4 ≤ K) (hm : 0 < M) (hw : 0 < W) (A B : ℕ) :
    ∃ h : ℕ, B < h ∧ h ≡ A [MOD W] ∧
      tail K (searchLcm K*h) M 1 < tail K (searchLcm K*h-1) M 1 := by
  obtain ⟨h,hb,cls,D,a,N,hd,ha,cert⟩ := isolated_residue_progression
    hK hm hw (show 0 < 1 by decide) A B
  have tp : 0 < searchLcm K*h := Nat.mul_pos (search_pos K) (by omega)
  have sub := Nat.sub_add_cancel tp
  have bound := atom_of_eventual_class (K:=K) (B:=searchLcm K*h-1) (M:=M) (a:=1)
      (N:=N) hm hd ha (fun p hp high pc => by
        obtain ⟨base,iso⟩ := cert p hp high pc
        exact ⟨base, JointMinimum.first (by rw [sub]; exact iso.joint (by decide)) hK⟩)
  rw [sub] at bound
  have positive : 0 < 1 / (D.totient:ℝ) :=
    one_div_pos.mpr (by exact_mod_cast (Nat.totient_pos.mpr hd))
  exact ⟨h,hb,cls,by linarith⟩

/-- Fix a residue for the least multiplier, any lower bound on it, and any
isolation factor. The same minimum then works for arbitrarily large primes
in the hardest identity class. -/
theorem isolated_four {W L : ℕ} (hw : 0 < W) (hl : 0 < L) (A B : ℕ) :
    ∃ j : ℕ, B < j ∧ j ≡ A [MOD W] ∧ ∀ P : ℕ, ∃ p : ℕ,
      P < p ∧ p.Prime ∧ p % 840 = 1 ∧ Egyptian 4 p 3 ∧
        ∀ i : ℕ, 0 < i → i ≤ L*j → (AtMultiplier 4 p i ↔ i = j) := by
  obtain ⟨j,big,cls,D,a,N,hd,ha,run⟩ := isolated_residue_progression
    (K:=4) (M:=840) (by decide) (by decide) hw hl A B
  refine ⟨j,big,cls,?_⟩
  intro P
  letI : NeZero D := ⟨hd.ne'⟩
  obtain ⟨p,high,hp,eq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a D).mpr ha) (P+N)
  obtain ⟨base,iso⟩ := run p hp (by omega) ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)
  obtain ⟨v,vp,ve,unique⟩ := iso 4 (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
  have four : searchLcm 4 = 4 := by simp [searchLcm]
  rw [four] at ve
  have : v = j := by omega
  subst v
  have hit := (unique j vp (Nat.le_mul_of_pos_left j hl)).mpr rfl
  exact ⟨p,by omega,hp,base,atMultiplier_egyptian hp.pos vp hit,unique⟩

/-- A periodic filter depending only on the multiplier, even after exempting
arbitrarily long finite prefixes of primes and witnesses, gives a uniform
factor-L guarantee on solvable inputs if and only if it keeps every residue. -/
theorem periodic_filter_iff {W L : ℕ} (hw : 0 < W) (hl : 0 < L)
    (keep : ℕ → Prop) (P B : ℕ) :
    (∀ p j : ℕ, P < p → p.Prime → p % 840 = 1 → B < j →
      AtMultiplier 4 p j → (∀ t : ℕ, 0 < t → t < j → ¬AtMultiplier 4 p t) →
        ∃ i : ℕ, 0 < i ∧ i ≤ L*j ∧ AtMultiplier 4 p i ∧ keep (i % W)) ↔
    ∀ a : ℕ, a < W → keep a := by
  constructor
  · intro guarantee a ha
    obtain ⟨j,big,cls,primes⟩ := isolated_four hw hl a B
    obtain ⟨p,high,hp,base,_,only⟩ := primes P
    have le := Nat.le_mul_of_pos_left j hl
    have hit := (only j (by omega) le).mpr rfl
    obtain ⟨i,ip,ib,yes,allowed⟩ := guarantee p j high hp base big hit
      (fun t tp lt good => lt.ne ((only t tp (lt.le.trans le)).mp good))
    change j % W = a % W at cls
    rwa [(only i ip ib).mp yes,cls,Nat.mod_eq_of_lt ha] at allowed
  · intro all p j _ _ _ big hit _
    exact ⟨j,by omega,Nat.le_mul_of_pos_left _ hl,hit,all _ (Nat.mod_lt _ hw)⟩

#print axioms isolated_four
#print axioms periodic_filter_iff
#print axioms isolated_residue_progression
#print axioms positive_atoms_every_residue

end ErdosStraus.PrimeMultiplierFrontier
