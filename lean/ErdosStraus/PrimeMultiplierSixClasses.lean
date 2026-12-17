import ErdosStraus.PrimeMultiplierSquareSupport
import ErdosStraus.PrimeMultiplierResidual

namespace ErdosStraus.PrimeMultiplierResidual

open PrimeMultiplierFrontier

/-- The same j arbitrarily far along any arithmetic progression is isolated
for arbitrarily large prime inputs in each of the six remaining classes.
These primes pass the residual filter at every fixed requested cutoff B. -/
theorem isolated_all_six {W L : ℕ} (hw : 0 < W) (hl : 0 < L) (A B : ℕ) :
    ∃ j : ℕ, B < j ∧ j ≡ A [MOD W] ∧
      ∀ b ∈ [1,121,169,289,361,529], ∀ P : ℕ, ∃ p : ℕ, P < p ∧ p % 840 = b ∧
        Residual (fun _ => B) p ∧ Egyptian 4 p 3 ∧ Certificate p j ∧
        ∀ i : ℕ, 0 < i → i ≤ L*j → (AtMultiplier 4 p i ↔ i = j) := by
  obtain ⟨j,big,cls,all⟩ := all_square_classes (M:=840) (by decide) hw hl A B
  refine ⟨j,big,cls,?_⟩
  intro b hb P
  have root : ∃ u : ℕ, u.Coprime 840 ∧ u^2 % 840 = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide⟩
    · exact ⟨11,by decide⟩
    · exact ⟨13,by decide⟩
    · exact ⟨17,by decide⟩
    · exact ⟨19,by decide⟩
    · exact ⟨23,by decide⟩
  obtain ⟨u,hu,eq⟩ := root
  obtain ⟨D,a,N,hd,ha,run⟩ := all u hu
  letI : NeZero D := ⟨hd.ne'⟩
  obtain ⟨p,high,hp,pres⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime a D).mpr ha) (P+N)
  obtain ⟨base,sol,only⟩ := run p hp (by omega) ((ZMod.natCast_eq_natCast_iff _ _ _).mp pres)
  change p % 840 = u^2 % 840 at base
  have pb := base.trans eq
  have pc : p % 840 ∈ [1,121,169,289,361,529] := pb.symm ▸ hb
  have large := Nat.le_mul_of_pos_left j hl
  have hit := (only j (by omega) large).mpr rfl
  have least (i : ℕ) (hi : 0 < i) (ok : AtMultiplier 4 p i) : j ≤ i := by
    by_contra! lt
    exact lt.ne ((only i hi (lt.le.trans large)).mp ok)
  have mod4 : p % 4 = 1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at pc
    omega
  refine ⟨p,by omega,pb,⟨hp,pc,?_⟩,sol,least_certificate hp mod4 (by omega) hit least,only⟩
  intro i hi le ok
  exact (least i hi ok).not_gt (le.trans_lt big)

/-- Even when allowed to choose a different periodic filter for each
Mordell class, a bounded-factor guarantee forces all entries to be true. -/
theorem joint_filter_iff {W L : ℕ} (hw : 0 < W) (hl : 0 < L)
    (keep : ℕ → ℕ → Prop) (P B : ℕ) :
    (∀ p j : ℕ, P < p → Residual (fun _ => B) p → B < j →
      AtMultiplier 4 p j → (∀ t : ℕ, 0 < t → t < j → ¬AtMultiplier 4 p t) →
        ∃ i : ℕ, 0 < i ∧ i ≤ L*j ∧ AtMultiplier 4 p i ∧ keep (p % 840) (i % W)) ↔
    ∀ b ∈ [1,121,169,289,361,529], ∀ a : ℕ, a < W → keep b a := by
  constructor
  · intro guarantee b hb a ha
    obtain ⟨j,big,cls,primes⟩ := isolated_all_six hw hl a B
    obtain ⟨p,high,base,hp,_,_,only⟩ := primes b hb P
    have le := Nat.le_mul_of_pos_left j hl
    have hit := (only j (by omega) le).mpr rfl
    obtain ⟨i,ip,ib,yes,allowed⟩ := guarantee p j high hp big hit
      (fun t tp lt good => lt.ne ((only t tp (lt.le.trans le)).mp good))
    change j % W = a % W at cls
    rwa [base,(only i ip ib).mp yes,cls,Nat.mod_eq_of_lt ha] at allowed
  · intro all p j _ hp big hit _
    exact ⟨j,by omega,Nat.le_mul_of_pos_left _ hl,hit,all _ hp.2.1 _ (Nat.mod_lt _ hw)⟩

#print axioms isolated_all_six
#print axioms joint_filter_iff

end ErdosStraus.PrimeMultiplierResidual
