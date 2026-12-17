import ErdosStraus.SeededFirstDenominator
import Mathlib.Data.List.Sublists

namespace ErdosStraus.SubsetProducts

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

/-- Number of subsets of the positions of a word whose selected elements,
multiplied in their original order, give g. Repeated letters stay distinct. -/
def wordCount : List G → G → ℕ
  | [], g => if g=1 then 1 else 0
  | a::l, g => wordCount l g + wordCount l (a⁻¹*g)

/-- The recurrence counts the actual subwords, with multiplicity, even
when the group is noncommutative and some letters coincide. -/
theorem wordCount_eq_subword_count (l : List G) (g : G) :
    wordCount l g=l.sublists'.countP (fun v => decide (v.prod=g)) := by
  induction l generalizing g with
  | nil => by_cases h : g=1 <;> simp [wordCount,h,eq_comm]
  | cons a l ih =>
    rw [wordCount,List.sublists'_cons,List.countP_append,List.countP_map,ih,ih]
    congr 2
    funext v
    simp [eq_inv_mul_iff_mul_eq]

private def support [Fintype G] (l : List G) : Finset G :=
  univ.filter fun g => 0<wordCount l g

private theorem mem_support [Fintype G] (l : List G) (g : G) :
    g∈support l ↔ 0<wordCount l g := by simp [support]

private theorem wordCount_bound [Fintype G] (l : List G) {g : G} (hg : 0<wordCount l g) :
    2^(l.length+1) ≤ wordCount l g * 2^(support l).card := by
  classical
  induction l generalizing g with
  | nil =>
    have he : g=1 := by by_contra h; simp [wordCount,h] at hg
    subst g
    have hS : support ([] : List G)={1} := by ext g; by_cases h : g=1 <;> simp [support,wordCount,h]
    simp [hS,wordCount]
  | cons a l ih =>
    let A := support l
    let B := support (a::l)
    have sub : A⊆B := fun x hx => (mem_support _ _).mpr (by
      have := (mem_support l x).mp hx
      simp only [wordCount]; omega)
    have submul : A.image (fun x => a*x) ⊆ B := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      apply (mem_support _ _).mpr
      have h := (mem_support l x).mp hx
      simpa only [wordCount,inv_mul_cancel_left] using Nat.add_pos_right (wordCount l (a*x)) h
    have hsum : wordCount (a::l) g=wordCount l g+wordCount l (a⁻¹*g) := rfl
    have hcard : A.card≤B.card := card_le_card sub
    by_cases hh : A.card=B.card
    · have hG : g∈B := (mem_support _ _).mpr hg
      have eq := eq_of_subset_of_card_le sub hh.ge
      have hmove : (A.image (fun x=>a*x)).card=A.card :=
        card_image_of_injective _ (fun _ _ => mul_left_cancel)
      have eqmove := eq_of_subset_of_card_le submul (hh ▸ hmove.ge)
      have h1 := (mem_support l g).mp (show g∈A by rw [eq]; exact hG)
      have h2 : 0<wordCount l (a⁻¹*g) := by
        obtain ⟨x,hx,he⟩ := mem_image.mp (show g∈A.image (fun x=>a*x) by rw [eqmove]; exact hG)
        rw [←he,inv_mul_cancel_left]
        exact (mem_support _ _).mp hx
      have h := add_le_add (ih h1) (ih h2)
      change 2^(l.length+1)+2^(l.length+1) ≤ _*2^A.card+_*2^A.card at h
      change 2^((l.length+1)+1) ≤ _*2^B.card
      rw [pow_succ,←hh,hsum,add_mul]
      omega
    · have hle : A.card+1≤B.card := by omega
      have hex : ∃ x, 0<wordCount l x ∧ wordCount l x≤wordCount (a::l) g := by
        by_cases hp : 0<wordCount l g
        · exact ⟨g,hp,by omega⟩
        · exact ⟨a⁻¹*g,by omega,by omega⟩
      obtain ⟨x,hx,hlec⟩ := hex
      calc
        _ = 2^(l.length+1)*2 := by rw [List.length_cons,pow_succ]
        _ ≤ (wordCount l x*2^A.card)*2 := Nat.mul_le_mul_right _ (ih hx)
        _ = wordCount l x*2^(A.card+1) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul hlec (Nat.pow_le_pow_right (by decide) hle)

/-- Every attainable product occurs with probability at least 2^(1−|G|)
when positions of a word over a finite, possibly noncommutative group are
chosen independently with probability one half. -/
theorem word_subset_product_lower [Fintype G] (l : List G) {g : G} (hg : 0<wordCount l g) :
    2^(l.length+1) ≤ wordCount l g * 2^(Fintype.card G) :=
  (wordCount_bound l hg).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (card_le_univ (support l))))

section Finset

variable {α H : Type*} [DecidableEq α] [CommGroup H] [DecidableEq H]

def fiber (f : α → H) (S : Finset α) (g : H) : Finset (Finset α) :=
  S.powerset.filter fun U => (∏ x∈U,f x)=g

omit [DecidableEq α] in
private theorem mem_fiber (f : α → H) (S U : Finset α) (g : H) :
    U∈fiber f S g ↔ U⊆S ∧ (∏ x∈U,f x)=g := by simp [fiber]

private theorem fiber_card_insert (f : α → H) (S : Finset α) {a : α} (ha : a∉S) (g : H) :
    (fiber f (insert a S) g).card=(fiber f S g).card+(fiber f S ((f a)⁻¹*g)).card := by
  classical
  let W := fiber f S ((f a)⁻¹*g)
  let J := W.image (insert a)
  have absent {U : Finset α} (hu : U∈W) : a∉U := fun h => ha (((mem_fiber ..).mp hu).1 h)
  have eq : fiber f (insert a S) g = fiber f S g ∪ J := by
    ext U
    constructor
    · intro hu
      obtain ⟨hU,he⟩ := (mem_fiber ..).mp hu
      by_cases hm : a∈U
      · apply mem_union_right
        refine mem_image.mpr ⟨U.erase a,(mem_fiber ..).mpr ⟨?_,?_⟩,insert_erase hm⟩
        · intro p hp
          exact (mem_insert.mp (hU (mem_erase.mp hp).2)).resolve_left (mem_erase.mp hp).1
        · apply (eq_inv_mul_iff_mul_eq).mpr
          rwa [←prod_insert (notMem_erase a U),insert_erase hm]
      · exact mem_union_left _ ((mem_fiber ..).mpr ⟨fun p hp => (mem_insert.mp (hU hp)).resolve_left
          (fun heq => hm (heq ▸ hp)),he⟩)
    · intro h
      apply (mem_fiber ..).mpr
      rcases mem_union.mp h with hu|hj
      · obtain ⟨hU,he⟩ := (mem_fiber ..).mp hu
        exact ⟨hU.trans (subset_insert ..),he⟩
      · obtain ⟨V,hv,rfl⟩ := mem_image.mp hj
        obtain ⟨hV,he⟩ := (mem_fiber ..).mp hv
        exact ⟨insert_subset_insert _ hV,by rw [prod_insert (absent hv),he,mul_inv_cancel_left]⟩
  have dis : Disjoint (fiber f S g) J := disjoint_left.mpr (by
    intro U hu hj
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hj
    exact ha (((mem_fiber ..).mp hu).1 (mem_insert_self ..)))
  have count : J.card=W.card := card_image_of_injOn (by
    intro U hu V hv he
    simpa only [erase_insert (absent hu),erase_insert (absent hv)] using congrArg (fun X : Finset α=>X.erase a) he)
  rw [eq,card_union_of_disjoint dis,count]

private theorem wordCount_eq_fiber (f : α → H) (l : List α) (hl : l.Nodup) (g : H) :
    wordCount (l.map f) g=(fiber f l.toFinset g).card := by
  classical
  induction l generalizing g with
  | nil => by_cases h : g=1 <;> simp [wordCount,fiber,filter_singleton,h,eq_comm]
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    simp only [List.map_cons,wordCount,List.toFinset_cons,
      fiber_card_insert f l.toFinset (a:=a) (by simpa using h.1 : a∉l.toFinset),ih h.2]

theorem subset_product_lower [Fintype H] (f : α → H) (S : Finset α) {g : H}
    (hg : (fiber f S g).Nonempty) :
    2^(S.card+1) ≤ (fiber f S g).card*2^(Fintype.card H) := by
  have he (x : H) : wordCount (S.toList.map f) x=(fiber f S x).card := by
    simpa using wordCount_eq_fiber f S.toList S.nodup_toList x
  have h := word_subset_product_lower (S.toList.map f) ((he g).symm ▸ card_pos.mpr hg)
  simpa [he] using h

end Finset

#print axioms word_subset_product_lower
#print axioms wordCount_eq_subword_count
#print axioms subset_product_lower

end ErdosStraus.SubsetProducts

namespace ErdosStraus.BinomialShift

open Finset ErdosStraus.SubsetProducts

/-- All squarefree divisors in the residue class minus one. -/
def minusDivisors (T s : ℕ) : Finset ℕ :=
  T.divisors.filter fun d => Squarefree d ∧ s∣d+1

/-- Squarefree divisors in a prescribed invertible residue class. -/
def squarefreeResidueDivisors (T s : ℕ) (a : (ZMod s)ˣ) : Finset ℕ :=
  T.divisors.filter fun d => Squarefree d ∧ (d : ZMod s) = a

/-- Every attainable unit residue contains a fixed fraction of the squarefree
divisors supported away from the modulus. -/
theorem squarefree_residue_divisor_lower {T s D : ℕ} (a : (ZMod s)ˣ)
    (hT : 0<T) (hs : 0<s) (hsq : Squarefree D) (hd : D∣T) (hseed : (D : ZMod s) = a) :
    2^((T.primeFactors\s.primeFactors).card+1) ≤
      (squarefreeResidueDivisors T s a).card * 2^s.totient := by
  classical
  letI : NeZero s := ⟨hs.ne'⟩
  let S := T.primeFactors\s.primeFactors
  let f (p : ℕ) : (ZMod s)ˣ := if hc : p.Coprime s then ZMod.unitOfCoprime p hc else 1
  have prop {p : ℕ} (hp : p∈S) : p.Prime ∧ p.Coprime s := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact ⟨hpr,hpr.coprime_iff_not_dvd.mpr (fun d => hn (Nat.mem_primeFactors.mpr ⟨hpr,d,hs.ne'⟩))⟩
  let value (U : Finset ℕ) := ∏ p∈U,p
  have value_cast (U : Finset ℕ) (hU : U⊆S) :
      ((∏ p∈U,f p : (ZMod s)ˣ) : ZMod s) = (value U : ZMod s) := by
    rw [Units.coe_prod]
    simp only [value,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [dif_pos (prop (hU hp)).2,ZMod.coe_unitOfCoprime]
  have hcop : D.Coprime s := (ZMod.isUnit_iff_coprime D s).mp (hseed ▸ a.isUnit)
  have hsub : D.primeFactors⊆S := by
    intro p hp
    refine mem_sdiff.mpr ⟨Nat.primeFactors_mono hd hT.ne' hp,?_⟩
    exact fun h => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)) (Nat.dvd_of_mem_primeFactors h)
  let W := fiber f S a
  have hW : W.Nonempty := by
    refine ⟨D.primeFactors,(mem_filter.mpr ⟨mem_powerset.mpr hsub,?_⟩)⟩
    apply Units.ext
    rw [value_cast _ hsub, show value D.primeFactors = D from Nat.prod_primeFactors_of_squarefree hsq]
    exact hseed
  have hin {U : Finset ℕ} (hU : U∈W) := mem_powerset.mp (mem_filter.mp hU).1
  have recover {U : Finset ℕ} (hU : U∈W) :
      (value U).primeFactors=U := Nat.primeFactors_prod (fun _ hp => (prop (hin hU hp)).1)
  have inj : (W.image value).card=W.card := card_image_of_injOn
    (fun U hU V hV he => (recover hU).symm.trans ((congrArg Nat.primeFactors he).trans (recover hV)))
  have image_sub : W.image value⊆squarefreeResidueDivisors T s a := by
    intro d hd
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
    have hp {p : ℕ} (h : p∈U) := (prop (hin hU h)).1
    have dv := (prod_dvd_prod_of_subset _ T.primeFactors id ((hin hU).trans sdiff_subset)).trans
      (Nat.prod_primeFactors_dvd T)
    have sq : Squarefree (value U) := Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp' q hq hne => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp hp') (hp hq)).mpr hne))
      (fun p h => (hp h).squarefree)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,hT.ne'⟩,sq,?_⟩
    rw [←value_cast U (hin hU),(mem_filter.mp hU).2]
  have hmass := subset_product_lower f S hW
  rw [ZMod.card_units_eq_totient] at hmass
  exact hmass.trans (Nat.mul_le_mul_right _ (inj ▸ card_le_card image_sub))

/-- Specialization to the residue minus one. -/
theorem squarefree_minus_divisor_lower {T s D : ℕ} (hT : 0<T) (hs : 0<s)
    (hsq : Squarefree D) (hd : D∣T) (hminus : s∣D+1) :
    2^((T.primeFactors\s.primeFactors).card+1) ≤ (minusDivisors T s).card * 2^s.totient := by
  have equiv (d : ℕ) : (d : ZMod s) = ((-1 : (ZMod s)ˣ) : ZMod s) ↔ s∣d+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    simp [eq_neg_iff_add_eq_zero]
  have same : squarefreeResidueDivisors T s (-1) = minusDivisors T s := by
    ext d
    simp only [squarefreeResidueDivisors, minusDivisors, Finset.mem_filter, equiv]
  simpa only [same] using squarefree_residue_divisor_lower (-1) hT hs hsq hd ((equiv D).mpr hminus)

/-- Every gap admitting a squarefree seed gives a uniform fraction of all
squarefree divisors supported away from s as explicit strict completions.
Only the empty prime subset can fail strictness. -/
theorem exact_gap_fixed_fraction_of_seed {k n s T D : ℕ} (hs : 0<s) (hn : s<n) (hT : 0<T)
    (heq : k*T=n+s) (hsq : Squarefree D) (hd : D∣T) (hminus : s∣D+1) :
    HasExactRatioCluster k n s
      ((2:ℝ)^((T.primeFactors\s.primeFactors).card+1)/(2:ℝ)^s.totient -
        ((if s∣2 then 1 else 0 : ℕ):ℝ)) := by
  let W := minusDivisors T s
  have hOne : 1∈W ↔ s∣2 := by simp [W,minusDivisors,hT.ne']
  have hcard : W.card=(W.erase 1).card+(if s∣2 then 1 else 0) := by
    split
    · exact (card_erase_add_one (hOne.mpr ‹s∣2›)).symm
    · simp [erase_eq_of_notMem (fun h => ‹¬s∣2› (hOne.mp h))]
  have hbound := squarefree_minus_divisor_lower hT hs hsq hd hminus
  change _≤W.card*_ at hbound
  rw [hcard] at hbound
  refine ⟨T,hs,heq,W.erase 1,?_,?_⟩
  · apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hbound
  · intro d hmem
    obtain ⟨h1,hW⟩ := mem_erase.mp hmem
    obtain ⟨hdiv,hsq,hm⟩ := mem_filter.mp hW
    have hdiv' := Nat.mem_divisors.mp hdiv
    have hpos := Nat.pos_of_dvd_of_pos hdiv'.1 hT
    have hlarge : 1<d := by omega
    obtain ⟨y,z,hr,hz⟩ := complete_shift_ordered hn hT hlarge heq hm hdiv'.1
    exact ⟨hlarge,hsq,hdiv'.1,y,hz.symm ▸ hr⟩

#print axioms squarefree_minus_divisor_lower
#print axioms exact_gap_fixed_fraction_of_seed

end ErdosStraus.BinomialShift
