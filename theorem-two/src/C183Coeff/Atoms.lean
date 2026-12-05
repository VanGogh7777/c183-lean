/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C183Reach.Graphs
public import Mathlib.Data.Fintype.Perm

@[expose] public section


/-! Native single admissible colored atom universe. The total sequence
sum has no compatibility filter: bad projected families and repeated
occurrences vanish exactly using the physical pair factor 0. -/
namespace C183Coeff
open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X C183Dipole
noncomputable section
set_option maxHeartbeats 4500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {L : ℕ} [NeZero L]

abbrev Atom (B : Mark L) {R : ℕ} (r : R≤L) :=
  {u : Grid L×Bool // canonicalShort r u.1 ∧ separated (gridCuts u.1) (cutBonds B)}

abbrev AtomSequence (B : Mark L) {R : ℕ} (r : R≤L) (n : ℕ) :=
  Fin n→Atom B r

def atomPair {B : Mark L} {R : ℕ} {r : R≤L} (u v : Atom B r) : ℝ :=
  physicalPairFactor u.val.1 v.val.1 u.val.2 v.val.2

def sequenceGood {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ} (xs : AtomSequence B r n) : Prop :=
  ∀ i j,i≠j→separated (gridCuts (xs i).val.1) (gridCuts (xs j).val.1)

def sequenceWeight (β J t : ℝ) (a : Mark L) {B : Mark L} {R : ℕ} {r : R≤L}
    {n : ℕ} (xs : AtomSequence B r n) : ℝ :=
  (∏ i,nativeOneActivity β J t a B (xs i).val.1 (xs i).val.2) *
    ∏ i,∏ j,if i<j then atomPair (xs i) (xs j) else 1

theorem sequence_geometry_injective {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {xs : AtomSequence B r n} (good : sequenceGood xs) :
    Function.Injective (fun i=>(xs i).val.1) := by
  intro i j h
  change (xs i).val.1=(xs j).val.1 at h
  by_contra n
  have z := good i j n
  have z' : separated (gridCuts (xs i).val.1) (gridCuts (xs i).val.1) := by rwa [←h] at z
  obtain ⟨e,he⟩ := canonical_support_nonempty (xs i).property.1
  exact z' e he e he (meet_refl e)

theorem sequence_bad_weight_zero (β J t : ℝ) (a : Mark L) {B : Mark L} {R : ℕ}
    {r : R≤L} {n : ℕ} {xs : AtomSequence B r n} (bad : ¬sequenceGood xs) :
    sequenceWeight β J t a xs=0 := by
  have witness : ∃ i j : Fin n, i<j ∧
      ¬separated (gridCuts (xs i).val.1) (gridCuts (xs j).val.1) := by
    by_contra none
    apply bad
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · by_contra no
      exact none ⟨i,j,lt,no⟩
    · apply separated_symm
      by_contra no
      exact none ⟨j,i,gt,no⟩
  obtain ⟨i,j,lt,no⟩ := witness
  have fj : (if i<j then atomPair (xs i) (xs j) else (1:ℝ))=0 := by
    simp [lt,atomPair,physicalPairFactor,no]
  have fi : (∏ k,if i<k then atomPair (xs i) (xs k) else 1)=0 :=
    Finset.prod_eq_zero (mem_univ j) fj
  have fp : (∏ l,∏ k,if l<k then atomPair (xs l) (xs k) else 1)=0 :=
    Finset.prod_eq_zero (mem_univ i) fi
  unfold sequenceWeight
  rw [fp,mul_zero]

theorem sequence_repeated_physical_weight_zero (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ} {xs : AtomSequence B r n}
    {i j : Fin n} (different : i≠j) (same : (xs i).val.1=(xs j).val.1) :
    sequenceWeight β J t a xs=0 :=
  sequence_bad_weight_zero β J t a (fun good=>different (sequence_geometry_injective good same))

abbrev FamilyAtLength (B : Mark L) {R : ℕ} (r : R≤L) (n : ℕ) :=
  {F : Finset (Grid L) // Compatible B r F ∧ F.card=n}

abbrev OrderedCode (B : Mark L) {R : ℕ} (r : R≤L) (n : ℕ) :=
  Σ F : FamilyAtLength B r n, (Fin n≃↥F.val)×(↥F.val→Bool)

def sequenceOfCode {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (code : OrderedCode B r n) : AtomSequence B r n :=
  fun i=>⟨((code.2.1 i).val,code.2.2 (code.2.1 i)),
    code.1.property.1.canonical _ (code.2.1 i).property,
    code.1.property.1.clearLong _ (code.2.1 i).property⟩

theorem sequence_of_code_good {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (code : OrderedCode B r n) : sequenceGood (sequenceOfCode code) := by
  intro i j ne
  exact code.1.property.1.separatedPair _ (code.2.1 i).property _ (code.2.1 j).property
    (fun eq=>ne (code.2.1.injective (Subtype.ext eq)))

def sequenceFamily {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (xs : AtomSequence B r n) : Finset (Grid L) :=
  univ.image (fun i=>(xs i).val.1)

theorem sequence_family_of_code {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (c : OrderedCode B r n) : sequenceFamily (sequenceOfCode c)=c.1.val := by
  ext u
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (c.2.1 i).property
  · intro hu
    exact mem_image.mpr ⟨c.2.1.symm ⟨u,hu⟩,mem_univ _,by
      change (c.2.1 (c.2.1.symm ⟨u,hu⟩)).val=u
      rw [c.2.1.apply_symm_apply]⟩

theorem sequence_family_compatible {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {xs : AtomSequence B r n} (good : sequenceGood xs) :
    Compatible B r (sequenceFamily xs) := by
  constructor
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (xs i).property.1
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact good i j (fun eq=>ne (congrArg (fun k=>(xs k).val.1) eq))
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact (xs i).property.2

def sequenceFamilyEquiv {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {xs : AtomSequence B r n} (good : sequenceGood xs) : Fin n≃↥(sequenceFamily xs) :=
  Equiv.ofBijective (fun i=>⟨(xs i).val.1,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨fun i j e=>sequence_geometry_injective good (congrArg Subtype.val e),by
      intro u
      obtain ⟨i,_,eq⟩ := mem_image.mp u.property
      exact ⟨i,Subtype.ext eq⟩⟩

theorem sequence_family_card {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {xs : AtomSequence B r n} (good : sequenceGood xs) : (sequenceFamily xs).card=n := by
  have c := Fintype.card_congr (sequenceFamilyEquiv good)
  simpa using c.symm

def codeFromSequence {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (ys : {xs : AtomSequence B r n // sequenceGood xs}) : OrderedCode B r n :=
  ⟨⟨sequenceFamily ys.val,sequence_family_compatible ys.property,sequence_family_card ys.property⟩,
    sequenceFamilyEquiv ys.property,fun u=>(ys.val ((sequenceFamilyEquiv ys.property).symm u)).val.2⟩

theorem sequence_decode_recovers_list {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (ys : {xs : AtomSequence B r n // sequenceGood xs}) :
    sequenceOfCode (codeFromSequence ys)=ys.val := by
  funext i
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change (ys.val ((sequenceFamilyEquiv ys.property).symm (sequenceFamilyEquiv ys.property i))).val.2=_
    rw [Equiv.symm_apply_apply]

theorem code_of_sequence_injective {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ} :
    Function.Injective (sequenceOfCode (B:=B) (r:=r) (n:=n)) := by
  rintro ⟨F,e,σ⟩ ⟨G,f,τ⟩ h
  have fg : F=G := by
    apply Subtype.ext
    exact (sequence_family_of_code ⟨F,e,σ⟩).symm.trans
      ((congrArg sequenceFamily h).trans (sequence_family_of_code ⟨G,f,τ⟩))
  subst G
  have ef : e=f := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrArg (fun xs : AtomSequence B r n=>(xs i).val.1) h
  subst f
  have st : σ=τ := by
    funext u
    have q := congrArg (fun xs : AtomSequence B r n=>(xs (e.symm u)).val.2) h
    change σ (e (e.symm u))=τ (e (e.symm u)) at q
    simpa only [Equiv.apply_symm_apply] using q
  subst τ
  rfl

def orderedCodeEquiv {B : Mark L} {R : ℕ} (r : R≤L) (n : ℕ) :
    OrderedCode B r n≃{xs : AtomSequence B r n // sequenceGood xs} :=
  Equiv.ofBijective (fun c=>⟨sequenceOfCode c,sequence_of_code_good c⟩)
    ⟨fun _ _ eq=>code_of_sequence_injective (congrArg Subtype.val eq),by
      intro ys
      exact ⟨codeFromSequence ys,Subtype.ext (sequence_decode_recovers_list ys)⟩⟩

end
end C183Coeff
