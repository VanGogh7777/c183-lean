/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C183Coeff.Factorial
public import Mathlib.Data.Finset.Sort

@[expose] public section


/-! Exact finite connected-component decomposition of the literal
ranked occurrence graphs. Each global graph is the disjoint union
of one connected graph in each generated EqvGen block. The identities
are finite and neither take logarithms nor bound absolute clusters. -/
namespace C183Coeff
open Classical Finset C183Cold C183Walls C183Skeleton C183Color C183Compat C183Reach C183X C183Dipole
noncomputable section
set_option maxHeartbeats 7000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev IndexEdge (n : ℕ) := Fin n×Fin n

def graphPartition {n : ℕ} (E : Finset (IndexEdge n)) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (fun i j=>(i,j)∈E)

def blockId {n : ℕ} (P : Setoid (Fin n)) (i : Fin n) : Quotient P :=
  Quotient.mk P i

theorem block_id_iff {n : ℕ} (P : Setoid (Fin n)) (i j : Fin n) :
    blockId P i=blockId P j ↔ P.r i j :=
  ⟨Quotient.exact,Quotient.sound⟩

def blockEdges {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) : Finset (IndexEdge n) :=
  (indexEdges n).filter (fun e=>blockId P e.1=c ∧ blockId P e.2=c)

abbrev ConnectedBlock {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :=
  {E : Finset (IndexEdge n) // E⊆blockEdges P c ∧
    ∀ i j,blockId P i=c→blockId P j=c→Relation.EqvGen (fun a b=>(a,b)∈E) i j}

abbrev ExactPartitionGraphs {n : ℕ} (P : Setoid (Fin n)) :=
  {E : Finset (IndexEdge n) // E⊆indexEdges n ∧ graphPartition E=P}

local instance blockQuotFintype {n : ℕ} (P : Setoid (Fin n)) : Fintype (Quotient P) :=
  Fintype.ofFinite _

theorem original_graph_edge_same_block {n : ℕ} {P : Setoid (Fin n)} {E : Finset (IndexEdge n)}
    (h : graphPartition E=P) {i j : Fin n}
    (reach : Relation.EqvGen (fun a b=>(a,b)∈E) i j) : blockId P i=blockId P j := by
  have rel : (graphPartition E).r i j := reach
  rw [h] at rel
  exact (block_id_iff P i j).mpr rel

def restrictGraph {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) (E : Finset (IndexEdge n)) :
    Finset (IndexEdge n) :=
  E.filter (fun e=>blockId P e.1=c)

theorem connected_restriction_of_actual_graph {n : ℕ} {P : Setoid (Fin n)} (G : ExactPartitionGraphs P)
    (c : Quotient P) : (restrictGraph P c G.val)⊆blockEdges P c ∧
      ∀ i j,blockId P i=c→blockId P j=c→
        Relation.EqvGen (fun a b=>(a,b)∈restrictGraph P c G.val) i j := by
  constructor
  · intro e h
    obtain ⟨he,ce⟩ := mem_filter.mp h
    have same := original_graph_edge_same_block G.property.2 (Relation.EqvGen.rel _ _ he)
    exact mem_filter.mpr ⟨G.property.1 he,ce,same.symm.trans ce⟩
  · intro i j ic jc
    have rel : P.r i j := (block_id_iff _ _ _).mp (ic.trans jc.symm)
    have h : (graphPartition G.val).r i j := G.property.2.symm ▸ rel
    change Relation.EqvGen (fun a b=>(a,b)∈G.val) i j at h
    have carry {a b : Fin n} (p : Relation.EqvGen (fun x y=>(x,y)∈G.val) a b) :
        blockId P a=c→blockId P b=c ∧
          Relation.EqvGen (fun x y=>(x,y)∈restrictGraph P c G.val) a b := by
      induction p with
      | rel a b hb =>
        intro ca
        have cb := (original_graph_edge_same_block G.property.2
          (Relation.EqvGen.rel _ _ hb)).symm.trans ca
        exact ⟨cb,.rel _ _ (mem_filter.mpr ⟨hb,ca⟩)⟩
      | refl a => intro ca; exact ⟨ca,.refl _⟩
      | symm a b ab ih =>
        intro cb
        have e := original_graph_edge_same_block G.property.2 ab
        exact ⟨e.trans cb,.symm _ _ (ih (e.trans cb)).2⟩
      | trans a b d ab bd ih1 ih2 =>
        intro ca
        obtain ⟨cb,p1⟩ := ih1 ca
        obtain ⟨cd,p2⟩ := ih2 cb
        exact ⟨cd,.trans _ _ _ p1 p2⟩
    exact (carry h ic).2

def restrictToBlocks {n : ℕ} {P : Setoid (Fin n)} (G : ExactPartitionGraphs P) :
    (c : Quotient P)→ConnectedBlock P c :=
  fun c=>⟨restrictGraph P c G.val,connected_restriction_of_actual_graph G c⟩

def unionBlockGraphs {n : ℕ} {P : Setoid (Fin n)} (Gs : (c : Quotient P)→ConnectedBlock P c) :
    Finset (IndexEdge n) :=
  univ.biUnion (fun c=>(Gs c).val)

theorem union_of_connected_blocks_exact {n : ℕ} {P : Setoid (Fin n)}
    (Gs : (c : Quotient P)→ConnectedBlock P c) :
    unionBlockGraphs Gs⊆indexEdges n ∧ graphPartition (unionBlockGraphs Gs)=P := by
  constructor
  · intro e he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact (mem_filter.mp ((Gs c).property.1 hc)).1
  · ext i j
    change Relation.EqvGen (fun a b=>(a,b)∈unionBlockGraphs Gs) i j ↔ P.r i j
    constructor
    · intro p
      induction p with
      | rel i j h =>
        obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
        have k := (mem_filter.mp ((Gs c).property.1 hc)).2
        exact (block_id_iff P i j).mp (k.1.trans k.2.symm)
      | refl i => exact P.refl i
      | symm _ _ _ ih => exact P.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact P.trans ih1 ih2
    · intro h
      let c := blockId P i
      have m : blockId P j=c := ((block_id_iff _ _ _).mpr h).symm
      have z := (Gs c).property.2 i j rfl m
      exact Relation.EqvGen.mono (fun _ _ e=>mem_biUnion.mpr ⟨c,mem_univ _,e⟩) i j z

def assembleConnectedBlocks {n : ℕ} {P : Setoid (Fin n)}
    (Gs : (c : Quotient P)→ConnectedBlock P c) : ExactPartitionGraphs P :=
  ⟨unionBlockGraphs Gs,union_of_connected_blocks_exact Gs⟩

theorem connected_blocks_restriction_inverse {n : ℕ} {P : Setoid (Fin n)}
    (Gs : (c : Quotient P)→ConnectedBlock P c) (c : Quotient P) :
    restrictToBlocks (assembleConnectedBlocks Gs) c=Gs c := by
  apply Subtype.ext
  ext e
  constructor
  · intro m
    obtain ⟨inAll,first⟩ := mem_filter.mp m
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp inAll
    have dc := (mem_filter.mp ((Gs d).property.1 hd)).2.1
    have cd := first.symm.trans dc
    exact cd.symm ▸ hd
  · intro m
    have first := (mem_filter.mp ((Gs c).property.1 m)).2.1
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c,mem_univ _,m⟩,first⟩

theorem connected_blocks_assembly_inverse {n : ℕ} {P : Setoid (Fin n)}
    (G : ExactPartitionGraphs P) :
    assembleConnectedBlocks (restrictToBlocks G)=G := by
  apply Subtype.ext
  ext e
  constructor
  · intro he
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hc).1
  · intro he
    exact mem_biUnion.mpr ⟨blockId P e.1,mem_univ _,mem_filter.mpr ⟨he,rfl⟩⟩

def exactGraphComponentsEquiv {n : ℕ} (P : Setoid (Fin n)) :
    ExactPartitionGraphs P ≃ ((c : Quotient P)→ConnectedBlock P c) where
  toFun := restrictToBlocks
  invFun := assembleConnectedBlocks
  left_inv := connected_blocks_assembly_inverse
  right_inv Gs := funext (connected_blocks_restriction_inverse Gs)

theorem distinct_blocks_disjoint_edges {n : ℕ} {P : Setoid (Fin n)}
    (Gs : (c : Quotient P)→ConnectedBlock P c) :
    (↑(univ : Finset (Quotient P)) : Set (Quotient P)).PairwiseDisjoint (fun c=>(Gs c).val) := by
  intro c _ d _ ne
  apply Finset.disjoint_left.mpr
  intro e ec ed
  have a := (mem_filter.mp ((Gs c).property.1 ec)).2.1
  have b := (mem_filter.mp ((Gs d).property.1 ed)).2.1
  exact ne (a.symm.trans b)

theorem exact_signed_partition_graph_weight {n : ℕ} (P : Setoid (Fin n))
    (f : IndexEdge n→ℝ) :
    (∑ G : ExactPartitionGraphs P,∏ e∈G.val,f e)=
      ∏ c : Quotient P,∑ H : ConnectedBlock P c,∏ e∈H.val,f e := by
  let e := (exactGraphComponentsEquiv P).symm
  rw [←e.sum_comp (fun G=>∏ k∈G.val,f k),Fintype.prod_sum]
  apply sum_congr rfl
  intro Gs _
  change (∏ k∈unionBlockGraphs Gs,f k)=_
  unfold unionBlockGraphs
  rw [prod_biUnion (distinct_blocks_disjoint_edges Gs)]

local instance finiteOccurrenceSetoid (n : ℕ) : Finite (Setoid (Fin n)) :=
  Finite.of_injective (fun P : Setoid (Fin n)=>fun (i j : Fin n)=>if P.r i j then true else false)
    (by
      intro P Q e
      ext i j
      have q := congrFun (congrFun e i) j
      constructor
      · intro p
        by_contra h
        simp [p,h] at q
      · intro p
        by_contra h
        simp [p,h] at q)

local instance allOccurrencePartitions (n : ℕ) : Fintype (Setoid (Fin n)) :=
  Fintype.ofFinite _

theorem signed_graph_sum_exact_connected_decomposition (n : ℕ) (f : IndexEdge n→ℝ) :
    (∑ E∈(indexEdges n).powerset,∏ e∈E,f e)=
      ∑ P : Setoid (Fin n),∏ c : Quotient P,∑ H : ConnectedBlock P c,∏ e∈H.val,f e := by
  simp_rw [←exact_signed_partition_graph_weight]
  have convert (P : Setoid (Fin n)) :
      (∑ G : ExactPartitionGraphs P,∏ e∈G.val,f e)=
        ∑ E∈((indexEdges n).powerset.filter (fun E=>graphPartition E=P)),∏ e∈E,f e := by
    symm
    apply sum_subtype
    intro E
    simp
  simp_rw [convert]
  symm
  exact sum_fiberwise_of_maps_to (fun _ _=>mem_univ _) _

variable {L : ℕ} [NeZero L]

theorem exact_native_factorial_connected_graph_coefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) (n : ℕ) :
    nativeSequenceCoefficient β J t a B r n=
      (∑ xs : AtomSequence B r n,
        (∏ i,nativeOneActivity β J t a B (xs i).val.1 (xs i).val.2)*
          ∑ P : Setoid (Fin n),∏ c : Quotient P,
            ∑ H : ConnectedBlock P c,∏ e∈H.val,nativeEdgeMayer xs e)/(Nat.factorial n:ℝ) := by
  unfold nativeSequenceCoefficient
  simp_rw [atom_label_graph_expansion,signed_graph_sum_exact_connected_decomposition]

def occupiedBlock {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) : Finset (Fin n) :=
  univ.filter (fun i=>blockId P i=c)

theorem mem_occupied_block {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) (i : Fin n) :
    i∈occupiedBlock P c ↔ blockId P i=c := by
  simp [occupiedBlock]

def blockLabelEquiv {n : ℕ} (P : Setoid (Fin n)) (A : Type*) :
    (Fin n→A)≃((c : Quotient P)→↥(occupiedBlock P c)→A) where
  toFun xs := fun _ i=>xs i.val
  invFun ys := fun i=>ys (blockId P i) ⟨i,(mem_occupied_block P _ _).mpr rfl⟩
  left_inv _ := rfl
  right_inv ys := by
    funext c i
    obtain ⟨i,hi⟩ := i
    have hc := (mem_occupied_block P c i).mp hi
    subst c
    rfl

theorem lifted_label_at_block {n : ℕ} {A : Type*} {P : Setoid (Fin n)}
    (ys : (c : Quotient P)→↥(occupiedBlock P c)→A) {c : Quotient P} {i : Fin n}
    (h : blockId P i=c) :
    (blockLabelEquiv P A).symm ys i=ys c ⟨i,(mem_occupied_block P c i).mpr h⟩ := by
  subst c
  rfl

def atomWeight (β J t : ℝ) (a : Mark L) {B : Mark L} {R : ℕ} {r : R≤L}
    (u : Atom B r) : ℝ :=
  nativeOneActivity β J t a B u.val.1 u.val.2

def localEdgeMayer {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {P : Setoid (Fin n)} {c : Quotient P} (ys : ↥(occupiedBlock P c)→Atom B r)
    (e : IndexEdge n) : ℝ :=
  if h : blockId P e.1=c ∧ blockId P e.2=c then
    atomPair (ys ⟨e.1,(mem_occupied_block P c e.1).mpr h.1⟩)
      (ys ⟨e.2,(mem_occupied_block P c e.2).mpr h.2⟩)-1 else 0

theorem block_edge_has_exact_local_mayer {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {P : Setoid (Fin n)} (ys : (c : Quotient P)→↥(occupiedBlock P c)→Atom B r)
    {c : Quotient P} {e : IndexEdge n} (he : e∈blockEdges P c) :
    nativeEdgeMayer ((blockLabelEquiv P (Atom B r)).symm ys) e=localEdgeMayer (ys c) e := by
  have h := (mem_filter.mp he).2
  unfold nativeEdgeMayer localEdgeMayer
  rw [dite_eq_left h,lifted_label_at_block ys h.1,lifted_label_at_block ys h.2]

def localConnectedLabelWeight (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    {P : Setoid (Fin n)} {c : Quotient P} (ys : ↥(occupiedBlock P c)→Atom B r) : ℝ :=
  (∏ i : ↥(occupiedBlock P c),atomWeight β J t a (ys i)) *
    ∑ H : ConnectedBlock P c,∏ e∈H.val,localEdgeMayer ys e

def blockConnectedMass (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R≤L)
    {n : ℕ} {P : Setoid (Fin n)} (c : Quotient P) : ℝ :=
  ∑ ys : ↥(occupiedBlock P c)→Atom B r,localConnectedLabelWeight β J t a ys

theorem occurrence_vertex_lift_factor (β J t : ℝ) (a : Mark L)
    {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ} (P : Setoid (Fin n))
    (ys : (c : Quotient P)→↥(occupiedBlock P c)→Atom B r) :
    (∏ i,atomWeight β J t a ((blockLabelEquiv P (Atom B r)).symm ys i))=
      ∏ c : Quotient P,∏ i : ↥(occupiedBlock P c),atomWeight β J t a (ys c i) := by
  let f (i : Fin n) := atomWeight β J t a ((blockLabelEquiv P (Atom B r)).symm ys i)
  change (∏ i,f i)=_
  have q := prod_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=blockId P)
    (fun _ _=>mem_univ _) f
  rw [←q]
  apply prod_congr rfl
  intro c _
  change (∏ i∈occupiedBlock P c,f i)=_
  rw [prod_subtype (occupiedBlock P c) (fun _=>Iff.rfl) f]
  apply prod_congr rfl
  intro i _
  unfold f
  rw [lifted_label_at_block ys ((mem_occupied_block P c i.val).mp i.property)]

theorem native_labels_factor_over_exact_connected_blocks (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) {n : ℕ} (P : Setoid (Fin n)) :
    (∑ xs : AtomSequence B r n,
      (∏ i,atomWeight β J t a (xs i)) *
        ∏ c : Quotient P,∑ H : ConnectedBlock P c,∏ e∈H.val,nativeEdgeMayer xs e)=
      ∏ c : Quotient P,blockConnectedMass β J t a B r c := by
  let e := (blockLabelEquiv P (Atom B r)).symm
  rw [←e.sum_comp (fun xs=>(∏ i,atomWeight β J t a (xs i))*
    ∏ c : Quotient P,∑ H : ConnectedBlock P c,∏ k∈H.val,nativeEdgeMayer xs k)]
  unfold blockConnectedMass
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro ys _
  change (∏ i,atomWeight β J t a ((blockLabelEquiv P (Atom B r)).symm ys i)) *
      (∏ c : Quotient P,∑ H : ConnectedBlock P c,∏ k∈H.val,
        nativeEdgeMayer ((blockLabelEquiv P (Atom B r)).symm ys) k)=_
  rw [occurrence_vertex_lift_factor β J t a P ys]
  unfold localConnectedLabelWeight
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro c _
  congr 1
  apply sum_congr rfl
  intro H _
  apply prod_congr rfl
  intro k hk
  exact block_edge_has_exact_local_mayer ys (H.property.1 hk)

theorem native_factorial_exact_labeled_connected_mass (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) (n : ℕ) :
    nativeSequenceCoefficient β J t a B r n=
      (∑ P : Setoid (Fin n),∏ c : Quotient P,blockConnectedMass β J t a B r c)/(Nat.factorial n:ℝ) := by
  rw [exact_native_factorial_connected_graph_coefficient]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  exact native_labels_factor_over_exact_connected_blocks β J t a B r P

abbrev WholeConnected (n : ℕ) :=
  {E : Finset (IndexEdge n) // E⊆indexEdges n ∧
    ∀ i j : Fin n,Relation.EqvGen (fun a b=>(a,b)∈E) i j}

def standardBlockOrder {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    Fin (occupiedBlock P c).card ≃o ↥(occupiedBlock P c) :=
  (occupiedBlock P c).orderIsoOfFin rfl

def standardBlockEmbedding {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    Fin (occupiedBlock P c).card ↪ Fin n :=
  (standardBlockOrder P c).toEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩

def standardEdgeEmbedding {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    IndexEdge (occupiedBlock P c).card ↪ IndexEdge n :=
  (standardBlockEmbedding P c).prodMap (standardBlockEmbedding P c)

theorem standard_edge_exact_available {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P)
    (e : IndexEdge (occupiedBlock P c).card) :
    standardEdgeEmbedding P c e∈blockEdges P c ↔ e∈indexEdges (occupiedBlock P c).card := by
  have m (i : Fin (occupiedBlock P c).card) :
      blockId P (standardBlockEmbedding P c i)=c :=
    (mem_occupied_block P c _).mp ((standardBlockOrder P c) i).property
  unfold blockEdges indexEdges
  simp only [mem_filter,mem_univ,true_and]
  change ((standardBlockEmbedding P c e.1 < standardBlockEmbedding P c e.2) ∧
    blockId P (standardBlockEmbedding P c e.1)=c ∧ blockId P (standardBlockEmbedding P c e.2)=c) ↔ _
  simp only [m,and_true]
  exact (standardBlockOrder P c).lt_iff_lt

theorem standard_edge_cover {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P)
    {e : IndexEdge n} (he : e∈blockEdges P c) :
    ∃ d,standardEdgeEmbedding P c d=e := by
  let iso := standardBlockOrder P c
  have h := (mem_filter.mp he).2
  let i : ↥(occupiedBlock P c) := ⟨e.1,(mem_occupied_block P c e.1).mpr h.1⟩
  let j : ↥(occupiedBlock P c) := ⟨e.2,(mem_occupied_block P c e.2).mpr h.2⟩
  refine ⟨(iso.symm i,iso.symm j),?_⟩
  apply Prod.ext
  · change (iso (iso.symm i)).val=e.1
    rw [iso.apply_symm_apply]
  · change (iso (iso.symm j)).val=e.2
    rw [iso.apply_symm_apply]

def standardMapConnected {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P)
    (G : WholeConnected (occupiedBlock P c).card) : ConnectedBlock P c := by
  refine ⟨G.val.map (standardEdgeEmbedding P c),?_,?_⟩
  · intro k hk
    obtain ⟨e,he,rfl⟩ := mem_map.mp hk
    exact (standard_edge_exact_available P c _).mpr (G.property.1 he)
  · intro i j hi hj
    let x := (standardBlockOrder P c).symm ⟨i,(mem_occupied_block _ _ _).mpr hi⟩
    let y := (standardBlockOrder P c).symm ⟨j,(mem_occupied_block _ _ _).mpr hj⟩
    have xi : standardBlockEmbedding P c x=i := by
      change ((standardBlockOrder P c) ((standardBlockOrder P c).symm _)).val=i
      rw [OrderIso.apply_symm_apply]
    have yj : standardBlockEmbedding P c y=j := by
      change ((standardBlockOrder P c) ((standardBlockOrder P c).symm _)).val=j
      rw [OrderIso.apply_symm_apply]
    have lift {a b : Fin (occupiedBlock P c).card}
        (p : Relation.EqvGen (fun i j=>(i,j)∈G.val) a b) :
        Relation.EqvGen (fun i j=>(i,j)∈G.val.map (standardEdgeEmbedding P c))
          (standardBlockEmbedding P c a) (standardBlockEmbedding P c b) := by
      induction p with
      | rel a b h => exact .rel _ _ (mem_map.mpr ⟨(a,b),h,rfl⟩)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    exact xi ▸ yj ▸ lift (G.property.2 x y)

def standardPullConnected {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P)
    (H : ConnectedBlock P c) : WholeConnected (occupiedBlock P c).card := by
  refine ⟨(indexEdges (occupiedBlock P c).card).filter
    (fun e=>standardEdgeEmbedding P c e∈H.val),?_,?_⟩
  · exact filter_subset _ _
  · let iso := standardBlockOrder P c
    have stay {a b : Fin n} (p : Relation.EqvGen (fun i j=>(i,j)∈H.val) a b) :
        blockId P a=c ↔ blockId P b=c := by
      induction p with
      | rel _ _ he =>
        obtain ⟨ca,cb⟩ := (mem_filter.mp (H.property.1 he)).2
        exact ⟨fun _=>cb,fun _=>ca⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have pull {a b : Fin n} (p : Relation.EqvGen (fun i j=>(i,j)∈H.val) a b) :
        ∀ ca : blockId P a=c,∀ cb : blockId P b=c,
        Relation.EqvGen (fun i j=>(i,j)∈(indexEdges (occupiedBlock P c).card).filter
          (fun e=>standardEdgeEmbedding P c e∈H.val))
          (iso.symm ⟨a,(mem_occupied_block P c a).mpr ca⟩)
          (iso.symm ⟨b,(mem_occupied_block P c b).mpr cb⟩) := by
      induction p with
      | rel a b he =>
        intro ca cb
        let x := iso.symm ⟨a,(mem_occupied_block P c a).mpr ca⟩
        let y := iso.symm ⟨b,(mem_occupied_block P c b).mpr cb⟩
        have eq : standardEdgeEmbedding P c (x,y)=(a,b) := by
          apply Prod.ext
          · change (iso (iso.symm _)).val=a
            rw [iso.apply_symm_apply]
          · change (iso (iso.symm _)).val=b
            rw [iso.apply_symm_apply]
        have allowed := (standard_edge_exact_available P c (x,y)).mp (eq.symm ▸ H.property.1 he)
        exact .rel _ _ (mem_filter.mpr ⟨allowed,eq.symm ▸ he⟩)
      | refl => intro _ _; exact .refl _
      | symm _ _ _ ih => intro ca cb; exact .symm _ _ (ih cb ca)
      | trans a b d ab bd ih1 ih2 =>
        intro ca cd
        have cb := (stay ab).mp ca
        exact .trans _ _ _ (ih1 ca cb) (ih2 cb cd)
    intro i j
    have hi := (mem_occupied_block P c _).mp (iso i).property
    have hj := (mem_occupied_block P c _).mp (iso j).property
    have reach := pull (H.property.2 _ _ hi hj) hi hj
    change Relation.EqvGen _ (iso.symm (iso i)) (iso.symm (iso j)) at reach
    simpa only [iso.symm_apply_apply] using reach

def standardConnectedEquiv {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    WholeConnected (occupiedBlock P c).card≃ConnectedBlock P c where
  toFun := standardMapConnected P c
  invFun := standardPullConnected P c
  left_inv G := by
    apply Subtype.ext
    ext e
    change e∈(indexEdges (occupiedBlock P c).card).filter
      (fun k=>standardEdgeEmbedding P c k∈G.val.map (standardEdgeEmbedding P c))↔e∈G.val
    simp only [mem_filter,mem_map,Function.Embedding.injective]
    exact ⟨fun h=>by
      obtain ⟨_,d,hd,eq⟩ := h
      exact (standardEdgeEmbedding P c).injective eq ▸ hd,
      fun h=>⟨G.property.1 h,e,h,rfl⟩⟩
  right_inv H := by
    apply Subtype.ext
    ext e
    change e∈((indexEdges (occupiedBlock P c).card).filter
      (fun k=>standardEdgeEmbedding P c k∈H.val)).map (standardEdgeEmbedding P c)↔e∈H.val
    constructor
    · intro h
      obtain ⟨d,hd,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hd).2
    · intro h
      obtain ⟨d,de⟩ := standard_edge_cover P c (H.property.1 h)
      exact mem_map.mpr ⟨d,mem_filter.mpr
        ⟨(standard_edge_exact_available P c d).mp (de.symm ▸ H.property.1 h),de.symm ▸ h⟩,de⟩

def standardBlockLabels {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) (A : Type*) :
    (Fin (occupiedBlock P c).card→A)≃(↥(occupiedBlock P c)→A) where
  toFun xs := fun v=>xs ((standardBlockOrder P c).symm v)
  invFun ys := fun i=>ys ((standardBlockOrder P c) i)
  left_inv xs := by
    funext i
    simp
  right_inv ys := by
    funext v
    simp

theorem standard_block_not_empty {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    0<(occupiedBlock P c).card := by
  obtain ⟨i,ic⟩ := Quotient.exists_rep c
  exact card_pos.mpr ⟨i,(mem_occupied_block _ _ _).mpr ic⟩

theorem standard_edge_mayer_agrees {B : Mark L} {R : ℕ} {r : R≤L} {n : ℕ}
    (P : Setoid (Fin n)) (c : Quotient P)
    (xs : AtomSequence B r (occupiedBlock P c).card) (e : IndexEdge (occupiedBlock P c).card) :
    localEdgeMayer (standardBlockLabels P c (Atom B r) xs) (standardEdgeEmbedding P c e)=
      nativeEdgeMayer xs e := by
  let iso := standardBlockOrder P c
  have a := (mem_occupied_block P c (iso e.1).val).mp (iso e.1).property
  have b := (mem_occupied_block P c (iso e.2).val).mp (iso e.2).property
  unfold localEdgeMayer
  rw [dite_eq_left (show blockId P (standardEdgeEmbedding P c e).1=c ∧
    blockId P (standardEdgeEmbedding P c e).2=c from ⟨a,b⟩)]
  change atomPair (xs (iso.symm (iso e.1))) (xs (iso.symm (iso e.2)))-1=nativeEdgeMayer xs e
  simp [nativeEdgeMayer,iso]

def standardConnectedMass (β J t : ℝ) (a B : Mark L) {R : ℕ} (r : R≤L) (k : ℕ) : ℝ :=
  if k=0 then 0 else
    ∑ xs : AtomSequence B r k,
      (∏ i,atomWeight β J t a (xs i))*
        ∑ E : WholeConnected k,∏ e∈E.val,nativeEdgeMayer xs e

theorem actual_block_mass_depends_only_on_cardinality (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) {n : ℕ} (P : Setoid (Fin n)) (c : Quotient P) :
    blockConnectedMass β J t a B r c=
      standardConnectedMass β J t a B r (occupiedBlock P c).card := by
  let labels := standardBlockLabels P c (Atom B r)
  let edges := standardConnectedEquiv P c
  unfold blockConnectedMass standardConnectedMass
  rw [ite_eq_right (standard_block_not_empty P c).ne',
      ←labels.sum_comp (fun ys=>localConnectedLabelWeight β J t a ys)]
  apply sum_congr rfl
  intro xs _
  unfold localConnectedLabelWeight
  congr 1
  · let f (v : ↥(occupiedBlock P c)) := atomWeight β J t a (labels xs v)
    change (∏ v,f v)=_
    rw [←(standardBlockOrder P c).toEquiv.prod_comp f]
    apply prod_congr rfl
    intro i _
    unfold f
    change atomWeight β J t a (xs ((standardBlockOrder P c).symm ((standardBlockOrder P c) i)))=_
    rw [OrderIso.symm_apply_apply]
  · rw [←edges.sum_comp (fun H=>∏ e∈H.val,localEdgeMayer (labels xs) e)]
    apply sum_congr rfl
    intro G _
    change (∏ e∈G.val.map (standardEdgeEmbedding P c),localEdgeMayer (labels xs) e)=_
    rw [prod_map]
    exact prod_congr rfl (fun e _=>standard_edge_mayer_agrees P c xs e)

theorem native_exact_partition_connected_cardinal_coefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) (n : ℕ) :
    nativeSequenceCoefficient β J t a B r n=
      (∑ P : Setoid (Fin n),∏ c : Quotient P,
        standardConnectedMass β J t a B r (occupiedBlock P c).card)/(Nat.factorial n:ℝ) := by
  rw [native_factorial_exact_labeled_connected_mass]
  simp_rw [actual_block_mass_depends_only_on_cardinality]

theorem native_empty_occurrence_coefficient (β J t : ℝ) (a B : Mark L)
    {R : ℕ} (r : R≤L) : nativeSequenceCoefficient β J t a B r 0=1 := by
  unfold nativeSequenceCoefficient sequenceWeight
  simp

end
end C183Coeff
