/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C183Fair.Character

@[expose] public section


/-! Each native cubic term has a unique physical square and missing corner.
No non-wrapping chart is assumed on the torus. -/
namespace C183Fair
open Classical Finset C183Dipole C183Gradient C183Screened C183Cold C183X
noncomputable section
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable {L : ℕ} [NeZero L]

abbrev Corner := Bool×Bool

def physicalCorner (p : Site L) (k : Corner) : Site L :=
  (if k.1 then p.1 else p.1-1, if k.2 then p.2+1 else p.2)

def physicalTriple (p : Site L) (k : Corner) : Finset (Site L) :=
  (univ.erase k).image (physicalCorner p)

theorem true_physical_corner_injective (L3 : 3≤L) (p : Site L) :
    Function.Injective (physicalCorner p) := by
  have e1 := step_one_nonzero (L:=L) L3
  have x : p.1-1≠p.1 := by rw [sub_eq_add_neg]; exact add_ne_left.mpr (neg_ne_zero.mpr e1)
  have y : p.2+1≠p.2 := add_ne_left.mpr e1
  intro k l eq
  obtain ⟨k1,k2⟩ := k
  obtain ⟨l1,l2⟩ := l
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  have u : k1=l1 := by cases k1 <;> cases l1 <;> simp_all [physicalCorner,Ne.symm x]
  have v : k2=l2 := by cases k2 <;> cases l2 <;> simp_all [physicalCorner,Ne.symm y]
  exact Prod.ext u v

theorem physical_triple_corner_iff (L3 : 3≤L) (p : Site L) (k j : Corner) :
    physicalCorner p j∈physicalTriple p k ↔ j≠k := by
  unfold physicalTriple
  constructor
  · intro h
    obtain ⟨z,hz,e⟩ := mem_image.mp h
    have zj := true_physical_corner_injective L3 p e
    exact zj ▸ (mem_erase.mp hz).1
  · intro h
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem physical_triple_count_three (L3 : 3≤L) (p : Site L) (k : Corner) :
    (physicalTriple p k).card=3 := by
  unfold physicalTriple
  rw [card_image_of_injective _ (true_physical_corner_injective L3 p),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,Fintype.card_bool]

private theorem triple_axis1_projection (p : Site L) (k : Corner) :
    (physicalTriple p k).image Prod.fst={p.1-1,p.1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    cases h : j.1 <;> simp [physicalCorner,h]
  · intro hx
    have pick (b : Bool) : (b,!k.2)≠k := by
      intro eq
      have n := congrArg Prod.snd eq
      cases k.2 <;> simp_all
    have sel (b : Bool) (eq : (physicalCorner p (b,!k.2)).1=x) :
        x∈(physicalTriple p k).image Prod.fst :=
      mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_erase.mpr ⟨pick b,mem_univ _⟩,rfl⟩,eq⟩
    rcases mem_insert.mp hx with h|h
    · exact sel false (by simpa [physicalCorner] using h.symm)
    · exact sel true (by simpa [physicalCorner] using (mem_singleton.mp h).symm)

private theorem triple_axis2_projection (p : Site L) (k : Corner) :
    (physicalTriple p k).image Prod.snd={p.2,p.2+1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    cases h : j.2 <;> simp [physicalCorner,h]
  · intro hx
    have pick (b : Bool) : (!k.1,b)≠k := by
      intro eq
      have n := congrArg Prod.fst eq
      cases k.1 <;> simp_all
    have sel (b : Bool) (eq : (physicalCorner p (!k.1,b)).2=x) :
        x∈(physicalTriple p k).image Prod.snd :=
      mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_erase.mpr ⟨pick b,mem_univ _⟩,rfl⟩,eq⟩
    rcases mem_insert.mp hx with h|h
    · exact sel false (by simpa [physicalCorner] using h.symm)
    · exact sel true (by simpa [physicalCorner] using (mem_singleton.mp h).symm)

private theorem adjacent_axis_labels_identifiable (L3 : 3≤L) :
    Function.Injective (fun x : ZMod L=>({x,x+1}:Finset (ZMod L))) := by
  have two := step_two_nonzero (L:=L) L3
  intro u v e
  change ({u,u+1}:Finset (ZMod L))={v,v+1} at e
  have eu : u∈({v,v+1}:Finset (ZMod L)) := by rw [←e]; simp
  have ev : u+1∈({v,v+1}:Finset (ZMod L)) := by rw [←e]; simp
  simp only [mem_insert,mem_singleton] at eu ev
  rcases eu with h|h
  · exact h
  · rcases ev with k|k
    · exfalso
      apply two
      rw [h,add_assoc] at k
      exact add_left_cancel (k.trans (add_zero _).symm)
    · exact add_right_cancel k

theorem true_physical_triple_label_injective (L3 : 3≤L) :
    Function.Injective (fun pk : Site L×Corner=>physicalTriple pk.1 pk.2) := by
  intro ⟨p,k⟩ ⟨q,j⟩ e
  change physicalTriple p k=physicalTriple q j at e
  have x := congrArg (Finset.image Prod.fst) e
  have y := congrArg (Finset.image Prod.snd) e
  rw [triple_axis1_projection,triple_axis1_projection] at x
  rw [triple_axis2_projection,triple_axis2_projection] at y
  have x' : p.1-1=q.1-1 := adjacent_axis_labels_identifiable L3 (by simpa using x)
  have y' : p.2=q.2 := adjacent_axis_labels_identifiable L3 y
  have pq : p=q := Prod.ext ((sub_left_inj).mp x') y'
  subst q
  have kj : k=j := by
    by_contra n
    have mem := (physical_triple_corner_iff L3 p j k).mpr n
    rw [←e] at mem
    exact (physical_triple_corner_iff L3 p k k).mp mem rfl
  subst j
  rfl

def cubicSign (k : Corner) : ℝ := if k.1 then -1 else 1

def cubicPlaquette (p : Site L) (a : Site L→Bool) : ℝ :=
  ∑ k : Corner,(cubicSign k/8)*physicalCharacter (physicalTriple p k) a

private theorem all_native_corners :
    (univ:Finset Corner)={(false,false),(false,true),(true,false),(true,true)} := by
  ext ⟨a,b⟩
  cases a <;> cases b <;> simp

private theorem physical_character_coordinates (L3 : 3≤L) (p : Site L) (a : Site L→Bool)
    (k : Corner) :
    physicalCharacter (physicalTriple p k) a=
      ∏ j∈({(false,false),(false,true),(true,false),(true,true)} : Finset Corner).erase k,
        spin (a (physicalCorner p j)) := by
  unfold physicalCharacter physicalTriple
  rw [prod_image (fun i _ j _ h=>true_physical_corner_injective L3 p h),all_native_corners]

theorem actual_cubic_plus_linear_is_plaquette_score (L3 : 3≤L) (p : Site L) (a : Site L→Bool) :
    localScore (a (p.1-1,p.2)) (a (p.1-1,p.2+1)) (a p) (a (p.1,p.2+1))=
      cubicPlaquette p a + (spin (a (p.1-1,p.2))+spin (a (p.1-1,p.2+1))-
        spin (a p)-spin (a (p.1,p.2+1)))/8 := by
  rw [score_polynomial]
  unfold cubicPlaquette
  simp_rw [physical_character_coordinates L3]
  rw [Fintype.sum_prod_type]
  let F : Finset Corner := {(false,false),(false,true),(true,false),(true,true)}
  have e0 : F.erase (false,false)={(false,true),(true,false),(true,true)} := by decide
  have e1 : F.erase (false,true)={(false,false),(true,false),(true,true)} := by decide
  have e2 : F.erase (true,false)={(false,false),(false,true),(true,true)} := by decide
  have e3 : F.erase (true,true)={(false,false),(false,true),(true,false)} := by decide
  dsimp only [F] at e0 e1 e2 e3
  simp [Fintype.sum_bool,cubicSign,physicalCorner,e0,e1,e2,e3]; ring

theorem actual_vertical_current_is_sum_cubics (L3 : 3≤L) (a : Site L→Bool) :
    verticalCurrent (curryMarks a)=∑ x : Site L,cubicPlaquette x a := by
  unfold verticalCurrent
  simp only [curryMarks]
  rw [←Fintype.sum_prod_type (fun p : Site L=>
    localScore (a (p.1-1,p.2)) (a (p.1-1,p.2+1)) (a p) (a (p.1,p.2+1)))]
  simp_rw [actual_cubic_plus_linear_is_plaquette_score L3]
  rw [sum_add_distrib]
  have z (f : Site L→ℝ) (u : Site L) : (∑ p : Site L,f (p+u))=∑ p : Site L,f p :=
    Equiv.sum_comp (Equiv.addRight u : Site L≃Site L) f
  let f (p : Site L) := spin (a p)
  have sa : (∑ p : Site L,spin (a (p.1-1,p.2)))=∑ p : Site L,spin (a p) := by
    simpa [f,sub_eq_add_neg,Prod.add_def] using z f (-1,0)
  have sb : (∑ p : Site L,spin (a (p.1-1,p.2+1)))=∑ p : Site L,spin (a p) := by
    simpa [f,sub_eq_add_neg,Prod.add_def] using z f (-1,1)
  have sc : (∑ p : Site L,spin (a (p.1,p.2+1)))=∑ p : Site L,spin (a p) := by
    simpa [f,Prod.add_def] using z f (0,1)
  simp only [div_eq_mul_inv,←sum_mul,sum_sub_distrib,sum_add_distrib,sa,sb,sc]
  ring

end
end C183Fair
