/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C183Cold.Cuts

@[expose] public section

/-! A geometric lower gap for the actual periodic jumps. A stripe winding
round the torus pays in every line, so it must not be treated as a small droplet. -/
namespace C183Cold
open Classical Finset C183X C183Dipole
noncomputable section
variable {L : ℕ} [NeZero L]

def fall (a b : Bool) : ℝ := if a=true ∧ b=false then 1 else 0
def lineCut (f : ZMod L→Bool) : ℝ := ∑ i,jump (f i) (f (i+1))
def rowCut (s : Mark L) (y : ZMod L) : ℝ := lineCut (fun x=>s x y)
def colCut (s : Mark L) (x : ZMod L) : ℝ := lineCut (s x)

theorem fall_nonneg (a b : Bool) : 0≤fall a b := by unfold fall; split <;> norm_num
theorem cut_partitions (a b : Bool) : jump a b=fall a b+fall b a := by
  cases a <;> cases b <;> norm_num [jump,fall]
theorem signed_cut_partitions (a b : Bool) :
    spin a-spin b=2*(fall a b-fall b a) := by
  cases a <;> cases b <;> norm_num [spin,fall]

theorem line_nonnegative (f : ZMod L→Bool) : 0≤lineCut f :=
  sum_nonneg (fun _ _=>jump_nonneg _ _)

theorem line_fall_balance (f : ZMod L→Bool) :
    (∑ i,fall (f i) (f (i+1)))=∑ i,fall (f (i+1)) (f i) := by
  have P : (∑ i,(spin (f i)-spin (f (i+1))))=0 := by
    rw [sum_sub_distrib,torus_shift_sum (fun i=>spin (f i)),sub_self]
  simp only [signed_cut_partitions,←mul_sum,sum_sub_distrib] at P
  linarith

theorem line_lower (f : ZMod L→Bool) (h : ∃ i j,f i≠f j) : 2≤lineCut f := by
  have e : ∃ i,f i≠f (i+1) := by
    by_contra! n
    obtain ⟨i,j,hij⟩ := h
    have prev (z : ZMod L) : f z=f (z-1) := by
      have b := n (z-1)
      rw [sub_add_cancel] at b
      exact b.symm
    exact hij ((cyclic_constant f prev i).trans (cyclic_constant f prev j).symm)
  obtain ⟨i,hi⟩ := e
  have on : fall (f i) (f (i+1))=1 ∨ fall (f (i+1)) (f i)=1 := by
    cases h1 : f i <;> cases h2 : f (i+1) <;> simp_all [fall]
  have b := line_fall_balance f
  unfold lineCut
  simp only [cut_partitions,sum_add_distrib]
  rcases on with eq|eq
  · have m : 1≤∑ j,fall (f j) (f (j+1)) := by
      rw [←eq]
      exact single_le_sum (fun x _=>fall_nonneg (f x) (f (x+1))) (mem_univ i)
    linarith
  · have m : 1≤∑ j,fall (f (j+1)) (f j) := by
      rw [←eq]
      exact single_le_sum (fun x _=>fall_nonneg (f (x+1)) (f x)) (mem_univ i)
    linarith

theorem line_zero_iff_constant (f : ZMod L→Bool) :
    lineCut f=0 ↔ ∀ i,f i=f 0 := by
  constructor
  · intro h i
    by_contra p
    have v := line_lower f ⟨i,0,p⟩
    linarith
  · intro h
    unfold lineCut
    simp [h,jump]

theorem cutX_rows (s : Mark L) : cutX s=∑ y,rowCut s y := by
  unfold cutX rowCut lineCut
  exact sum_comm

theorem cutY_cols (s : Mark L) : cutY s=∑ x,colCut s x := rfl

theorem cutX_at_row (s : Mark L) (y : ZMod L) : rowCut s y≤cutX s := by
  rw [cutX_rows]
  exact single_le_sum (f:=fun y'=>rowCut s y') (fun y' _=>line_nonnegative (fun x=>s x y')) (mem_univ y)

theorem cutY_at_col (s : Mark L) (x : ZMod L) : colCut s x≤cutY s := by
  rw [cutY_cols]
  exact single_le_sum (fun x' _=>line_nonnegative _) (mem_univ x)

theorem no_horizontal_jump {s : Mark L} (h : cutX s=0) : ∀ x y,s x y=s 0 y := by
  intro x y
  apply (line_zero_iff_constant _).mp _ x
  exact le_antisymm (h ▸ cutX_at_row s y) (line_nonnegative _)

theorem no_vertical_jump {s : Mark L} (h : cutY s=0) : ∀ x y,s x y=s x 0 := by
  intro x y
  apply (line_zero_iff_constant _).mp _ y
  exact le_antisymm (h ▸ cutY_at_col s x) (line_nonnegative _)

theorem horizontal_positive_two {s : Mark L} (h : 0<cutX s) : 2≤cutX s := by
  by_contra! p
  have eq (y : ZMod L) (x : ZMod L) : s x y=s 0 y := by
    by_contra n
    have m := (line_lower (fun x=>s x y) ⟨x,0,n⟩).trans (cutX_at_row s y)
    linarith
  unfold cutX at h
  simp [eq,jump] at h

theorem vertical_positive_two {s : Mark L} (h : 0<cutY s) : 2≤cutY s := by
  by_contra! p
  have eq (x : ZMod L) (y : ZMod L) : s x y=s x 0 := by
    by_contra n
    have m := (line_lower (s x) ⟨y,0,n⟩).trans (cutY_at_col s x)
    linarith
  unfold cutY at h
  simp [eq,jump] at h

theorem horizontal_winding_wall {s : Mark L} (h : cutY s=0) (pos : 0<cutX s) :
    2*(L:ℝ)≤cutX s := by
  have e : cutX s=(L:ℝ)*rowCut s 0 := by
    rw [cutX_rows]
    have hh (y : ZMod L) : rowCut s y=rowCut s 0 := by
      unfold rowCut lineCut
      simp only [no_vertical_jump h]
    simp only [hh,sum_const,card_univ,nsmul_eq_mul,ZMod.card]
  have pL : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have u : 2≤rowCut s 0 := by
    apply line_lower
    by_contra! q
    unfold rowCut lineCut at e
    have z : (∑ i,jump (s i 0) (s (i+1) 0))=0 := by
      apply sum_eq_zero
      intro i _
      simp only [jump,ite_eq_left (q i (i+1))]
    rw [z,mul_zero] at e
    linarith
  rw [e,mul_comm 2]
  exact mul_le_mul_of_nonneg_left u pL.le

theorem vertical_winding_wall {s : Mark L} (h : cutX s=0) (pos : 0<cutY s) :
    2*(L:ℝ)≤cutY s := by
  have e : cutY s=(L:ℝ)*colCut s 0 := by
    rw [cutY_cols]
    have hh (x : ZMod L) : colCut s x=colCut s 0 := by
      unfold colCut lineCut
      simp only [no_horizontal_jump h]
    simp only [hh,sum_const,card_univ,nsmul_eq_mul,ZMod.card]
  have pL : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have u : 2≤colCut s 0 := by
    apply line_lower
    by_contra! q
    unfold colCut lineCut at e
    have z : (∑ i,jump (s 0 i) (s 0 (i+1)))=0 := by
      apply sum_eq_zero
      intro i _
      simp only [jump,ite_eq_left (q i (i+1))]
    rw [z,mul_zero] at e
    linarith
  rw [e,mul_comm 2]
  exact mul_le_mul_of_nonneg_left u pL.le

def basicEnergyGap (J t : ℝ) (L : ℕ) : ℝ :=
  min (8*J-4*t) (4*(L:ℝ)*(J-t))

theorem nonuniform_anisotropic_gap {J t : ℝ} (td : t≤J) (t0 : 0≤t) (L2 : 2≤L)
    {s : Mark L} (h : s≠constantThermal L (s 0 0)) :
    basicEnergyGap J t L≤cutEnergy J t s := by
  have j0 : 0≤J := t0.trans td
  have Lr : (2:ℝ)≤(L:ℝ) := by exact_mod_cast L2
  have z0 := cutX_nonneg s
  have w0 := cutY_nonneg s
  by_cases zx : cutX s=0
  · have py : 0<cutY s := by
      by_contra! w
      have wy := le_antisymm w w0
      apply h
      funext x y
      exact (no_vertical_jump wy x y).trans (no_horizontal_jump zx x 0)
    have band := vertical_winding_wall zx py
    unfold cutEnergy
    rw [zx,mul_zero,zero_add]
    apply (min_le_left _ _).trans
    have a := mul_le_mul_of_nonneg_left band j0
    have b := mul_le_mul_of_nonneg_left Lr j0
    nlinarith only [a,b,t0]
  · have px := lt_of_le_of_ne z0 (Ne.symm zx)
    by_cases wy : cutY s=0
    · have band := horizontal_winding_wall wy px
      unfold cutEnergy
      rw [wy,mul_zero,add_zero]
      apply (min_le_right _ _).trans
      have a := mul_le_mul_of_nonneg_left band (sub_nonneg.mpr td)
      nlinarith only [a]
    · have py := lt_of_le_of_ne w0 (Ne.symm wy)
      unfold cutEnergy
      apply (min_le_left _ _).trans
      have a := mul_le_mul_of_nonneg_left (horizontal_positive_two px) (sub_nonneg.mpr td)
      have b := mul_le_mul_of_nonneg_left (vertical_positive_two py) j0
      nlinarith only [a,b]

end
end C183Cold
