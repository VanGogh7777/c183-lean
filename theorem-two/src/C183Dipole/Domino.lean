/- SPDX-License-Identifier: Apache-2.0 -/
module
public import C183Dipole.Dipole

@[expose] public section


/-! The original DRE9 vertical two-spin domino current on actual
periodic marks, and its exact row-character factorization. -/
noncomputable section
open Classical Finset C183X
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option backward.isDefEq.respectTransparency false
namespace C183Dipole
variable {L : ℕ} [NeZero L]

def localScore (a b c d : Bool) : ℝ :=
  if a && b && !c && !d then 1 else
  if !a && !b && c && d then -1 else 0

def verticalCurrent (a : Mark L) :=
  ∑ x,∑ y,localScore (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1))

def grad (a : Mark L) (x y : ZMod L) := spin (a x y)-spin (a (x-1) y)
def pairMark (a : Mark L) (x y : ZMod L) := spin (a (x-1) y)*spin (a x y)
def rowCurrent (a : Mark L) (y : ZMod L) :=
  (∑ x,grad a x y*(pairMark a x (y-1)+pairMark a x (y+1)))/8
def canonicalWeight (a : Mark L) := rowCurrent (canon a)

theorem score_polynomial (a b c d : Bool) :
    localScore a b c d=
      (spin a+spin b-spin c-spin d+(spin a+spin b)*spin c*spin d-
      spin a*spin b*(spin c+spin d))/8 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [localScore,spin]

theorem score_rows (a : Mark L) (x y : ZMod L) :
    localScore (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1)) =
      (-grad a x y-grad a x (y+1)+grad a x y*pairMark a x (y+1)+
        grad a x (y+1)*pairMark a x y)/8 := by
  rw [score_polynomial]
  unfold grad pairMark
  ring

theorem torus_shift_sum (f : ZMod L→ℝ) (h : ZMod L) :
    (∑ x,f (x+h))=∑ x,f x :=
  Equiv.sum_comp (Equiv.addRight h) f

theorem horizontal_telescopes (a : Mark L) (y : ZMod L) : (∑ x,grad a x y)=0 := by
  unfold grad
  rw [sum_sub_distrib]
  have h := torus_shift_sum (fun x=>spin (a x y)) (-1)
  rw [←h]
  simp only [sub_eq_add_neg,add_neg_cancel]

theorem row_reindex (a : Mark L) (x : ZMod L) :
    (∑ y,grad a x (y+1)*pairMark a x y)=∑ y,grad a x y*pairMark a x (y-1) := by
  have e := torus_shift_sum (fun y=>grad a x y*pairMark a x (y-1)) 1
  simpa only [add_sub_cancel_right] using e

theorem vertical_is_rows (a : Mark L) :
    verticalCurrent a=∑ y,rowCurrent a y := by
  let raw (x y : ZMod L) := -grad a x y-grad a x (y+1)+grad a x y*pairMark a x (y+1)+
    grad a x (y+1)*pairMark a x y
  have eq (x : ZMod L) :
      (∑ y,raw x y)=(-2)*(∑ y,grad a x y)+∑ y,grad a x y*(pairMark a x (y-1)+pairMark a x (y+1)) := by
    unfold raw
    simp only [sum_add_distrib,sum_sub_distrib,sum_neg_distrib,mul_add]
    rw [torus_shift_sum (fun y=>grad a x y) 1,row_reindex]
    ring
  have zh : (∑ x,∑ y,grad a x y)=0 := by
    rw [sum_comm]
    simp [horizontal_telescopes]
  unfold verticalCurrent
  simp_rw [score_rows]
  change (∑ x,∑ y,raw x y/8)=_
  simp_rw [div_eq_mul_inv,←sum_mul,eq]
  rw [sum_add_distrib,←mul_sum,zh,mul_zero,zero_add,sum_comm]
  unfold rowCurrent
  simp_rw [div_eq_mul_inv,←sum_mul]

theorem grad_orientation (a : Mark L) (s : Code L) (x y : ZMod L) :
    grad (rowAction s a) x y=spin (s y)*grad a x y := by
  simp only [grad,rowAction,spin_turn,mul_sub]

theorem pair_orientation (a : Mark L) (s : Code L) (x y : ZMod L) :
    pairMark (rowAction s a) x y=pairMark a x y := by
  simp only [pairMark,rowAction,spin_turn]
  calc
    _=spin (s y)^2*(spin (a (x-1) y)*spin (a x y)) := by ring
    _=_ := by rw [spin_square,one_mul]

theorem row_current_action (a : Mark L) (s : Code L) (y : ZMod L) :
    rowCurrent (rowAction s a) y=spin (s y)*rowCurrent a y := by
  simp only [rowCurrent,grad_orientation,pair_orientation]
  simp_rw [mul_assoc]
  rw [←mul_sum,mul_div_assoc]

theorem native_current_orbit (a : Mark L) (s : Code L) :
    verticalCurrent (rowAction s (canon a))=
      ∑ y,spin (s y)*canonicalWeight a y := by
  rw [vertical_is_rows]
  simp only [row_current_action,canonicalWeight]

theorem canonical_depends_only_on_magnitudes {t : ℝ} (ht : 0<t) {a b : Mark L}
    (h : absField t a=absField t b) : canon a=canon b := by
  obtain ⟨s,e⟩ := magnitude_fiber ht
    ((canonical_magnitudes t a).trans (h.trans (canonical_magnitudes t b).symm))
  have f := congrArg orientation e
  rw [act_on_canonical] at f
  have u : ∀ y,s y=true := by rw [f];intro y;exact canonical_first b y
  rw [←e]
  funext x y
  simp [rowAction,u,turn]

end C183Dipole
