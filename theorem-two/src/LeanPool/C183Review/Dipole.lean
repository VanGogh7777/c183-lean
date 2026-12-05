/- SPDX-License-Identifier: Apache-2.0 -/
module
public import LeanPool.C183Review.OrbitTag
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section


/-! Literal horizontal binary dipoles on the square torus. Absolute
field fibers are computed, not assumed or inferred from covariances. -/
noncomputable section
open Classical Finset
set_option backward.isDefEq.respectTransparency false
namespace C183Dipole

abbrev Mark (L : ℕ) := ZMod L→ZMod L→Bool
abbrev Code (L : ℕ) := ZMod L→Bool
open C183X
variable {L : ℕ}

def turn (s b : Bool) := if s then b else !b
def agree (a b : Bool) := !(Bool.xor a b)
def rowAction (s : Code L) (a : Mark L) (x y : ZMod L) := turn (s y) (a x y)
def orientation (a : Mark L) (y : ZMod L) := a 0 y
def canon (a : Mark L) := rowAction (orientation a) a
def physicalField (t : ℝ) (a : Mark L) (x y : ZMod L) :=
  t*(spin (a x y)-spin (a (x-1) y))
def absField (t : ℝ) (a : Mark L) (x y : ZMod L) := |physicalField t a x y|

theorem spin_turn (s a : Bool) : spin (turn s a)=spin s*spin a := by
  cases s <;> cases a <;> norm_num [turn,spin]

theorem spin_mag (a : Bool) : |spin a|=1 := by cases a <;> norm_num [spin]
theorem spin_square (a : Bool) : spin a^2=1 := by cases a <;> norm_num [spin]

theorem turn_twice (b a : Bool) : turn b (turn b a)=a := by cases b <;> cases a <;> rfl
theorem turn_agree (a b : Bool) : turn (agree a b) a=b := by cases a <;> cases b <;> rfl
theorem agree_local {a a' b b' : Bool} (e : Bool.xor a a' = Bool.xor b b') :
    agree a b=agree a' b' := by cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [agree]

theorem field_action (t : ℝ) (a : Mark L) (s : Code L) (x y : ZMod L) :
    physicalField t (rowAction s a) x y=spin (s y)*physicalField t a x y := by
  simp only [physicalField,rowAction,spin_turn]
  ring

theorem abs_action (t : ℝ) (a : Mark L) (s : Code L) :
    absField t (rowAction s a)=absField t a := by
  funext x y
  simp only [absField,field_action,abs_mul,spin_mag,one_mul]

theorem magnitude_bit (t : ℝ) (t0 : 0<t) (a b : Bool) :
    |t*(spin a-spin b)|=if Bool.xor a b then 2*t else 0 := by
  cases a <;> cases b <;> simp [spin,Bool.xor,abs_mul,abs_of_pos t0] <;> ring

theorem cyclic_constant [NeZero L] {U : Type*} (f : ZMod L→U)
    (step : ∀ x,f x=f (x-1)) (x : ZMod L) : f x=f 0 := by
  have aux (k : ℕ) : f (k:ZMod L)=f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [step (Nat.succ k:ZMod L),Nat.cast_succ,add_sub_cancel_right,ih]
  simpa only [ZMod.natCast_zmod_val] using aux x.val

theorem magnitude_fiber [NeZero L] {t : ℝ} (t0 : 0<t) {a b : Mark L}
    (same : absField t a=absField t b) : ∃ s : Code L,rowAction s a=b := by
  let q (x y : ZMod L) := agree (a x y) (b x y)
  have eq (x y : ZMod L) : Bool.xor (a x y) (a (x-1) y)=Bool.xor (b x y) (b (x-1) y) := by
    have z := congrFun (congrFun same x) y
    change |t*(spin (a x y)-spin (a (x-1) y))|=|t*(spin (b x y)-spin (b (x-1) y))| at z
    rw [magnitude_bit t t0,magnitude_bit t t0] at z
    cases c : Bool.xor (a x y) (a (x-1) y) <;>
      cases e : Bool.xor (b x y) (b (x-1) y) <;> simp [c,e] at z ⊢ <;> linarith
  refine ⟨q 0,?_⟩
  funext x y
  have C := cyclic_constant (fun k=>q k y) (fun k=>agree_local (eq k y)) x
  unfold rowAction
  rw [←C]
  exact turn_agree _ _

theorem canonical_first (a : Mark L) (y : ZMod L) : canon a 0 y=true := by
  cases h : a 0 y <;> simp [canon,rowAction,orientation,turn,h]

theorem recover_marks (a : Mark L) : rowAction (orientation a) (canon a)=a := by
  funext x y
  exact turn_twice _ _

theorem act_on_canonical (a : Mark L) (s : Code L) :
    orientation (rowAction s (canon a))=s := by
  funext y
  change turn (s y) (canon a 0 y)=s y
  rw [canonical_first]
  cases s y <;> simp [turn]

theorem canonical_magnitudes (t : ℝ) (a : Mark L) : absField t (canon a)=absField t a :=
  abs_action t _ _

def fiberEquiv [NeZero L] {t : ℝ} (t0 : 0<t) (a : Mark L) :
    Code L ≃ {b : Mark L // absField t b=absField t a} where
  toFun s := ⟨rowAction s (canon a),(abs_action t _ _).trans (canonical_magnitudes t a)⟩
  invFun b := orientation b
  left_inv s := act_on_canonical a s
  right_inv b := by
    obtain ⟨s,h⟩ := magnitude_fiber t0 ((canonical_magnitudes t a).trans b.property.symm)
    apply Subtype.ext
    change rowAction (orientation b.val) (canon a)=b.val
    rw [←h,act_on_canonical]

theorem rowAction_involution (s : Code L) : Function.Involutive (rowAction s) := by
  intro a
  funext x y
  exact turn_twice _ _

end C183Dipole
