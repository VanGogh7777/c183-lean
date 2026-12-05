module

public import LeanPool.C183Review.Dipole
public import C183Gradient.Exceptional
import Mathlib.Tactic.Linarith

@[expose] public section
namespace C183Unsigned
open C183Dipole C183Gradient C183X unitInterval
open Finset
open scoped Classical
noncomputable section

variable {L : ℕ} [NeZero L]

abbrev Unsigned (L : ℕ) (t : ℝ) := Set.range (@C183Dipole.absField L t)

def observed (t : ℝ) (a : Mark L) : Unsigned L t :=
  ⟨absField t a,⟨a,rfl⟩⟩

def rowScore (a : Mark L) (y : ZMod L) : ℝ :=
  ∑ x : ZMod L, spin (a x y)

def mean (p : I) : ℝ := 2*(p:ℝ)-1

omit [NeZero L] in
private theorem canon_rowAction (a : Mark L) (s : Code L) :
    canon (rowAction s (canon a)) = canon a := by
  change rowAction (orientation (rowAction s (canon a))) (rowAction s (canon a)) = _
  rw [act_on_canonical]
  exact rowAction_involution s (canon a)

theorem canonical_of_unsigned {t : ℝ} (t0 : 0<t) {a b : Mark L}
    (h : absField t a=absField t b) : canon a=canon b := by
  obtain ⟨s,hs⟩ := magnitude_fiber t0 ((canonical_magnitudes t a).trans h)
  rw [←hs]
  exact (canon_rowAction a s).symm

def orientationCode (p : I) (a : Mark L) (y : ZMod L) : Bool :=
  decide (0 ≤ mean p * rowScore (canon a) y)

def inferFromRepresentative (p : I) (a : Mark L) : Mark L :=
  rowAction (orientationCode p a) (canon a)

/-- Start each canonical row at +1 and propagate the actual zero/nonzero
unsigned switch bits around the row. No choice of a hidden mark witness is used. -/
def readRow {t : ℝ} (u : Unsigned L t) (y : ZMod L) : ℕ → Bool
  | 0 => true
  | k+1 => if u.val (↑(k+1:ℕ)) y=0 then readRow u y k else !(readRow u y k)

def readCanonical {t : ℝ} (u : Unsigned L t) : Mark L :=
  fun x y => readRow u y x.val

theorem read_canonical_actual {t : ℝ} (t0 : 0<t) (a : Mark L) :
    readCanonical (observed t a) = canon a := by
  funext x y
  have R (k : ℕ) : readRow (observed t a) y k=canon a (k:ZMod L) y := by
    induction k with
    | zero => simp [readRow,canonical_first]
    | succ k ih =>
      have p : ((k+1:ℕ):ZMod L)-1=(k:ZMod L) := by
        rw [Nat.cast_succ,add_sub_cancel_right]
      have mag : absField t a ((k+1:ℕ):ZMod L) y =
          if Bool.xor (canon a ((k+1:ℕ):ZMod L) y) (canon a (k:ZMod L) y) then 2*t else 0 := by
        rw [← canonical_magnitudes t a]
        change |t*(spin (canon a ((k+1:ℕ):ZMod L) y) -
          spin (canon a (((k+1:ℕ):ZMod L)-1) y))|=_
        rw [magnitude_bit t t0,p]
      rw [readRow,ih]
      change (if absField t a ((k+1:ℕ):ZMod L) y=0 then canon a (k:ZMod L) y
        else !(canon a (k:ZMod L) y))=canon a ((k+1:ℕ):ZMod L) y
      rw [mag]
      have t2 : (2:ℝ)*t≠0 := mul_ne_zero (by norm_num) t0.ne'
      cases h₁ : canon a ((k+1:ℕ):ZMod L) y <;>
        cases h₂ : canon a (k:ZMod L) y <;> simp [Bool.xor,t2]
  unfold readCanonical
  simpa only [ZMod.natCast_zmod_val] using R x.val

/-- The deterministic decoder only consumes the literal unsigned physical
magnitudes. On each propagated row it takes the calibrated majority sign. -/
def infer (p : I) {t : ℝ} (u : Unsigned L t) : Mark L :=
  rowAction (fun y => decide (0 ≤ mean p*rowScore (readCanonical u) y)) (readCanonical u)

theorem infer_observed (p : I) {t : ℝ} (t0 : 0<t) (a : Mark L) :
    infer p (observed t a) = inferFromRepresentative p a := by
  unfold infer inferFromRepresentative orientationCode
  rw [read_canonical_actual t0]

theorem rowScore_action (a : Mark L) (s : Code L) (y : ZMod L) :
    rowScore (rowAction s a) y = spin (s y)*rowScore a y := by
  simp only [rowScore,rowAction,spin_turn,mul_sum]

theorem infer_correct_of_row_signs (p : I) {t : ℝ} (t0 : 0<t) (a : Mark L)
    (h : ∀ y,0 < mean p * rowScore a y) : infer p (observed t a)=a := by
  rw [infer_observed p t0]
  unfold inferFromRepresentative
  suffices H : orientationCode p a=orientation a by rw [H,recover_marks]
  funext y
  have eq : rowScore (canon a) y = spin (orientation a y)*rowScore a y :=
    rowScore_action a (orientation a) y
  have pos := h y
  unfold orientationCode
  rw [eq]
  cases e : orientation a y
  · simpa [e,spin,mul_neg,not_le] using pos
  · simpa [e,spin] using pos.le

def errorProbability (p : I) (t : ℝ) : ℝ :=
  gridEvent (fun _ : Site L => p) (fun a =>
    infer p (observed t (Function.curry a)) ≠ Function.curry a)

def failureSequence (p : I) (t : ℝ) (n : ℕ) : ℝ :=
  errorProbability (L:=n+1) p t

end
end C183Unsigned
