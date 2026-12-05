module

public import C183BiasLimit.CurrentBlocks
import C183BiasLimit.FixedBias
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import C183RareStrict.Rates
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! Same-word thermal tail bounds for the true strict Gibbs sector odds. -/

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory unitInterval
open scoped Classical NNReal
namespace C183BiasTriangular
open C183Bias C183BiasLimit C183BiasStrict C183RareStrict C183BiasThermal C183BiasLong
  C183Gradient C183Screened C183Cold C183Dipole C183Local C183Reach C183First C183LogLaw
  C183Fair C183Phase C183Skeleton C183Walls
variable {L : ℕ} [NeZero L]

private theorem triangular_remainder_tail {β J t e : ℝ} (tp : 0<t) (b : 1≤β)
    (L4 : 4≤L) (H : scalarNativeRowSmall β J t 5) {R : ℕ} (r : R≤L) (poly : R≤⌈β^2⌉₊)
    (R6 : 6<R) (small : 2*R<L) (p : I) (p0 : 0<(p:ℝ)) (p1 : (p:ℝ)<1) (e0 : 0<e) :
    gridEvent (fun _ : Site L=>p) (fun a=>e < |emptyRemainder β J t r a|)≤
      (currentScale p β J t L * rareQuantumFactor β J t)^2/(4*e^2) := by
  refine (native_word_square_tail p _ e0).trans ?_
  have h := actual_dilute_empty_variance tp.le L4 H r poly R6 small p p0 p1
  apply (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq
  have q := quantum_positive (J:=J) (by linarith : 0<β) tp
  have amp := (div_eq_iff q.ne').mp (dilute_amplitude_quantum_read β J t L)
  have sd : siteStandardDeviation p^2=4*exposure p^3 := by
    change Real.sqrt (4*exposure p^3)^2=4*exposure p^3
    exact Real.sq_sqrt (mul_nonneg (by norm_num) (pow_nonneg (exposure_pos p p0 p1).le _))
  rw [amp,mul_pow,mul_pow,currentScale,mul_pow,mul_pow,sd]
  field_simp [e0.ne']

/-- Actual same-word transfer at the critical cubic bias scale (including
when the common Bernoulli parameter approaches an endpoint). -/
theorem actual_triangular_strict_to_current_tail {β J t e B M c : ℝ}
    (b : 1≤β) (tp : 0<t) (gap : t<J) (large : 32/(J-t)^3≤β)
    (L4 : 4≤L) (H : scalarNativeRowSmall β J t 5)
    (r : ⌈β^2⌉₊≤L) (R6 : 6<⌈β^2⌉₊) (small : 2*⌈β^2⌉₊<L)
    (p : I) (p0 : 0<(p:ℝ)) (p1 : (p:ℝ)<1) (M0 : 0<M) (e0 : 0<e)
    (sc : |currentScale p β J t L|≤B)
    (approx : |currentScale p β J t L-c| * M≤e)
    (wsmall : coldMassError β J t*(1+Real.exp (B*M+e))≤1/2)
    (werr : 4*coldMassError β J t*(1+Real.exp (B*M+e))≤e)
    (hLong : gridEvent (fun _ : Site L=>p) (nativeLongBad β J t r)≤4/(L:ℝ)^3) :
    gridEvent (fun _ : Site L=>p) (fun a=>3*e < |strictOdds β J t a-c*nativeStandardCurrent p a|)≤
      (4/(L:ℝ)^3 +
        (currentScale p β J t L * rareQuantumFactor β J t)^2/(4*e^2))+(M^2)⁻¹ := by
  let P := nativeLongBad β J t r
  let Q (a : Site L→Bool) := e < |emptyRemainder β J t r a|
  let U (a : Site L→Bool) := M < |nativeStandardCurrent p a|
  have hQ := triangular_remainder_tail tp b L4 H r le_rfl R6 small p p0 p1 e0
  have hU := same_bias_current_tail (by omega : 3≤L) p p0 p1 M0
  have subset (a : Site L→Bool)
      (bad : 3*e < |strictOdds β J t a-c*nativeStandardCurrent p a|) :
      (P a ∨ Q a) ∨ U a := by
    by_contra! h
    let S := currentScale p β J t L
    let X := nativeStandardCurrent p a
    let G := strictOdds β J t a
    let F := actualEmptyLogOdds β J t (curryMarks a) r
    let Rem := emptyRemainder β J t r a
    have scale : S*X=quantum β J t*verticalCurrent (curryMarks a) :=
      native_scale_comp p0 p1 β J t a
    have fr : F=S*X+Rem := by unfold F Rem emptyRemainder; rw [scale]; ring
    have rem : |Rem|≤e := le_of_not_gt h.1.2
    have cur : |X|≤M := le_of_not_gt h.2
    have SBound : |S*X|≤B*M := by
      rw [abs_mul]
      exact mul_le_mul sc cur (abs_nonneg _) ((abs_nonneg _).trans sc)
    have win : |F|≤B*M+e := by
      rw [fr]
      exact (abs_add_le _ _).trans (add_le_add SBound rem)
    have ol : |G-F|≤e :=
      (strict_empty_on_cubic_good_word b tp.le gap large a r (le_of_not_gt h.1.1) win wsmall).trans werr
    have rho : |(S-c)*X|≤e := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left cur (abs_nonneg _)).trans approx
    have tot : |G-c*X|≤3*e := calc
      _=|(G-F)+Rem+(S-c)*X| := by rw [fr]; congr 1; ring
      _≤|(G-F)+Rem|+|(S-c)*X| := abs_add_le _ _
      _≤(|G-F|+|Rem|)+|(S-c)*X| := add_le_add (abs_add_le _ _) le_rfl
      _≤(e+e)+e := by gcongr
      _=_ := by ring
    exact (not_lt_of_ge tot) bad
  calc
    _≤gridEvent (fun _ : Site L=>p) (fun a=>(P a ∨ Q a) ∨ U a) := included_grid_events subset
    _≤gridEvent (fun _ : Site L=>p) (fun a=>P a ∨ Q a)+gridEvent (fun _ : Site L=>p) U :=
      union_grid_le p _ _
    _≤_ := add_le_add ((union_grid_le p _ _).trans (add_le_add hLong hQ)) hU

end C183BiasTriangular
