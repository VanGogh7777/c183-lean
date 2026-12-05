module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Conditional Gaussian residual for the actual strict Ising log odds

The physical lattice is a finite periodic square, with independent binary
site disorder and horizontal differences as the magnetic field. The Gibbs
ratio excludes ties from both strict sectors. Observation is the full
field-magnitude array; the posterior averages on exactly that fiber.

For each bounded continuous test the expected absolute discrepancy
between the posterior test on residual odds and the target Gaussian test
tends to zero. This is a disorder-posterior statement, not an infinite-volume
spin law, moment convergence, or a total-variation approximation.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace C183X


/-- Map false to minus one and true to plus one. -/
def spin (x : Bool) : ℝ := if x then 1 else -1

end C183X

namespace C183Gradient


/-- Physical sites of the side-L torus. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

end C183Gradient

namespace C183Dipole
open C183X
variable {L : ℕ}

/-- Binary arrays on the actual periodic square. -/
abbrev Mark (L : ℕ) := ZMod L→ZMod L→Bool

/-- Signed horizontal left difference times the fixed field strength. -/
def physicalField (t : ℝ) (a : Mark L) (x y : ZMod L) :=
  t*(spin (a x y)-spin (a (x-1) y))

/-- The entire observed field-magnitude array. -/
def absField (t : ℝ) (a : Mark L) (x y : ZMod L) := |physicalField t a x y|

end C183Dipole

namespace C183Gradient
open unitInterval

/-- Expectation over a single binary mark of success probability p. -/
def bitAvg (p : I) (z₁ z₀ : ℝ) : ℝ :=
  (p:ℝ)*z₁+(1-(p:ℝ))*z₀

/-- Iterated exact product expectation over all binary words. -/
def bitExpect : (n : ℕ) → (Fin n→I) → ((Fin n→Bool)→ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n+1, p, f => bitExpect n (fun i=>p i.succ)
    (fun a=>bitAvg (p 0) (f (Fin.cons true a)) (f (Fin.cons false a)))

end C183Gradient

namespace C183Gradient
open unitInterval
variable {L : ℕ} [NeZero L]

/-- Enumerate physical sites for the exact independent word expectation. -/
def gridIndex (L : ℕ) [NeZero L] : Site L ≃ Fin (Fintype.card (Site L)) :=
  Fintype.equivFin _

/-- Pull the indexed word back to the square. -/
def gridWord (a : Fin (Fintype.card (Site L))→Bool) : Site L→Bool :=
  a ∘ gridIndex L

/-- Assign the bias of the corresponding physical site. -/
def gridBias (p : Site L→I) : Fin (Fintype.card (Site L))→I :=
  p ∘ (gridIndex L).symm

/-- Exact product expectation for the physical square, not a limit law. -/
def gridExpectation (p : Site L→I) (f : (Site L→Bool)→ℝ) : ℝ :=
  bitExpect _ (gridBias p) (fun a=>f (gridWord a))

/-- Probability of the specified actual-grid event. -/
def gridEvent (p : Site L→I) (P : (Site L→Bool)→Prop) : ℝ :=
  gridExpectation p (fun a=>if P a then 1 else 0)

end C183Gradient

namespace C183Dipole
open C183X
variable {L : ℕ} [NeZero L]

/-- Total thermal magnetization. -/
def magnet (a : Mark L) := ∑ x, ∑ y,spin (a x y)

/-- Forward horizontal and vertical bonds, each counted once. -/
def exchange (a : Mark L) :=
  ∑ x,∑ y,(spin (a x y)*spin (a (x+1) y)+spin (a x y)*spin (a x (y+1)))

/-- Physical horizontal field coupled sitewise to the thermal spins. -/
def interaction (t : ℝ) (a σ : Mark L) :=
  ∑ x,∑ y,physicalField t a x y*spin (σ x y)

/-- Finite Ising Boltzmann exponent. -/
def nativeExponent (β J t : ℝ) (a σ : Mark L) :=
  β*J*exchange σ+β*interaction t a σ

/-- Weight of the selected strict sign, without zero-magnetization ties. -/
def strictPartition (β J t : ℝ) (a : Mark L) (side : Bool) :=
  ∑ σ : Mark L, if 0<spin side*magnet σ then Real.exp (nativeExponent β J t a σ) else 0

/-- Log of the ratio of the positive and negative strict partition sums. -/
def actualOdds (β J t : ℝ) (a : Mark L) :=
  Real.log (strictPartition β J t a true/strictPartition β J t a false)

end C183Dipole

namespace C183Dipole
variable {L : ℕ} [NeZero L]

/-- Signed vertical domino orientation. -/
def localScore (a b c d : Bool) : ℝ :=
  if a && b && !c && !d then 1 else
  if !a && !b && c && d then -1 else 0

/-- Sum of the literal oriented domino scores over the square. -/
def verticalCurrent (a : Mark L) :=
  ∑ x,∑ y,localScore (a (x-1) y) (a (x-1) (y+1)) (a x y) (a x (y+1))

end C183Dipole

namespace C183Dipole


/-- Exact thermal coefficient in the scaled current center. -/
def quantum (β J t : ℝ) : ℝ :=
  2*Real.exp (-12*β*J)*(Real.sinh (8*β*t)-2*Real.sinh (4*β*t))

end C183Dipole

namespace C183Screened
open C183Gradient C183Dipole
variable {L : ℕ} [NeZero L]

/-- Read a word as a function of the two physical torus coordinates. -/
def curryMarks (a : Site L→Bool) : Mark L := fun x y=>a (x,y)

end C183Screened

namespace C183BiasStrict
open C183Gradient C183Screened C183Dipole
variable {L : ℕ} [NeZero L]

/-- Actual finite strict Gibbs odds as a function of the disorder word. -/
def strictOdds (β J t : ℝ) (a : Site L→Bool) : ℝ :=
  actualOdds β J t (curryMarks a)

end C183BiasStrict

namespace C183Inference
open C183Gradient unitInterval

/-- Product of identical Bernoulli(true, false) laws on the sites. -/
abbrev iid (p : I) (A : Type*) [Fintype A] : Measure (A → Bool) :=
  Measure.pi (fun _ : A => bernoulliMeasure true false p)

/-- Mean of the signed individual mark. -/
abbrev meanSign (p : I) : ℝ := ((2 : ℕ) : ℝ)*(p:ℝ)-1

/-- Expectation under the pinned physical independent disorder law. -/
def E {A : Type*} [Fintype A] (p : I) (f : (A → Bool) → ℝ) : ℝ :=
  ∫ a,f a ∂iid p A

/-- The complete Boolean disorder word indexed by physical sites. -/
abbrev Word (L : ℕ) := Site L → Bool

end C183Inference

namespace C183Posterior
open C183Dipole C183Gradient unitInterval
variable {L : ℕ} [NeZero L]

/-- Probability of the whole-array magnitude fiber. -/
def observedMass (p : I) (t : ℝ) (a : Mark L) : ℝ :=
  gridEvent (fun _ : Site L => p) (fun b => absField t (Function.curry b)=absField t a)

/-- Exact fiber expectation, normalized by its physical product-law probability. -/
def conditioned (p : I) (t : ℝ) (a : Mark L) (f : Mark L → ℝ) : ℝ :=
  gridExpectation (fun _ : Site L => p) (fun b =>
    if absField t (Function.curry b)=absField t a then f (Function.curry b) else 0) /
  observedMass p t a

end C183Posterior

namespace C183Centered
open C183Dipole C183Posterior unitInterval
variable {L : ℕ} [NeZero L]

/-- The conditional expectation of the domino current, not of the Gibbs odds. -/
def residualCenter (p : I) (t : ℝ) (a : Mark L) : ℝ :=
  conditioned p t a verticalCurrent

end C183Centered

namespace C183Inference


/-- Squared reciprocal of the hyperbolic cosine. -/
def sechSq (u : ℝ) : ℝ := (Real.cosh u ^ 2)⁻¹

end C183Inference

namespace C183LocalBias
open C183Inference

/-- Mean squared reciprocal hyperbolic cosine under the shifted unit-variance Gaussian. -/
def posteriorFraction (ρ : ℝ) : ℝ :=
  ∫ z,sechSq (ρ*z) ∂gaussianReal ρ (1:ℝ≥0)

end C183LocalBias

namespace C183Centered
open C183LocalBias

/-- The residual variance, thermal scale squared times posterior fraction divided by 16. -/
def residualTarget (ρ ℓ : ℝ) : ℝ := ℓ^2*posteriorFraction ρ/16

/-- The centered Gaussian with the exact residual target variance. -/
def residualGaussian (ρ ℓ : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (residualTarget ρ ℓ).toNNReal,inferInstance⟩

end C183Centered

namespace C183OddsResidual
open C183Dipole

/-- The thermal coefficient evaluated at the side-indexed inverse temperature. -/
def sideQuantum (β : ℕ→ℝ) (J t : ℝ) (L : ℕ) : ℝ := quantum (β L) J t

end C183OddsResidual

namespace C183OddsResidual
open C183Inference C183Centered C183Posterior C183Dipole C183BiasStrict unitInterval
variable {L : ℕ} [NeZero L]

/-- Posterior average on the unchanged complete physical magnitude fiber. -/
def average (p : I) (t : ℝ) (a : Word L) (f : Word L→ℝ) : ℝ :=
  conditioned p t (Function.curry a) (fun b=>f (Function.uncurry b))

/-- Subtract the thermal coefficient times the conditional current center from actual odds. -/
def strictResidual (p : I) (β J t : ℝ) (a : Word L) : ℝ :=
  strictOdds β J t a - quantum β J t*residualCenter p t (Function.curry a)

/-- Posterior expectation of the bounded continuous test of the actual odds residual. -/
def strictTest (p : I) (β J t : ℝ) (a : Word L) (f : ℝ→ℝ) : ℝ :=
  average p t a (fun b=>f (strictResidual p β J t b))

end C183OddsResidual

namespace C183OddsResidualReview
open C183OddsResidual C183Centered C183Inference Filter MeasureTheory unitInterval
open scoped Topology

/-- Actual DRE9 strict-sector log-odds residual: the limiting posterior
is on disorder given measured field magnitudes, not on equilibrium spins. -/
theorem actual_conditioned_strict_odds_gaussian
    {J t K ρ ℓ : ℝ} (field_pos : 0<t) (exchange_gap : t<J)
    (β : ℕ→ℝ) (p : ℕ→I) (cold : Tendsto β atTop atTop)
    (volume : ∀ᶠ L : ℕ in atTop,Real.log (L:ℝ)≤K*β L)
    (collar : ∀ᶠ L : ℕ in atTop,4*⌈(β L)^2⌉₊<L)
    (interior : ∀ᶠ L : ℕ in atTop,0<(p L:ℝ) ∧ (p L:ℝ)<1)
    (local_bias : Tendsto (fun L=>meanSign (p L)*Real.sqrt (L:ℝ)) atTop (𝓝 ρ))
    (critical : Tendsto (fun L : ℕ=>(L:ℝ)*sideQuantum β J t L) atTop (𝓝 ℓ))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ=>E (p (n+3)) (fun w : Word (n+3)=>|strictTest (p (n+3)) (β (n+3)) J t w f-
      ∫ x,f x ∂(residualGaussian ρ ℓ : Measure ℝ)|)) atTop (𝓝 0) := by
  sorry

end C183OddsResidualReview
