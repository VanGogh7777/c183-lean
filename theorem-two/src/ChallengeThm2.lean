/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# C183 Pass B2, Theorem 2

The finite Ising model lives on the side-L periodic square. Its field is the
signed horizontal difference of independent binary marks. Thermal spin
configurations with zero magnetization contribute to neither strict partition
sum. The disorder law is the product of the physical site laws, with the
common bias allowed to vary with inverse temperature.

The two limits concern the actual finite strict Gibbs log odds. At a positive
critical activation scale the odds converge to a centered Gaussian. In the
rare-mark regime, the odds divided by the signed domino activation coefficient
converge to the difference of two independent Poisson variables of rate 2τ.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal

namespace C183Theorem2Model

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

end C183Dipole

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

open unitInterval
namespace C183BiasLimit

/-- Bernoulli word measure matching the finite weighted physical word. -/
def biasedWords (p : I) (A : Type*) [Fintype A] : Measure (A → Bool) :=
  Measure.pi (fun _ : A => bernoulliMeasure true false p)

instance biasedWordsProbability (p : I) (A : Type*) [Fintype A] :
    IsProbabilityMeasure (biasedWords p A) := by
  unfold biasedWords
  infer_instance

/-- The per-origin variance of the genuine vertical-domino current. -/
def siteVariance (p : I) : ℝ := 4*((p:ℝ)*(1-(p:ℝ)))^3

/-- Standard deviation per site, equal to `2*(p*(1-p))^(3/2)`. -/
def siteStandardDeviation (p : I) : ℝ := Real.sqrt (siteVariance p)

end C183BiasLimit

namespace C183BiasStrict
open C183BiasLimit C183Gradient C183Dipole C183Screened
variable {L : ℕ} [NeZero L]

/-- Actual finite strict Gibbs odds as a function of the disorder word. -/
def strictOdds (β J t : ℝ) (a : Site L→Bool) : ℝ :=
  actualOdds β J t (curryMarks a)

/-- Scale of the strict log odds from the physical domino coefficient and site variance. -/
def currentScale (p : I) (β J t : ℝ) (L : ℕ) : ℝ :=
  (quantum β J t*(L:ℝ))*siteStandardDeviation p

/-- Push the physical disorder law through the strict odds, with a point mass at side zero. -/
def nativeStrictOddsMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictOdds β J t)

theorem nativeStrictOddsMeasure_probability (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictOddsMeasure p β J t L) := by
  unfold nativeStrictOddsMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

def nativeStrictOddsLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictOddsMeasure p β J t L,nativeStrictOddsMeasure_probability p β J t L⟩

end C183BiasStrict

namespace C183RareStrict
open C183BiasLimit C183BiasStrict C183Gradient C183Dipole
variable {L : ℕ} [NeZero L]

/-- Actual strict log odds divided by the native domino coefficient. -/
def strictRareRatio (β J t : ℝ) (a : Site L→Bool) : ℝ := strictOdds β J t a/quantum β J t

omit [NeZero L] in
def nativeStrictRareMeasure (p : I) (β J t : ℝ) (L : ℕ) : Measure ℝ :=
  if h : L=0 then Measure.dirac 0 else
    letI : NeZero L := ⟨h⟩
    (biasedWords p (Site L)).map (strictRareRatio β J t)

omit [NeZero L] in
theorem nativeStrictRareMeasure_prob (p : I) (β J t : ℝ) (L : ℕ) :
    IsProbabilityMeasure (nativeStrictRareMeasure p β J t L) := by
  unfold nativeStrictRareMeasure
  split
  · infer_instance
  · rename_i h
    let : NeZero L := ⟨h⟩
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite _).aemeasurable).mpr inferInstance

omit [NeZero L] in
def nativeStrictRareLaw (p : I) (β J t : ℝ) (L : ℕ) : ProbabilityMeasure ℝ :=
  ⟨nativeStrictRareMeasure p β J t L,nativeStrictRareMeasure_prob p β J t L⟩

end C183RareStrict

namespace C183Rare

def poissonReal (r : ℝ≥0) : Measure ℝ := (poissonMeasure r).map (Nat.cast : ℕ→ℝ)

instance poissonReal_probability (r : ℝ≥0) : IsProbabilityMeasure (poissonReal r) :=
  (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := (Nat.cast : ℕ→ℝ))).aemeasurable).mpr inferInstance

def signedPoissonPair (r : ℝ≥0) : Measure ℝ :=
  poissonReal r ∗ (poissonReal r).map (fun x : ℝ=> (-1)*x)

theorem signedPoissonPair_probability (r : ℝ≥0) :
    IsProbabilityMeasure (signedPoissonPair r) := by
  have : IsProbabilityMeasure ((poissonReal r).map (fun x : ℝ=> (-1)*x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  unfold signedPoissonPair
  infer_instance

/-- This law is the difference of two independent Poisson variables,
each of rate `r`, not merely matched first and second moments. -/
def signedPoissonLaw (r : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨signedPoissonPair r,signedPoissonPair_probability r⟩

end C183Rare

end C183Theorem2Model

open unitInterval

namespace C183BiasTriangularReview
open C183Theorem2Model.C183BiasStrict

def gaussianAtCriticalScale (s : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (s^2)),inferInstance⟩

/-- The actual strict Gibbs log odds on the original homogeneous-marks
torus converge to a centered Gaussian with variance `s²` at the given
native activation. The temperature-dependent bias can approach either
endpoint or oscillate; it does not have to converge. -/
theorem native_varying_bias_strict_gibbs_gaussian {J t K s : ℝ}
    (tp : 0<t) (gap : t<J) (s0 : 0<s) (p : ℝ→I) (Lβ : ℝ→ℕ)
    (volume : ∀ᶠ β : ℝ in atTop,4≤Lβ β ∧ Real.log (Lβ β:ℝ)≤K*β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop,2*⌈β^2⌉₊<Lβ β)
    (critical : Tendsto (fun β=>currentScale (p β) β J t (Lβ β)) atTop (𝓝 s)) :
    Tendsto (fun β=>nativeStrictOddsLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (gaussianAtCriticalScale s)) :=
  by sorry

end C183BiasTriangularReview

namespace C183RareStrictReview
open C183Theorem2Model.C183RareStrict C183Theorem2Model.C183Rare

/-- The literal native strict Gibbs log odds have the original
majority-minus Skellam limit at the exact domino activation quantum. -/
theorem native_strict_rare_gibbs_skellam {J t K τ : ℝ} (tp : 0<t) (gap : t<J) (P : 0<τ)
    (p : ℝ→I) (Lβ : ℝ→ℕ)
    (volume : ∀ᶠ β : ℝ in atTop,4≤Lβ β ∧ Real.log (Lβ β:ℝ)≤K*β)
    (side : Tendsto Lβ atTop atTop)
    (fit : ∀ᶠ β : ℝ in atTop,2*⌈β^2⌉₊<Lβ β)
    (small : Tendsto (fun β=>(p β:ℝ)) atTop (𝓝 0))
    (rate : Tendsto (fun β=>(Lβ β:ℝ)^2*(p β:ℝ)^3) atTop (𝓝 τ)) :
    Tendsto (fun β=>nativeStrictRareLaw (p β) β J t (Lβ β)) atTop
      (𝓝 (signedPoissonLaw (Real.toNNReal (2*τ)))) :=
  by sorry

end C183RareStrictReview
