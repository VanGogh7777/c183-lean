/- SPDX-License-Identifier: Apache-2.0 -/
module

import SolutionThm2

/-! Exact bindings to the native physical probability laws. -/

open MeasureTheory unitInterval
open scoped NNReal

namespace C183Theorem2Audit

theorem currentScale_eq (p : I) (β J t : ℝ) (L : ℕ) :
    C183Theorem2Model.C183BiasStrict.currentScale p β J t L =
      C183BiasStrict.currentScale p β J t L := rfl

theorem gaussian_input_eq (p : I) (β J t : ℝ) (L : ℕ) :
    C183Theorem2Model.C183BiasStrict.nativeStrictOddsLaw p β J t L =
      C183BiasStrict.nativeStrictOddsLaw p β J t L := rfl

theorem rare_input_eq (p : I) (β J t : ℝ) (L : ℕ) :
    C183Theorem2Model.C183RareStrict.nativeStrictRareLaw p β J t L =
      C183RareStrict.nativeStrictRareLaw p β J t L := rfl

theorem signed_poisson_eq (r : ℝ≥0) :
    C183Theorem2Model.C183Rare.signedPoissonLaw r = C183Rare.signedPoissonLaw r := rfl

end C183Theorem2Audit

#print axioms C183Theorem2Audit.currentScale_eq
#print axioms C183Theorem2Audit.gaussian_input_eq
#print axioms C183Theorem2Audit.rare_input_eq
#print axioms C183Theorem2Audit.signed_poisson_eq
#print axioms C183BiasTriangularReview.native_varying_bias_strict_gibbs_gaussian
#print axioms C183RareStrictReview.native_strict_rare_gibbs_skellam
