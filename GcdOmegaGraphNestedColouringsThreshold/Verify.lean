/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold

set_option autoImplicit false

/-!
# GcdOmegaGraphNestedColouringsThreshold Verification Entrypoint

Prints the exact axiom footprint of every main theorem and proof piece in
`Challenge.lean`. All must depend strictly on `{propext, Classical.choice, Quot.sound}`
with `0 sorry` and `0 native_decide`.
-/

#print axioms GcdOmegaGraphNestedColouringsThreshold.isNestedPrefix_of_isNested
#print axioms GcdOmegaGraphNestedColouringsThreshold.exists_isNested_iff_exists_isNestedPrefix
#print axioms GcdOmegaGraphNestedColouringsThreshold.colourZero_isNested
#print axioms GcdOmegaGraphNestedColouringsThreshold.exists_isNested_iff
#print axioms GcdOmegaGraphNestedColouringsThreshold.exists_isNestedPrefix_iff
#print axioms GcdOmegaGraphNestedColouringsThreshold.no_online_optimal_colouring
#print axioms GcdOmegaGraphNestedColouringsThreshold.colourZero_online_optimal
#print axioms GcdOmegaGraphNestedColouringsThreshold.scaledClique_spec
#print axioms GcdOmegaGraphNestedColouringsThreshold.G_eq_bot
#print axioms GcdOmegaGraphNestedColouringsThreshold.forced_clique
#print axioms GcdOmegaGraphNestedColouringsThreshold.not_exists_isNested_70
#print axioms GcdOmegaGraphNestedColouringsThreshold.cardFactors_gcd_two_pow_mul
#print axioms GcdOmegaGraphNestedColouringsThreshold.deadline_add_two_pow_mul
#print axioms GcdOmegaGraphNestedColouringsThreshold.isNested_dilate
#print axioms GcdOmegaGraphNestedColouringsThreshold.isNested_mono
#print axioms GcdOmegaGraphNestedColouringsThreshold.isNested_halfLift
#print axioms GcdOmegaGraphNestedColouringsThreshold.isProperColouring_halfLift
#print axioms GcdOmegaGraphNestedColouringsThreshold.threshold_cmp_three_pow
#print axioms GcdOmegaGraphNestedColouringsThreshold.half_threshold
#print axioms GcdOmegaGraphNestedColouringsThreshold.exists_isNested_8959
#print axioms GcdOmegaGraphNestedColouringsThreshold.colorable_8960
