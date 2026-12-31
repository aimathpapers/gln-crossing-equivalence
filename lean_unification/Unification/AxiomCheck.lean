import Unification.Defs
import Unification.ApproximateSpans
import Unification.CollapseRatedCrossing
import Unification.ThreeWayEquiv

/-!
# Axiom Verification Audit

Prints the exact axiom footprint of every headline theorem in the standalone Mathlib-only
unification library. Every declaration must depend ONLY on `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms GaussianFoundations.Seed.rounds_of_mem
#print axioms GaussianFoundations.Seed.ofInt_mem_of_rounds
#print axioms Unification.not_ratedCrossingExpansion_of_seedClaim
#print axioms Unification.seedClaim_iff_noRingIdentity
#print axioms Unification.seedClaim_iff_noModOrder
#print axioms Unification.noRingIdentity_iff_noModOrder
#print axioms Unification.hasModSpec4_implies_noModOrder
#print axioms Unification.modularFlat_refutes_at_b8
#print axioms Unification.modularFlat_not_modLe_at_b8
#print axioms Unification.modularFlat_implies_seedClaim
#print axioms Unification.modularFlat_implies_not_ratedCrossingExpansion
#print axioms Unification.wq_flat_threshold_six
