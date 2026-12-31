import AbcConjecture.Foundations.DiagonalArgument
import Unification.SeedEquivNoRing

/-!
Non-module reverse-transport check in a clean checkout of `constantterm/gln` commit
`9924a353b78b2920c20fdf585ae0e302d6206451` keeping the ORIGINAL unmodified
`AbcConjecture/Foundations/DiagonalArgument.lean` (and with `PlanarCrossing/Main.lean` absent):
derives `GaussianFoundations.Seed.Claim` directly from `AbcFoundations.Diagonal.noRingIdentity`
via `Unification.seedClaim_iff_noRingIdentity.2`.
-/

namespace ReverseTransportCheck

theorem seedClaim_from_original_diagonal : GaussianFoundations.Seed.Claim :=
  Unification.seedClaim_iff_noRingIdentity.2 AbcFoundations.Diagonal.noRingIdentity

end ReverseTransportCheck
