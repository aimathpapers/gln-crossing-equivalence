import GaussianModel.Foundations.PlanarCrossing.Main
import Unification.SeedEquivNoRing

/-!
# Live Drop-in Replacement for `gln`'s `AbcConjecture/Foundations/DiagonalArgument.lean`

Proves `gln`'s exact exported theorem `AbcFoundations.Diagonal.noRingIdentity : AbcFoundations.NoRingIdentity`
(and `not_ratedCrossingExpansion : ¬ AbcFoundations.Diagonal.RatedCrossingExpansion`) directly from
`gln`'s live `GaussianFoundations.Seed.claim`, without importing any proof files from
`AbcConjecture/Foundations/DiagonalArgument/` (only `RatedStatements.lean` for the bonus
`RatedCrossingExpansion` theorem) or `AbcConjecture/Foundations/Spectral/RatedClass.lean`.

Note on Lean 4.34.1 `module` system: `GaussianModel/Foundations/PlanarCrossing/Main.lean` is a
non-`module` file, so this file is also non-`module` (matching `gln`'s downstream consumer
`AbcConjecture/NumberFields/LiouvilleRule/Model.lean`, which is likewise non-`module`). Any
downstream `module`-file consumer in `gln` would require adding `module` headers to `PlanarCrossing/`.
-/

namespace AbcFoundations.Diagonal

theorem noRingIdentity : NoRingIdentity :=
  Unification.seedClaim_iff_noRingIdentity.1 GaussianFoundations.Seed.claim

theorem not_ratedCrossingExpansion : ¬ RatedCrossingExpansion :=
  Unification.not_ratedCrossingExpansion_of_seedClaim GaussianFoundations.Seed.claim

end AbcFoundations.Diagonal
