import AbcConjecture.Foundations.DiagonalArgument

/-!
Verifies that a downstream non-`module` file (matching `gln`'s actual consumer
`AbcConjecture/NumberFields/LiouvilleRule/Model.lean`) imports
`AbcConjecture.Foundations.DiagonalArgument` and consumes
`AbcFoundations.Diagonal.noRingIdentity` with exact type `AbcFoundations.NoRingIdentity`.
-/

namespace AbcFoundations.DownstreamCheck

theorem uses_noRingIdentity : AbcFoundations.NoRingIdentity :=
  AbcFoundations.Diagonal.noRingIdentity

theorem uses_not_ratedCrossingExpansion : ¬ AbcFoundations.Diagonal.RatedCrossingExpansion :=
  AbcFoundations.Diagonal.not_ratedCrossingExpansion

end AbcFoundations.DownstreamCheck
