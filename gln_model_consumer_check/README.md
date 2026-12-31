# Full Real-Consumer Build Verification (`gln_model_consumer_check/`)

This directory is a clean sparse checkout of **`constantterm/gln`** at commit `9924a353b78b2920c20fdf585ae0e302d6206451` where **only `AbcConjecture/Foundations/DiagonalArgument.lean`** is replaced (importing our 1,335-LOC zero-copied-definitions `Unification/` transport and `gln`'s unmodified `GaussianModel/Foundations/PlanarCrossing/Main.lean`), and **both actual downstream consumers of `AbcConjecture.Foundations.DiagonalArgument` in `gln` are compiled end-to-end in Lean 4.34.1**:

1. **`AbcConjecture/NumberFields/LiouvilleRule/Model.lean`** (`AbcNumberFields.G.modelExists`), which calls `Diagonal.noRingIdentity.liouvilleClass` (exercising the full `NoRingIdentity.nonTree -> NonTree.plane -> PlaneMod.liouvilleClass` chain via `Tiling.WeightedValues.Defs -> Spectral -> Spectral.Main`).
2. **`AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean`** (`HeightLimitLattices.base`), which likewise calls `Diagonal.noRingIdentity.liouvilleClass` and feeds it into `Tiling.model`, `arith_of_model`, and `nonempty_degree`.

## Exact Static Import-Closure Accounting (Verified by `compute_closure.py`)

- **`AbcConjecture/NumberFields/LiouvilleRule/Model.lean`:**
  - Original closure: **1,854 files, 235,963 LOC**
  - Replacement closure: **1,711 files, 220,139 LOC**
  - Removed: **224 files, 29,697 LOC** (219 `DiagonalArgument/*` + 5 `Preliminaries/Tensor/*`)
  - Added: **81 files, 13,873 LOC** (78 unmodified `PlanarCrossing/*` files = 12,551 LOC + 3 `Unification/*` transport files + 9-line delta in `DiagonalArgument.lean`)
  - **Net reduction: -143 files, -15,824 LOC (6.71% of the `Model.lean` import closure)**
  - *(Note: `AbcConjecture/Foundations/Spectral/` remains reachable through `Tiling`, so this is a net ~15.8K-LOC compression of the `Model.lean` closure, not a net 29.5K-LOC elimination.)*
- **`AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean`:**
  - Replacement closure: **968 files, 123,174 LOC** (union with `Model.lean` is **1,712 files**; both consumers are unmodified non-`module` Lean files).

## Scope & Framing

This is a **formal-transport and proof-compression verification** of `gln`'s `Seed.Claim`/`NoRingIdentity` bottleneck across its actual downstream consumers — **not** a verification of `gln`'s RH, abc, Langlands, or other headline mathematical claims, and **not** a full build of the entire 129,496-file `gln` repository.

## Complete Self-Contained Audit Logs (`logs/`)

All logs record UTC timestamp, host, Lean/Lake version, `gln` commit `9924a353`, Mathlib rev `d13f23b7`, exact command line, and explicit `EXIT_CODE=0`:

- `logs/build.log` (2,387 lines): `lake -f lakefile_consumers.toml --offline build AbcConjecture.NumberFields.LiouvilleRule.Model AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists AbcConjecture.NumberFields.LiouvilleRule.ConsumerAudit` -> **Build completed successfully (10,636 jobs)** in `2942.32s` (`49m02s`), `EXIT_CODE=0`.
- `logs/axioms.log`: All 6 live theorems — `GaussianFoundations.Seed.claim`, `Unification.seedClaim_iff_noRingIdentity`, `AbcFoundations.Diagonal.noRingIdentity`, `AbcFoundations.Diagonal.not_ratedCrossingExpansion`, `AbcNumberFields.G.modelExists`, and `HeightLimitLattices.base` — depend **ONLY** on `[propext, Classical.choice, Quot.sound]`, `EXIT_CODE=0`.
- `logs/leanchecker_consumers.log`: `lake -f lakefile_consumers.toml env leanchecker -v` passed on `AbcConjecture.NumberFields.LiouvilleRule.Model` (`13.67s`, `EXIT_CODE_MODEL=0`) and `AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists` (`11.54s`, `EXIT_CODE_DEGREEEXISTS=0`), `EXIT_CODE=0`.
- `logs/sha256sums.txt`: SHA-256 locks verified 7/7 OK via `shasum -a 256 -c logs/sha256sums.txt`.
