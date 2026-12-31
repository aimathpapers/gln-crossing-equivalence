# Live `gln` Transport & Downstream Rebuild Harness (`gln_wiring_check/`)

This Lean 4.34.1 project wires our transport proofs directly against **`constantterm/gln`'s live declarations** (commit `9924a353b78b2920c20fdf585ae0e302d6206451`) — with **zero copied definitions** — compiles all 78 unmodified files of `gln`'s `GaussianModel/Foundations/PlanarCrossing/` (~12.5K LOC), and rebuilds `gln`'s exact exported theorem

```lean
AbcFoundations.Diagonal.noRingIdentity : AbcFoundations.NoRingIdentity
```

directly from `gln`'s live `GaussianFoundations.Seed.claim`, without importing any of the ~29.5K-LOC proof files in `AbcConjecture/Foundations/DiagonalArgument/` (only `RatedStatements.lean` for the bonus `¬ RatedCrossingExpansion` theorem) or `AbcConjecture/Foundations/Spectral/RatedClass.lean`.

## Exact Scope & `module`-System Caveat

1. **Unmodified `gln` source files (80 files, verified byte-for-byte via `logs/source_diff.log`):**
   - `GaussianModel/Foundations/PlanarCrossing/**` (78 `.lean` files, unmodified from `gln` commit `9924a353`)
   - `AbcConjecture/Foundations/Statement/RingIdentity.lean` (unmodified from `gln` commit `9924a353`)
   - `AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean` (unmodified from `gln` commit `9924a353`)
2. **Wired transport & drop-in replacement (1,335 LOC total across 4 files, zero copied `gln` definitions):**
   - `Unification/TwoErrorBridge.lean` (63 LOC): imports live `GaussianModel.Foundations.PlanarCrossing.ApproximateSpans` and proves `ofInt_mem_nearSpan_of_twoError`.
   - `Unification/CollapseRatedCrossing.lean` (361 LOC): imports live `RatedStatements` and proves `GaussianFoundations.Seed.Claim → ¬ AbcFoundations.Diagonal.RatedCrossingExpansion`.
   - `Unification/SeedEquivNoRing.lean` (889 LOC): imports live `RingIdentity` and proves `GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity`.
   - `AbcConjecture/Foundations/DiagonalArgument.lean` (22 LOC): exports `AbcFoundations.Diagonal.noRingIdentity : AbcFoundations.NoRingIdentity` directly from `GaussianFoundations.Seed.claim` (and `not_ratedCrossingExpansion`).
   - `AbcConjecture/Foundations/DownstreamCheck.lean` (18 LOC): tests a downstream non-`module` consumer importing `AbcConjecture.Foundations.DiagonalArgument` (matching `gln`'s actual consumer `AbcConjecture/NumberFields/LiouvilleRule/Model.lean`).
3. **Lean 4.34.1 `module`-system finding:**
   - `gln`'s `GaussianModel/Foundations/PlanarCrossing/Main.lean` is a non-`module` file, and Lean 4.34.1 forbids importing a non-`module` file from a `module` file (`cannot import non-'module' ... from 'module'`).
   - `gln`'s downstream consumer `AbcConjecture/NumberFields/LiouvilleRule/Model.lean` is itself non-`module`, so a non-`module` `DiagonalArgument.lean` works for `Model.lean` (note `Model.lean` also calls `.liouvilleClass` from `AbcConjecture.Foundations.Spectral.Main`, which in unmodified `gln` entered transitively through `RatedClass`, so `Model.lean` or `DiagonalArgument.lean` would retain `import AbcConjecture.Foundations.Spectral.Main` if `RatedClass` is dropped).
   - If any downstream `module` file in `gln` ever imported `AbcConjecture.Foundations.DiagonalArgument`, `PlanarCrossing/` would need `module` headers added first.
   - Note also: this harness rebuilds `noRingIdentity` and `DownstreamCheck` over all 80 live `gln` source files, NOT the entire 129,496-file `gln` repository.

## Verification Artifacts (`logs/`)

All logs are complete, self-contained, from-zero runs recording UTC timestamp, host, Lean/Lake versions, `gln` commit `9924a353`, Mathlib rev `d13f23b7`, exact command, and explicit `EXIT_CODE=0`:

- `logs/build.log` (141 lines): complete from-zero build of all 86 project files (`8924/9009` through `9009/9009`; pre-built Mathlib read-only) -> **Build completed successfully (9,009 jobs)**, `EXIT_CODE=0`.
- `logs/axioms.log`: All 7 live theorems (`GaussianFoundations.Seed.claim`, `Unification.seedClaim_iff_noRingIdentity`, `Unification.not_ratedCrossingExpansion_of_seedClaim`, `AbcFoundations.Diagonal.noRingIdentity`, `AbcFoundations.Diagonal.not_ratedCrossingExpansion`, and both `DownstreamCheck` theorems) depend **ONLY** on `[propext, Classical.choice, Quot.sound]`, `EXIT_CODE=0`.
- `logs/source_diff.log` (93 lines): recursive `diff -rq`, unified `diff -u`, and **complete 80-file SHA-256 manifest** confirming exact byte-for-byte match against `gln` commit `9924a353`, `EXIT_CODE=0`.
- `logs/leanchecker_module.log`: `lake env leanchecker -v` passed on `DownstreamCheck`, `SeedEquivNoRing`, and `PlanarCrossing.Main` (`EXIT_CODE=0`).
- `logs/leanchecker_fresh.log` (mirrored to `logs/leanchecker.log`): post-docstring-fix full all-of-Mathlib `--fresh` replay of `AbcConjecture.Foundations.DownstreamCheck` **PASSED** (`EXIT_CODE=0`).
- `logs/sha256sums.txt`: SHA-256 locks for all 6 wired transport files (`shasum -a 256 -c`: 6/6 OK).

For the full end-to-end build of **both actual `gln` consumers** (`AbcConjecture/NumberFields/LiouvilleRule/Model.lean` and `AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean`, 10,636 jobs, net `-15,824 LOC` / `6.71%` reduction on `Model.lean`), see `../gln_model_consumer_check/README.md`.
