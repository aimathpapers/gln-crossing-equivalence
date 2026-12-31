# Three-Way Equivalence & Formal Transport for `gln`'s `Seed.Claim` / `NoRingIdentity` Bottleneck

Standalone, pure-Mathlib Lean 4.34.1 **proof-compression and formal-transport** release for [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`). **Scope note:** this is a formal-transport and proof-compression artifact for `gln`'s 4-cycle crossing bottleneck (`GaussianFoundations.Seed.Claim` in `GaussianModel/Foundations/PlanarCrossing/`, 12,551 LOC, vs `AbcFoundations.NoRingIdentity` in `AbcConjecture/Foundations/DiagonalArgument/`, ~29.5K LOC) — it is **not** a verification of `gln`'s RH, abc, Langlands, or other headline conjectures.

## Exact Scope & What Is (and Is Not) Claimed

1. **Verbatim `gln` definitions (`Unification/Defs.lean`):**
   Sections 1–3 copy the definitions from `constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451` byte-for-byte (`logs/gln_defs_diff.log`):
   - `GaussianModel/Foundations/PlanarCrossing/Defs.lean` (`GaussianFoundations.Seed.{ofInt, Near, nearSpan, Rounds, crossing, IsSquare, IsThin, CrossingBuilt, Claim}`)
   - `AbcConjecture/Foundations/Statement/RingIdentity.lean` (`AbcFoundations.{crossing, RingTerm, RingTerm.value, RingIdentity, NoRingIdentity, NoRingIdentityHalf}`)
   - `AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean` (`AbcFoundations.Diagonal.{NormalForm, IsSignTensorNetworkContractionWire, side, RatedCrossingExpansion, RatedCayleyRouting}`)
   *(We do not claim a diff against Alpöge's separate Lean release; `AbcFoundations.NoRingIdentity` is taken directly from `gln`.)*

2. **Proven bidirectional three-way equivalence (`Unification/ThreeWayEquiv.lean`):**
   - `Unification.seedClaim_iff_noRingIdentity : GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity`
   - `Unification.seedClaim_iff_noModOrder : GaussianFoundations.Seed.Claim ↔ Unification.NoModOrder`
   - `Unification.noRingIdentity_iff_noModOrder : AbcFoundations.NoRingIdentity ↔ Unification.NoModOrder`
   *(Provenance & internal semantic audit — `../audits/audit_modle_eto_def41.md`: `Unification.ModLe` transcribes Eto's Definition 4.1 (`arXiv:2612.39031`, lines 665–678) specialized to 4-leg integral tensors; `Ub` and `NoModOrder` are our own blocked 4-cycle statement over `ModLe` — proved equivalent via `noRingIdentity_iff_noModOrder` to Alpöge's 4-cycle root statement in Eto Appendix F.4, Thm F.1, lines 4004–4008 — and `Defs.lean`'s `T1, T2` are opposite edge-pair tensors distinct from Eto §7.1's `T_{κ=1}, T_{κ=2}`. An internal line-by-line audit confirmed `ModLe` on 4-leg integral tensors with nonempty finite alphabets is **equivalent up to benign normalization** to Eto Def. 4.1 (`IsDyadicHeight H a` provably equivalent to Eto's reduced-denominator bound on `ℤ[1/2]`), and `NoModOrder` is an **exact semantic match** to `∃ b ≥ 1, X_2^{⊗b} ⋠_M U_b`; omitting `[∀ v, Nonempty]` in `ModLe` has zero effect on `NoModOrder` and does not block instantiating `ModularFlatOnSquare`/`ModSpectralPoint4` by extending with `0` on empty formats.)*

3. **Direct bridge bypassing `RatedCayleyRouting` (`Unification/CollapseRatedCrossing.lean`) & Real-Consumer Builds:**
   - `Unification.not_ratedCrossingExpansion_of_seedClaim : GaussianFoundations.Seed.Claim → ¬ AbcFoundations.Diagonal.RatedCrossingExpansion`
   - **Live 80-file zero-copied-definitions transport harness (`../gln_wiring_check/`):** Imports all 78 unmodified files of `gln`'s `PlanarCrossing/` + live `RingIdentity.lean` + live `RatedStatements.lean`, rebuilds `AbcFoundations.Diagonal.noRingIdentity` directly from `GaussianFoundations.Seed.claim` (9,009 jobs, 3 standard axioms, `leanchecker -v --fresh` `EXIT_CODE=0`).
   - **Full real-consumer build (`../gln_model_consumer_check/README.md`):** Replaces **only** `AbcConjecture/Foundations/DiagonalArgument.lean` in a sparse checkout of `gln` commit `9924a353` and compiles **both actual `gln` consumers** (`AbcConjecture/NumberFields/LiouvilleRule/Model.lean` -> `AbcNumberFields.G.modelExists`, and `AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean` -> `HeightLimitLattices.base`, exercising `Diagonal.noRingIdentity.liouvilleClass`) end-to-end: **10,636 jobs, `2942.32s`, `EXIT_CODE=0`**, all 6 live theorems on 3 standard axioms only, `leanchecker -v` passed on both (`13.67s`, `11.54s`).
   - **Exact net compression on `Model.lean` (`compute_closure.py`):** Original `1,854 files / 235,963 LOC` -> Replacement `1,711 files / 220,139 LOC` (`-224 files / -29,697 LOC` removed, `+81 files / +13,873 LOC` added for `PlanarCrossing` + transport, **net `-143 files / -15,824 LOC`, `6.71%` reduction**, since `Spectral/` remains reachable through `Tiling`). Full 129,496-file `gln` repo build has not been run, and Lean 4.34.1's `module` rule requires `DiagonalArgument.lean` to be non-`module` (matching both actual consumers `Model.lean` and `DegreeExists.lean`).

4. **One-way axiomatized bridges & elementary flat threshold (`Unification/ThreeWayEquiv.lean`):**
   - `Unification.hasModSpec4_implies_noModOrder : HasModSpec4 → NoModOrder` *(one-directional; assumes `ModSpectralPoint4` fields as hypotheses)*
   - `Unification.modularFlat_refutes_at_b8 : 2 * Real.sqrt 2 * (8 + Real.logb 2 9) < 32`
   - `Unification.modularFlat_not_modLe_at_b8`, `modularFlat_implies_seedClaim`, `modularFlat_implies_not_ratedCrossingExpansion` *(one-directional; assumes `ModularFlatOnSquare` fields as hypotheses)*
   - `Unification.wq_flat_threshold_six : ∀ q : ℕ, 6 ≤ q → 2 * Real.sqrt 2 * Real.log (2 * q) < 4 * Real.log q` *(proves the elementary real inequality; applying it to `W_Q` imports Eto's flat bounds as external inputs)*

## Verification & Reproducibility (`logs/`)

All logs in `logs/` are **complete, self-contained, from-zero runs** recording UTC timestamp, host, Lean/Lake versions, `gln` commit `9924a353`, Mathlib rev `d13f23b7`, exact command line, and explicit `EXIT_CODE=0`:

- **Toolchain:** `leanprover/lean4:v4.34.1`, Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Zero forbidden declarations** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`) in Lean code *(note: the prose word `sorry-free` appears in a docstring and `axiom` appears in `#print axioms` commands and comments in `AxiomCheck.lean`)*.
- **Published verbatim audit logs (`logs/`):**
  - `logs/sha256sums.txt` — SHA-256 locks for all 6 Lean files (`shasum -a 256 -c`: 6/6 OK).
  - `logs/gln_defs_diff.log` — complete verbatim `diff -u` against `constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451`.
  - `logs/build.log` — complete from-zero build of all 6 `Unification` modules (`2167/2173`..`2173/2173`; pre-built Mathlib read-only; `EXIT_CODE=0`).
  - `logs/axioms.log` — `#print axioms` output confirming all 12 headline theorems depend ONLY on `[propext, Classical.choice, Quot.sound]` (`EXIT_CODE=0`).
  - `logs/leanchecker.log` — `lake env leanchecker -v --fresh Unification` (`real 115.75s`, `EXIT_CODE=0`).

```bash
lake build Unification Unification.AxiomCheck
lake env lean Unification/AxiomCheck.lean
lake env leanchecker -v --fresh Unification
```

## Module Inventory

| File | LOC | Role |
|---|---:|---|
| `Unification.lean` | 4 | Root import module |
| `Unification/Defs.lean` | 222 | Verbatim `gln` definitions + `ModLe` / `NoModOrder` / one-way interfaces |
| `Unification/ApproximateSpans.lean` | 218 | Mathlib-only proofs of `rounds_of_mem`, `ofInt_mem_of_rounds`, `ofInt_mem_nearSpan_of_twoError` |
| `Unification/CollapseRatedCrossing.lean` | 360 | Direct proof of `Seed.Claim → ¬ RatedCrossingExpansion` |
| `Unification/ThreeWayEquiv.lean` | 2,439 | `Seed.Claim ↔ NoRingIdentity ↔ NoModOrder`, one-way bridges, `wq_flat_threshold_six` |
| `Unification/AxiomCheck.lean` | 24 | `#print axioms` verification for all 12 headline theorems |
| **Total** | **3,267** | **100% pure Mathlib, zero external proof imports** |

## SHA-256 Locks (Verified Against `leanchecker -v --fresh Unification`)

- `Unification.lean`: `e78c60b5ec99b73ef62758f1b873dca7769fd3c6633ece356e9f5676fe3bd0b4`
- `Unification/Defs.lean`: `0c40cf62b9698a21c2fd40704dc92fa2becce9f6f9e8759e978694149bd206d0`
- `Unification/ApproximateSpans.lean`: `cd5dba2306ea663375445aa4dbd6f55adb855fc968d758277673b4c8350edcb9`
- `Unification/CollapseRatedCrossing.lean`: `65eb7fae90e242b74a5ed732a368bd8e750e94dac0c5eeec026989e8b031c293`
- `Unification/ThreeWayEquiv.lean`: `30c274d82f236db6a7f9d80f0fb5f7e0e8a9ec67defda2c92cc83b27d6185584`
- `Unification/AxiomCheck.lean`: `eb6966f148736228c1018229d5bb2054cfbcad2ada532646ed8db62cba6d1b34`

## Related Work & What Is New Here

- **J. Washburn (Dec 16, 2026), *One Obstruction Under Two Proofs: What the OpenAI and Alpöge December 2026 Formal Libraries Share* (Zenodo, DOI `10.5281/zenodo.25314480`, version record `25314481`):** Proves the logical equivalence between OpenAI's `OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing` (`github.com/openai/math` commit `d8a83e95`, `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean`) and Alpöge's `ArithmeticProofFramework.DyadicCycleLowerBound` (`AndrewVSutherland/alpoge-anon-claude` commit `91ea0fd9`), and reports compiling a Lean 4.34.1 proof of that equivalence plus two cross-library exchange results on `[propext, Classical.choice, Quot.sound]`. However, Washburn explicitly notes that neither repository distributes those proof files, and the Zenodo deposit contains only the PDF (no public `.lean` source or verification logs).
- **Comparison of OpenAI's `NoCrossing` (`d8a83e95`) vs. `gln`'s `GaussianFoundations.Seed.Claim` (`9924a353`):** The two statements are structurally **different** (equivalent only by combining this repository's `Seed.Claim ↔ NoRingIdentity` with Washburn's reported `NoCrossing ↔ DyadicCycleLowerBound`, which has no public proof; not proved here; not identical and not identical up to renaming). OpenAI's `NoCrossing` negates `CrossingRule`, which approximates the crossing indicator directly up to `2^(A*w) * z ± 2^(-(A*w))` using `r ≤ 2^(w / D)` 4-bond (non-diagonal) integer-table contractions (`|t| ≤ 2^(C*w)`) weighted by `2^(t.e)` (`|t.e| ≤ C*w`). By contrast, `gln`'s `GaussianFoundations.Seed.Claim` negates `CrossingBuilt`, which places `ofInt ℚ (crossing (2^k))` inside `nearSpan ℚ (2^(-(C*k))) 𝓕` over `≤ 2^(δ*k)` 6-bond Boolean (`{0,1}`) tensor networks (`IsSquare`/`IsThin`, allowing subexponential diagonal bonds `ac, bd ≤ 2^(δ*k)`) with arbitrary real/rational linear combinations and no explicit coefficient height rate.
- **Eto (Dec 2026), *The Integers We Thought We Knew: Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI* (`arXiv:2612.39031`):** Introduces the two-error modular tensor preorder `⪯_M` (Definition 4.1) and surveys the shared geometric core of Alpöge and OpenAI with Lean formalizations of some results reported in the paper; that Lean library is not public.
- **What is new here:**
  1. **Public, reproducible Lean 4.34.1 + `leanchecker` formalization of the three-way equivalence and direct bridge:** Complete public `.lean` sources, SHA-256 locks, and from-zero logs proving `GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity ↔ Unification.NoModOrder` (connecting `gln`'s structurally different `nearSpan ℚ` / 6-bond Boolean `IsThin` root both to `NoRingIdentity` and to Eto Definition 4.1's `ModLe`), plus the direct 360-LOC proof `GaussianFoundations.Seed.Claim → ¬ AbcFoundations.Diagonal.RatedCrossingExpansion` bypassing `RatedCayleyRouting`.
  2. **Public bidirectional live transport and end-to-end real-consumer proof compression inside `constantterm/gln` (`9924a353`):** Forward zero-copied-definitions replacement of `AbcConjecture/Foundations/DiagonalArgument.lean` compiling both actual downstream `gln` consumers (`Model.lean` and `DegreeExists.lean`, 10,636 jobs, net `-143 files / -15,824 LOC`, `6.71%` reduction on `Model.lean`, `../gln_model_consumer_check/`), and reverse transport from unmodified original `DiagonalArgument.lean` to `GaussianFoundations.Seed.Claim` with `PlanarCrossing/Main.lean` absent (`../gln_reverse_transport_check/`, 9,272 jobs).
  3. **Saved cross-repository alpha-equivalence diff (`../audits/alpoge_ringidentity_diff.log`):** Verifies directly that `AndrewVSutherland/alpoge-anon-claude`'s `DyadicFourCycleTable.lean` (commit `d4095ece`) is identical up to renaming to `gln`'s `RingIdentity.lean` (lines 1–35 across all 15/15 projects; full 83-line file across 13/15 projects), formally linking `AbcFoundations.NoRingIdentity` to Alpöge's `DyadicCycleLowerBound`.
  4. **One-way Lean interfaces & flat threshold:** `HasModSpec4 → NoModOrder`, `ModularFlatOnSquare → Seed.Claim`, and the Lean-checked real inequality `wq_flat_threshold_six`, paired with an internal semantic audit of `ModLe` against Eto Definition 4.1 (`../audits/audit_modle_eto_def41.md`).
