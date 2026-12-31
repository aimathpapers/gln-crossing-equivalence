# `gln`'s `Seed.Claim` and `NoRingIdentity` Are Logically Equivalent: Public Lean 4.34.1 Proof and Bidirectional Live Transport

**Zenodo Archive (v1.0.0):** [`10.5281/zenodo.25853302`](https://doi.org/10.5281/zenodo.25853302)

This repository gives a public, self-contained, `leanchecker`-verified Lean 4.34.1 proof that the two independent 4-cycle crossing bottlenecks in [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`) — `GaussianFoundations.Seed.Claim` (`GaussianModel/Foundations/PlanarCrossing/`, 12,551 LOC) and `AbcFoundations.NoRingIdentity` (`AbcConjecture/Foundations/DiagonalArgument/`, ~29.5K LOC) — are **logically equivalent** without using either library's proof of either statement, and wires that equivalence live into `gln@9924a353` in **both directions**. It also verifies that `gln`'s `RingIdentity.lean` is **identical up to renaming** to `DyadicFourCycleTable.lean` in [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude) (`d4095ece`), establishing that `AbcFoundations.NoRingIdentity` is that release's `DyadicCycleLowerBound`.

> **Scope — What This Does and Does Not Show:**
> This is a **proof-compression and formal-transport result** about `gln`'s dependency structure (directly addressing Open Question #4 of [`leenathomas01/gln-proof-forensics`](https://github.com/leenathomas01/gln-proof-forensics): *"How close are the two crossing theorems, mathematically?"*). It says **nothing** about whether either crossing proof is mathematically sound beyond what Lean's kernel accepts, whether any `gln` headline theorem (RH, abc, Langlands, etc.) faithfully expresses its mathematical name, or anything new about prime numbers. The full 129,496-file `gln` repository was not rebuilt.

---

## Summary of Verified Artifacts

Toolchain pinned across all builds: **Lean `v4.34.1`** (`5045d0056413266e57c625dcd7c365b10e377c52`), **Lake `5.0.0`**, **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**. Every theorem listed below depends **only** on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe`.

| Directory / File | Role | Build & Axiom Audit | Independent Kernel Replay (`leanchecker`) |
| :--- | :--- | :--- | :--- |
| [`lean_unification/`](lean_unification/) | Standalone 3,267-LOC pure-Mathlib package proving `Seed.Claim ↔ NoRingIdentity ↔ NoModOrder`, 360-LOC `Seed.Claim → ¬ RatedCrossingExpansion`, one-way axiomatized bridges, and `wq_flat_threshold_six` (over verbatim `gln` defs). | `2,173 jobs`, `EXIT_CODE=0`, 12/12 theorems on 3 standard axioms ([`logs/`](lean_unification/logs/)). | `leanchecker -v --fresh Unification`: `115.75s`, `EXIT_CODE=0`. |
| [`gln_wiring_check/`](gln_wiring_check/) | Live zero-copied-definitions forward harness: compiles all 78 unmodified `PlanarCrossing/` files + live `RingIdentity.lean` & `RatedStatements.lean`, rebuilding `AbcFoundations.Diagonal.noRingIdentity` directly from `GaussianFoundations.Seed.claim` (1,335 LOC transport; 889 LOC for `Seed.Claim ↔ NoRingIdentity`). | `9,009 jobs`, `EXIT_CODE=0`, 80-file SHA-256 diff exact match, 7/7 live theorems on 3 standard axioms ([`logs/`](gln_wiring_check/logs/)). | `leanchecker -v --fresh AbcConjecture.Foundations.DownstreamCheck`: `EXIT_CODE=0`. |
| [`gln_model_consumer_check/`](gln_model_consumer_check/) | Full forward real-consumer build: replaces **only** `AbcConjecture/Foundations/DiagonalArgument.lean` in `gln@9924a353` and builds **both actual downstream `gln` consumers** (`AbcConjecture/NumberFields/LiouvilleRule/Model.lean` and `AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean`, exercising `Diagonal.noRingIdentity.liouvilleClass`). | `10,636 jobs`, `2942.32s`, `EXIT_CODE=0`, 6/6 live theorems on 3 standard axioms ([`logs/`](gln_model_consumer_check/logs/)). | `leanchecker -v` on `Model` (`13.67s`) & `DegreeExists` (`11.54s`): `EXIT_CODE=0`. |
| [`gln_reverse_transport_check/`](gln_reverse_transport_check/) | Reverse live transport: keeps **original unmodified** `AbcConjecture/Foundations/DiagonalArgument.lean` (with `PlanarCrossing/Main.lean` absent) and adds one non-module file (`ReverseTransportCheck.lean`) proving `GaussianFoundations.Seed.Claim` from `Unification.seedClaim_iff_noRingIdentity.2 AbcFoundations.Diagonal.noRingIdentity`. | `9,272 jobs`, `435.69s`, `EXIT_CODE=0`, `git diff -- '*.lean'` = `0 bytes`, 3/3 theorems on 3 standard axioms ([`logs/`](gln_reverse_transport_check/logs/)). | `leanchecker -v ReverseTransportCheck`: `6.32s`, `EXIT_CODE=0`. |
| [`audits/alpoge_ringidentity_diff.log`](audits/alpoge_ringidentity_diff.log) | Exact diff & 14-symbol bijective renaming verification between `alpoge-anon-claude@d4095ece` (`DyadicFourCycleTable.lean`) and `gln@9924a353` (`RingIdentity.lean`). | **Identical up to renaming:** lines 1–35 (all 6 declarations/statements) across all 15/15 projects; full 83-line file across 13/15 projects (`01`..`13`). | `EXIT_CODE=0`. |
| [`audits/audit_modle_eto_def41.md`](audits/audit_modle_eto_def41.md) | Internal line-by-line semantic audit of `Unification.ModLe` and `Unification.NoModOrder` against Eto Definition 4.1 (`arXiv:2612.39031`, lines 665–678). | `ModLe` equivalent up to benign normalization on 4-leg integral tensors with nonempty finite alphabets; `NoModOrder` exact match to `∃ b ≥ 1, X_2^{⊗b} ⋠_M U_b`. | Internal audit (not externally refereed). |

### Exact Net Compression on `gln`'s Real Consumer (`Model.lean`)
Replacing `AbcConjecture/Foundations/DiagonalArgument.lean` removes 224 files (29,697 LOC: 219 `DiagonalArgument/*` + 5 `Preliminaries/Tensor/*`) and adds 81 files (13,873 LOC: 78 unmodified `PlanarCrossing/*` + 3 `Unification/*` + 9-line delta), yielding a **net reduction of `-143 files / -15,824 LOC` (`6.71%` of `Model.lean`'s 235,963-LOC closure -> 220,139 LOC)**, because `AbcConjecture/Foundations/Spectral/` remains reachable through `Tiling`. Note also that Lean 4.34.1 forbids importing non-`module` `PlanarCrossing/Main.lean` from a `module` file, so the replacement `DiagonalArgument.lean` is non-`module` (matching both real consumers `Model.lean` and `DegreeExists.lean`).

---

## Reproducing Locally

1. **Standalone package (no `gln` clone required):**
   ```bash
   cd lean_unification
   lake exe cache get
   lake build Unification Unification.AxiomCheck
   lake env lean Unification/AxiomCheck.lean
   lake env leanchecker -v --fresh Unification
   ```
2. **Live `gln` transport directories (`gln_wiring_check/`, `gln_model_consumer_check/`, `gln_reverse_transport_check/`):**
   Upstream `gln` proof trees are not redistributed here. Each directory includes a `setup_from_gln.sh` script that fetches the required unmodified files from `https://github.com/constantterm/gln` at commit `9924a353b78b2920c20fdf585ae0e302d6206451` (or from a local clone via `GLN_REPO=/path/to/gln ./setup_from_gln.sh`), downloads Mathlib cache (`lake exe cache get`), and runs the build, axiom printout, and `leanchecker` replay.

---

## Related Work and What Is New Here

- **J. Washburn (Dec 16, 2026), *One Obstruction Under Two Proofs: What the OpenAI and Alpöge December 2026 Formal Libraries Share* (Zenodo, DOI `10.5281/zenodo.25314480`, record `25314481`):** Proves the logical equivalence between OpenAI's `NoCrossing` (`github.com/openai/math@d8a83e95`, `lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean`) and Alpöge's `DyadicCycleLowerBound` (`AndrewVSutherland/alpoge-anon-claude@91ea0fd9`), and reports compiling a Lean 4.34.1 proof plus two exchange results on `[propext, Classical.choice, Quot.sound]`. Washburn notes that neither repository distributes those proof files, and the Zenodo deposit contains only the PDF (no public `.lean` source or build logs).
- **OpenAI's `NoCrossing` (`d8a83e95`) vs. `gln`'s `GaussianFoundations.Seed.Claim` (`9924a353`):** The two statements are structurally **different** (equivalent only by combining this repository's `Seed.Claim ↔ NoRingIdentity` with Washburn's reported `NoCrossing ↔ DyadicCycleLowerBound`, which has no public proof; not proved here; not identical and not identical up to renaming). `NoCrossing` negates `CrossingRule` (direct `2^(A*w) * z ± 2^(-A*w)` approximation via `r ≤ 2^(w/D)` 4-bond integer-table contractions weighted by `2^(t.e)` with explicit height rate `C`), whereas `Seed.Claim` negates `CrossingBuilt` (`nearSpan ℚ (2^(-(C*k))) 𝓕` over `≤ 2^(δ*k)` 6-bond Boolean `{0,1}` tensor networks `IsSquare`/`IsThin`, including diagonal bonds `ac, bd ≤ 2^(δ*k)`, with arbitrary real/rational linear combinations and no explicit coefficient height rate).
- **T. Eto (Dec 2026), *The Integers We Thought We Knew: Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI* (`arXiv:2612.39031`):** Introduces the two-error modular tensor preorder `⪯_M` (Definition 4.1) and surveys the shared geometric core of Alpöge and OpenAI with Lean formalizations of some results reported in the paper; that Lean library is not public.
- **What is new here:**
  1. Public, reproducible Lean 4.34.1 + `leanchecker` proof (complete source, SHA-256 locks, from-zero logs) of `GaussianFoundations.Seed.Claim ↔ AbcFoundations.NoRingIdentity ↔ Unification.NoModOrder` and the direct 360-LOC bridge `Seed.Claim → ¬ RatedCrossingExpansion` bypassing `RatedCayleyRouting`.
  2. Public bidirectional live zero-copied-definitions transport inside `constantterm/gln@9924a353`: forward replacement compiling both real downstream consumers (`Model.lean` and `DegreeExists.lean`, net `-15,824 LOC` / `6.71%` on `Model.lean`) and reverse transport from original unmodified `DiagonalArgument.lean` to `Seed.Claim` with `PlanarCrossing/Main.lean` absent.
  3. Saved cross-repository alpha-equivalence diff (`audits/alpoge_ringidentity_diff.log`) establishing `gln`'s `RingIdentity.lean` is identical up to renaming to `alpoge-anon-claude`'s `DyadicFourCycleTable.lean`.
  4. One-way Lean interfaces (`HasModSpec4`, `ModularFlatOnSquare`), the Lean-checked real inequality `wq_flat_threshold_six`, and an internal semantic audit of `ModLe` against Eto Definition 4.1 (`audits/audit_modle_eto_def41.md`).

---

## AI-Assistance Disclosure

This repository — including the Lean 4 proofs, verification harnesses, audit scripts, internal semantic audit, and documentation — was produced with AI assistance using **Hermes Agent** (Nous Research) powered by **Google Gemini** (via OpenRouter), verified locally with **Lean `v4.34.1`**, **Mathlib `d13f23b7`**, **`leanchecker`**, and **Python 3.12**. The author is not a professional mathematician; every formal claim is strictly limited to what the Lean kernel and `leanchecker` accept under `[propext, Classical.choice, Quot.sound]`, and prose commentary / internal audits await independent human review. Corrections are welcome.

## Licensing

Original files in this repository are released under the **Apache License, Version 2.0** (`LICENSE`). See [`NOTICE`](NOTICE) for full Apache-2.0 attributions covering `constantterm/gln`, `AndrewVSutherland/alpoge-anon-claude` (Levent Alpöge and Andrew V. Sutherland), and Mathlib4.
