# Reverse Live Transport Check (`gln_reverse_transport_check/`)

In a clean sparse checkout of **`constantterm/gln`** at commit `9924a353b78b2920c20fdf585ae0e302d6206451` keeping the **original unmodified `AbcConjecture/Foundations/DiagonalArgument.lean`** (with `GaussianModel/Foundations/PlanarCrossing/Main.lean` **absent** from the tree; only `Defs.lean` and `ApproximateSpans.lean` are checked out), this check adds our zero-copied-definitions `Unification/` transport library and **one non-module file** (`ReverseTransportCheck.lean`) proving:

```lean
theorem seedClaim_from_original_diagonal : GaussianFoundations.Seed.Claim :=
  Unification.seedClaim_iff_noRingIdentity.2 AbcFoundations.Diagonal.noRingIdentity
```

## Verification Logs (`logs/`)

- `logs/build.log`: `lake -f lakefile_reverse.toml --offline build ReverseTransportCheck` — **9,272 jobs, `435.69s`, `EXIT_CODE=0`** (`git diff -- '*.lean'` = `0 bytes`, `PlanarCrossing/Main.lean` absent).
- `logs/axioms.log`: `AbcFoundations.Diagonal.noRingIdentity`, `Unification.seedClaim_iff_noRingIdentity`, and `ReverseTransportCheck.seedClaim_from_original_diagonal` all depend **only** on `[propext, Classical.choice, Quot.sound]`, `EXIT_CODE=0`.
- `logs/leanchecker.log`: `lake -f lakefile_reverse.toml env leanchecker -v ReverseTransportCheck` — **`6.32s`, `EXIT_CODE=0`**.
- `logs/sha256sums.txt`: SHA-256 locks for original `DiagonalArgument.lean`, all 3 `Unification/` files, and `ReverseTransportCheck.lean` (`5/5 OK`).

Run `./setup_from_gln.sh` to stage upstream `gln@9924a353` and reproduce locally.
