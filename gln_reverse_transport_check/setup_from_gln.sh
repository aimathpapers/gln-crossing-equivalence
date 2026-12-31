#!/usr/bin/env bash
set -euo pipefail

# Stage a clean sparse checkout of constantterm/gln@9924a353 keeping the ORIGINAL
# unmodified AbcConjecture/Foundations/DiagonalArgument.lean (with PlanarCrossing/Main.lean
# ABSENT), adding Unification/ and the single non-module ReverseTransportCheck.lean.
# Optionally set GLN_REPO=/path/to/local/gln to reuse an existing clone.

GLN_REV="9924a353b78b2920c20fdf585ae0e302d6206451"
GLN_REPO="${GLN_REPO:-https://github.com/constantterm/gln.git}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
WORK_DIR="${WORK_DIR:-$SCRIPT_DIR/gln_upstream_tmp}"

rm -rf "$WORK_DIR"
git clone --filter=blob:none --no-checkout "$GLN_REPO" "$WORK_DIR"
git -C "$WORK_DIR" sparse-checkout init --no-cone
git -C "$WORK_DIR" sparse-checkout set --no-cone \
  /lean-toolchain \
  /lakefile.toml \
  /lake-manifest.json \
  /AbcConjecture/Foundations/DiagonalArgument.lean \
  /AbcConjecture/Foundations/DiagonalArgument/ \
  /AbcConjecture/Foundations/Models/ \
  /AbcConjecture/Foundations/Spectral/ \
  /AbcConjecture/Foundations/Statement/ \
  /AbcConjecture/Preliminaries/Tensor/ \
  /GaussianModel/Foundations/PlanarCrossing/Defs.lean \
  /GaussianModel/Foundations/PlanarCrossing/ApproximateSpans.lean
git -C "$WORK_DIR" checkout "$GLN_REV"

cp -R "$SCRIPT_DIR/Unification" "$WORK_DIR/"
cp "$SCRIPT_DIR/ReverseTransportCheck.lean" "$WORK_DIR/ReverseTransportCheck.lean"
cp "$SCRIPT_DIR/lakefile_reverse.toml" "$WORK_DIR/lakefile_reverse.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

echo "Staged reverse-transport tree at $WORK_DIR (ORIGINAL DiagonalArgument.lean untouched; PlanarCrossing/Main.lean absent)."
echo "Next steps:"
echo "  cd $WORK_DIR"
echo "  lake -f lakefile_reverse.toml exe cache get"
echo "  lake -f lakefile_reverse.toml build ReverseTransportCheck"
echo "  printf 'import ReverseTransportCheck\n#print axioms AbcFoundations.Diagonal.noRingIdentity\n#print axioms Unification.seedClaim_iff_noRingIdentity\n#print axioms ReverseTransportCheck.seedClaim_from_original_diagonal\n' | lake -f lakefile_reverse.toml env lean --stdin"
echo "  lake -f lakefile_reverse.toml env leanchecker -v ReverseTransportCheck"
