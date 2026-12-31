#!/usr/bin/env bash
set -euo pipefail

# Stage the 80 unmodified files from constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451
# into gln_wiring_check/ without touching our 6 wired transport/audit files.
# Optionally set GLN_REPO=/path/to/local/gln to reuse an existing clone.

GLN_REV="9924a353b78b2920c20fdf585ae0e302d6206451"
GLN_REPO="${GLN_REPO:-https://github.com/constantterm/gln.git}"
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TMP_CLONE="$SCRIPT_DIR/gln_upstream_tmp"

rm -rf "$TMP_CLONE"
git clone --filter=blob:none --no-checkout "$GLN_REPO" "$TMP_CLONE"
git -C "$TMP_CLONE" sparse-checkout init --no-cone
git -C "$TMP_CLONE" sparse-checkout set --no-cone \
  /GaussianModel/Foundations/PlanarCrossing/ \
  /AbcConjecture/Foundations/Statement/RingIdentity.lean \
  /AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean
git -C "$TMP_CLONE" checkout "$GLN_REV"

mkdir -p "$SCRIPT_DIR/GaussianModel/Foundations" \
         "$SCRIPT_DIR/AbcConjecture/Foundations/Statement" \
         "$SCRIPT_DIR/AbcConjecture/Foundations/DiagonalArgument"

cp -R "$TMP_CLONE/GaussianModel/Foundations/PlanarCrossing" "$SCRIPT_DIR/GaussianModel/Foundations/"
cp "$TMP_CLONE/AbcConjecture/Foundations/Statement/RingIdentity.lean" "$SCRIPT_DIR/AbcConjecture/Foundations/Statement/"
cp "$TMP_CLONE/AbcConjecture/Foundations/DiagonalArgument/RatedStatements.lean" "$SCRIPT_DIR/AbcConjecture/Foundations/DiagonalArgument/"
rm -rf "$TMP_CLONE"

echo "Staged 80 unmodified gln@${GLN_REV:0:8} files into $SCRIPT_DIR."
echo "Next steps:"
echo "  cd $SCRIPT_DIR"
echo "  lake exe cache get"
echo "  lake build AbcConjecture.Foundations.DiagonalArgument AbcConjecture.Foundations.DownstreamCheck AbcConjecture.Foundations.AxiomAudit"
echo "  lake env lean AbcConjecture/Foundations/AxiomAudit.lean"
echo "  lake env leanchecker -v --fresh AbcConjecture.Foundations.DownstreamCheck"
