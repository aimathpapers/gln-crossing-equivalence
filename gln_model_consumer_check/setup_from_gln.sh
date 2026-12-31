#!/usr/bin/env bash
set -euo pipefail

# Stage a clean sparse checkout of constantterm/gln@9924a353 covering both actual
# downstream consumers of AbcConjecture.Foundations.DiagonalArgument:
#   1. AbcConjecture/NumberFields/LiouvilleRule/Model.lean
#   2. AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/DegreeExists.lean
# replacing ONLY AbcConjecture/Foundations/DiagonalArgument.lean with our wired file.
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
  /AbcConjecture/ \
  /GaussianModel/Foundations/PlanarCrossing/ \
  /AbelianVarieties/PadicPeriodBound/HeightLimitLattices/ComplexReduction/
git -C "$WORK_DIR" checkout "$GLN_REV"

cp -R "$SCRIPT_DIR/Unification" "$WORK_DIR/"
cp "$SCRIPT_DIR/AbcConjecture/Foundations/DiagonalArgument.lean" "$WORK_DIR/AbcConjecture/Foundations/DiagonalArgument.lean"
cp "$SCRIPT_DIR/AbcConjecture/NumberFields/LiouvilleRule/ConsumerAudit.lean" "$WORK_DIR/AbcConjecture/NumberFields/LiouvilleRule/ConsumerAudit.lean"
cp "$SCRIPT_DIR/lakefile_consumers.toml" "$WORK_DIR/lakefile_consumers.toml"
cp "$SCRIPT_DIR/lake-manifest.json" "$WORK_DIR/lake-manifest.json"

echo "Staged real-consumer build tree at $WORK_DIR."
echo "Next steps:"
echo "  cd $WORK_DIR"
echo "  lake -f lakefile_consumers.toml exe cache get"
echo "  lake -f lakefile_consumers.toml build AbcConjecture.NumberFields.LiouvilleRule.Model AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists AbcConjecture.NumberFields.LiouvilleRule.ConsumerAudit"
echo "  lake -f lakefile_consumers.toml env lean AbcConjecture/NumberFields/LiouvilleRule/ConsumerAudit.lean"
echo "  lake -f lakefile_consumers.toml env leanchecker -v AbcConjecture.NumberFields.LiouvilleRule.Model"
echo "  lake -f lakefile_consumers.toml env leanchecker -v AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists"
