#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
math_dir="${1:-openai-math}/lean"
libs=$(cd "$math_dir" && lake env printenv LEAN_PATH)
export LEAN_PATH="$root/build:$libs"
mkdir -p build/InnerProduct
for module in \
  Defs TightNumeric TightLarge TightSmallAux TightSmall \
  GeoWalsh Tight Communication MainConditional UpperRank \
  UpperDiff UpperWeights UpperCounts UpperRec UpperBlocks \
  UpperRandom Boost Gate DepthBudget FormulaRank \
  Agreement SizeDepth ArthurMerlin Quantitative Main \
  UpperSize Upper
do
  echo "Checking InnerProduct.$module"
  lean -o "build/InnerProduct/$module.olean" "InnerProduct/$module.lean"
done
lean InnerProduct.lean
