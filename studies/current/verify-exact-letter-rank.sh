#!/bin/sh
set -eu
cd "$(dirname "$0")"
modules="RankTradeoff RankMiddleWitness SpectrumAlphabetPruning ExactLetterRank SaturatedAlphabetTradeoff MaxCompressionAlphabet"
for module in $modules; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide|axiom)([^[:alnum:]_]|$)' "ReversalFormal/$module.lean"; then
    echo "Disallowed proof placeholder or axiom in $module" >&2
    exit 1
  fi
done
lake build
lake env lean Audit.lean
for module in $modules; do
  echo "Replaying ReversalFormal.$module"
  lake env leanchecker "ReversalFormal.$module"
done
