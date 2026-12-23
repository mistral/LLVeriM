#!/bin/sh
# The differential test's corpus, stages S0-S2, one path per line from the package root:
# every `.ll` under corpus/stage0 (the provenance suite included), then corpus/stage1/expanded/*.ll
# and corpus/stage2/ll/*.ll. The gate (scripts/check.sh) and the experiment that records llubi's
# results on them (scripts/llvm/llubi-records.sh) both list them here.
set -eu
cd "$(dirname "$0")/../.."
find corpus/stage0 -name '*.ll' | sort
ls corpus/stage1/expanded/*.ll corpus/stage2/ll/*.ll
