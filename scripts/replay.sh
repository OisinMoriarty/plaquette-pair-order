#!/bin/sh
# Send every constant of every project module through Lean's kernel again (same method as lean4checker), after `lake build`.
# usage: scripts/replay.sh [parallel jobs, default 4]
cd "$(dirname "$0")/.." || exit 1
n=$(python3 scripts/order.py | cut -d' ' -f1); rm -rf replay; mkdir -p replay; export n
seq 0 30 $((n-1)) | xargs -P "${1:-4}" -I{} sh -c 'e=$(( {} + 30 )); [ $e -gt $n ] && e=$n; lake env lean --run scripts/Replay.lean {} $e > replay/{}.txt 2>&1 || echo "FAILED slice {}"'
cat replay/*.txt | awk '/^ok/{s++; m+=$3-$2; c+=$5; k+=$7; i+=$9; r+=$11; u+=$13; x+=$15} END{print s" slices, "m" modules, "c" constants, "k" accepted by the kernel, "i" identical copies, "r" copies rechecked, "u" compiler helpers skipped, "x" missing"; exit x!=0}'
[ "$(grep -l '^ok' replay/*.txt | wc -l)" -eq "$(ls replay/*.txt | wc -l)" ] && echo "ALL SLICES OK" || { echo "NOT ALL SLICES OK"; exit 1; }
