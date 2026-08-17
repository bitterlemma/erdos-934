#!/bin/bash
# Erdős problem #934 — LRAT regeneration against the Lean-emitted DIMACS.
#
# The CNFs must come from `emit.lean all`, and
# `emit.lean checkall` must have confirmed they equal `encode p` — a certificate
# refutes one specific clause list, so a certificate against an unaudited file
# certifies nothing about `encode`.
#
# cadical flags are `cube_and_conquer_lrat.py`'s and are not free choices:
#   --lrat        native LRAT, so drat-trim leaves the trusted path entirely
#   --no-binary   lrat-catcher parses LRAT as text; binary LRAT is not accepted
#   --no-factor   bounded variable addition introduces extension variables that
#                 Lean's core LRAT checker soundly rejects (default false in
#                 cadical 3.0.1 already; belt and braces)
#
# Concurrency is capped and the wait loop checks LOAD, not swap-used — macOS
# never releases `vm.swapusage`'s used figure, so it is a high-water mark and
# reading it as memory pressure is a mistake.
#
# Usage: regen.sh <cnf-dir> <out-dir> [jobs] [max-load]

set -u
CNFDIR="${1:?usage: regen.sh <cnf-dir> <out-dir> [jobs] [max-load]}"
OUTDIR="${2:?usage: regen.sh <cnf-dir> <out-dir> [jobs] [max-load]}"
JOBS="${3:-4}"
MAXLOAD="${4:-10}"
CADICAL="${CADICAL:-cadical}"

mkdir -p "$OUTDIR/proofs" "$OUTDIR/logs"
SUMMARY="$OUTDIR/summary.tsv"
printf 'cube\trc\tsecs\tproof_bytes\n' > "$SUMMARY"

# One cube, as its own script: an exported bash function under `xargs` loses the
# variables it closes over unless every one is exported, and gets it silently
# wrong rather than loudly (the first version of this script appended LRAT lines
# to the summary because $SUMMARY was empty inside the child).
WORKER="$OUTDIR/.worker.sh"
cat > "$WORKER" <<EOF
#!/bin/bash
set -u
OUTDIR="$OUTDIR"
CADICAL="$CADICAL"
MAXLOAD="$MAXLOAD"
SUMMARY="$SUMMARY"
EOF
cat >> "$WORKER" <<'EOF'
f="$1"
base="$(basename "$f" .cnf)"
proof="$OUTDIR/proofs/$base.lrat"
while :; do
  load=$(uptime | sed 's/.*load averages*: *//' | awk '{print int($1)}')
  [ "$load" -lt "$MAXLOAD" ] && break
  sleep 20
done
s=$(date +%s)
nice -n 10 "$CADICAL" -q --lrat --no-binary --no-factor "$f" "$proof" \
  > "$OUTDIR/logs/$base.out" 2> "$OUTDIR/logs/$base.err"
rc=$?
e=$(date +%s)
sz=$(stat -f %z "$proof" 2>/dev/null || echo 0)
printf '%s\t%s\t%s\t%s\n' "$base" "$rc" "$((e - s))" "$sz" >> "$SUMMARY"
EOF
chmod +x "$WORKER"

find "$CNFDIR" -name '*.cnf' | sort | xargs -P "$JOBS" -n 1 "$WORKER"

echo "--- regeneration complete ---"
n=$(( $(wc -l < "$SUMMARY") - 1 ))
unsat=$(awk -F'\t' 'NR > 1 && $2 == 20' "$SUMMARY" | wc -l | tr -d ' ')
bytes=$(awk -F'\t' 'NR > 1 {s += $4} END {printf "%.2f", (s + 0) / 1073741824}' "$SUMMARY")
slow=$(awk -F'\t' 'NR > 1 {print $3}' "$SUMMARY" | sort -rn | head -1)
echo "cubes: $n   rc=20 (UNSAT): $unsat   certificates: $bytes GiB   slowest: ${slow}s"
if [ "$unsat" -ne "$n" ]; then
  echo "WARNING: not every cube returned UNSAT — inspect $SUMMARY before believing anything"
  exit 1
fi
