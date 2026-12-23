# Stub of run_ours.sh, axioms.sh, fvm-layers.sh and llvm/recheck-readings.sh for check.sh's fault cases (scripts/difftest/faults.sh):
# writes the -o file, if any, and a marker next to it, then passes.
while [ $# -gt 0 ]; do
  if [ "$1" = -o ]; then echo '{"stub": "ours"}' > "$2"; : > "$2.ran"; shift; fi
  shift
done
echo "stub $(basename "$0"): ok"
