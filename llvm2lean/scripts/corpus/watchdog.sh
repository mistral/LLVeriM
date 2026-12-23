#!/bin/sh
# Process-memory watchdog for corpus runs: every second, SIGKILL any llubi, llvm2lean-run or clang
# process whose RSS exceeds LIMIT_KB (default 2 GiB), and log it to LOG (default stderr). llubi's
# --max-mem bounds its modelled memory, not its process. EXTRA_RE (awk regex over the command
# name) adds processes to watch, e.g. '\\.(out|exe)$' for the native programs UBGen compiles and
# runs: macOS does not enforce RLIMIT_AS/RLIMIT_RSS, so this is the memory cap. Runs until
# killed; scripts/corpus/run.sh starts and stops it.
#   sh scripts/corpus/watchdog.sh [LIMIT_KB] [LOG] [EXTRA_RE]
limit=${1:-2097152}
log=${2:-/dev/stderr}
extra=${3:-^$}
while :; do
  ps -axo pid=,rss=,comm= | awk -v lim="$limit" -v extra="$extra" \
    '$2 > lim && ($3 ~ /(^|\/)(llubi|llvm2lean-run|clang|clang-[0-9]+)$/ || $3 ~ extra) { print $1, $2, $3 }' |
  while read -r pid rss comm; do
    if kill -9 "$pid" 2>/dev/null; then
      echo "watchdog: $(date '+%F %T') killed $comm pid $pid rss ${rss} KB" >> "$log"
    fi
  done
  sleep 1
done
