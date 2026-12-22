#!/usr/bin/env bash
set -euo pipefail
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
cd "${AFTS_HOME:-$HOME/afts-4.36}"
if ! printf 'import AFTS\n#check TimeScale.σ\n' | lake env lean --stdin; then
  lake exe cache get
  LEAN_NUM_THREADS=3 lake build AFTS
  printf 'import AFTS\n#check TimeScale.σ\n' | lake env lean --stdin
fi
