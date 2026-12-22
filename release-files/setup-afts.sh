#!/usr/bin/env bash
# Codex Cloud setup. The project is independent of the task checkout.
set -euo pipefail
asset=afts-4.36-linux-x86_64.tar.zst
release=https://github.com/timescales-lean/TimeScales/releases/download/afts-v0.5.0-lean4.36.0-r1
digest=155378dd59d8a1ae5046d19d480e4796e08bc1ceab5b01106da388e4bf006666
archive="${AFTS_ARCHIVE:-$PWD/$asset}"
[[ "$archive" = /* ]] || archive="$PWD/$archive"
export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export PATH="$ELAN_HOME/bin:$PATH"
if [[ ! -x "$ELAN_HOME/bin/elan" ]]; then
  curl -fsSL --retry 3 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
    sh -s -- -y --default-toolchain none
fi
line='export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"'
grep -Fqx "$line" "$HOME/.bashrc" 2>/dev/null || echo "$line" >> "$HOME/.bashrc"
mkdir -p "${AFTS_HOME:-$HOME/afts-4.36}/src"
cd "${AFTS_HOME:-$HOME/afts-4.36}"
while read -r repo rev; do
  dir=src/${repo##*/}
  if [[ ! -d "$dir/.git" ]]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "https://github.com/$repo.git"
  fi
  if ! git -C "$dir" rev-parse --verify HEAD >/dev/null 2>&1; then
    git -C "$dir" fetch --depth 1 origin "$rev"
    git -C "$dir" checkout -q --detach "$rev"
  fi
  [[ $(git -C "$dir" rev-parse HEAD) == "$rev" ]] || { echo "Unexpected revision in $dir"; exit 1; }
done <<'REPOS'
timescales-lean/TimeScales 2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2
John-M-Davis-Baylor/backward-jumps-822 87b57b978c8906ef7559830f5b1bb355f900606e
John-M-Davis-Baylor/barrier-contact-659 542295a979fb930d331e8eec14e7de176cd5fd12
John-M-Davis-Baylor/endpoint-spectrum-4100 758dbb304de9abd4c1e84cf2daddda37459c0ed3
drspoulsen/ergodic-plane-lean 2fdcb266690a1ed45b3d084ed4ee8d7168af164b
John-M-Davis-Baylor/green-sign-480 180b0a08bc42e9c187b023bb7d49409ade1b030c
John-M-Davis-Baylor/jacobi-endpoint-557 266c866ef8319d92955006d58f20f54aa3d8c68a
John-M-Davis-Baylor/jump-multiplier-criterion 78f183c48c7998b65d6c9c5c36c51ae95e3ce53b
drspoulsen/kalman-timescales-lean 8409970f9ebc363b0a45dae73029db379ef65949
John-M-Davis-Baylor/lean-reid-roundabout 32550bb6b289af889c7844216e1d1e8b1744959d
John-M-Davis-Baylor/nondecreasing-dirichlet-657 f5865bd37d75b0d65c0d4d5308f4280a78ace584
John-M-Davis-Baylor/reciprocal-regularity-45 adc5e8c136481461c63355e758bae8ab4ba944f3
drspoulsen/stochastic-timescales-lean cc77c80c8c4f3a5f42289676d7285fd7ff1ffd42
John-M-Davis-Baylor/terminal-jump-34 a50c9948daeb7014594b91fef8e0b724325ef24d
drspoulsen/ues-geometry-lean 197e765ec4314aa639e1bbdda328cbd085fd5df2
John-M-Davis-Baylor/upper-lower-solutions-654 7bd138489dd90333b7bbd32f72a0a0209a8aef5b
REPOS
cp src/TimeScales/lean-toolchain .
cp src/TimeScales/lake-manifest.json .
cat > lakefile.toml <<'LAKE'
name = "TimeScales"
defaultTargets = ["AFTS"]
allowNonModules = true
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
[[lean_lib]]
name = "AFTS" 
[[lean_lib]]
name = "TimeScales"
srcDir = "src/TimeScales"
leanOptions = {relaxedAutoImplicit = false, maxSynthPendingDepth = 3}
[[lean_lib]]
name = "FixedPointTheorems"
srcDir = "src/backward-jumps-822"
[[lean_lib]]
name = "FiniteDimensionalContinuation"
srcDir = "src/backward-jumps-822"
[[lean_lib]]
name = "ScalarContinuation"
srcDir = "src/backward-jumps-822"
[[lean_lib]]
name = "InfiniteDimensionalCounterexample"
srcDir = "src/backward-jumps-822"
[[lean_lib]]
name = "GreenExistence650"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "GreenOperator650"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "CompactSchauder"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "ShiftedMaximum"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "TwoTimeGreen"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "UpperLower654"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "BarrierContact659"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "Mixed659"
srcDir = "src/barrier-contact-659"
[[lean_lib]]
name = "Characteristic4100"
srcDir = "src/endpoint-spectrum-4100"
[[lean_lib]]
name = "ErgodicPlane"
srcDir = "src/ergodic-plane-lean"
leanOptions = {relaxedAutoImplicit = false, maxSynthPendingDepth = 3}
[[lean_lib]]
name = "GreenSign480"
srcDir = "src/green-sign-480"
[[lean_lib]]
name = "Jacobi557"
srcDir = "src/jacobi-endpoint-557"
[[lean_lib]]
name = "IsolatedLevinson"
srcDir = "src/jump-multiplier-criterion"
[[lean_lib]]
name = "DyadicLevinson"
srcDir = "src/jump-multiplier-criterion"
[[lean_lib]]
name = "KalmanTimeScale"
srcDir = "src/kalman-timescales-lean"
[[lean_lib]]
name = "ReidRoundabout"
srcDir = "src/lean-reid-roundabout"
leanOptions = {relaxedAutoImplicit = false, maxSynthPendingDepth = 3}
[[lean_lib]]
name = "Monotone657"
srcDir = "src/nondecreasing-dirichlet-657"
[[lean_lib]]
name = "Monotone657Example"
srcDir = "src/nondecreasing-dirichlet-657"
[[lean_lib]]
name = "Reciprocal45"
srcDir = "src/reciprocal-regularity-45"
[[lean_lib]]
name = "StochTimeScale"
srcDir = "src/stochastic-timescales-lean"
[[lean_lib]]
name = "IteratedIVP"
srcDir = "src/terminal-jump-34/TimeScales/SecondOrder"
[[lean_lib]]
name = "Theorem34Endpoint"
srcDir = "src/terminal-jump-34"
[[lean_lib]]
name = "UESGeometry"
srcDir = "src/ues-geometry-lean"
leanOptions = {relaxedAutoImplicit = false, maxSynthPendingDepth = 3}
[[lean_lib]]
name = "PrintedForcing654"
srcDir = "src/upper-lower-solutions-654"
LAKE
cat > AFTS.lean <<'LEAN'
import Mathlib
import TimeScales
import FixedPointTheorems
import FiniteDimensionalContinuation
import ScalarContinuation
import InfiniteDimensionalCounterexample
import GreenExistence650
import GreenOperator650
import CompactSchauder
import ShiftedMaximum
import TwoTimeGreen
import UpperLower654
import BarrierContact659
import Mixed659
import Characteristic4100
import ErgodicPlane
import GreenSign480
import Jacobi557
import IsolatedLevinson
import DyadicLevinson
import KalmanTimeScale
import ReidRoundabout
import Monotone657
import Monotone657Example
import Reciprocal45
import StochTimeScale
import IteratedIVP
import Theorem34Endpoint
import UESGeometry
import PrintedForcing654
LEAN
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lean --version
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]] || ! printf 'import Mathlib\n' | lake env lean --stdin; then
  lake exe cache get
fi
verify_afts() {
  printf '%s  %s\n' "$digest" "$1" | sha256sum --check -
}
if [[ ! -s .lake/build/lib/lean/AFTS.olean && $(uname -sm) == "Linux x86_64" ]]; then
  if [[ ! -f "$archive" && -z "${AFTS_ARCHIVE:-}" ]]; then
    archive="$PWD/$asset"
    if [[ ! -f "$archive" ]]; then
      tmp=$(mktemp "$PWD/.afts-download.XXXXXXXX")
      trap 'rm -f -- "$tmp"' EXIT
      if curl -fLsS --retry 3 --connect-timeout 20 --max-time 300 --proto '=https' --proto-redir '=https' "$release/$asset" -o "$tmp"; then
        verify_afts "$tmp"
        mv -- "$tmp" "$archive"
        trap - EXIT
      else
        echo 'AFTS download unavailable. Building from pinned sources.' >&2
      fi
    fi
  fi
  if [[ -f "$archive" ]]; then
    verify_afts "$archive"
    tar --zstd -xf "$archive"
  elif [[ -n "${AFTS_ARCHIVE:-}" ]]; then
    echo "Missing AFTS_ARCHIVE file: $archive" >&2
    exit 1
  fi
fi
lake build AFTS
printf 'import AFTS\n' | lake env lean --stdin
echo "Lean workspace ready in $PWD"
