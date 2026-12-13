#!/usr/bin/env bash
# The paired fast-exp test with the GPU's clocks locked, where the host allows it. Locks the
# SM clock to the card's default applications clock and the memory clock to its maximum,
# reports whether each lock took effect, runs the test, and resets the clocks.
# Run from the repo root: bash experiments/ce_fast_ab_locked.sh [rounds]
set -u
q() { nvidia-smi --query-gpu="$1" --format=csv,noheader,nounits | head -1 | tr -d ' '; }
echo "GPU: $(q name), driver $(q driver_version)"
echo "before: SM $(q clocks.sm) MHz, memory $(q clocks.mem) MHz; max SM $(q clocks.max.sm), max memory $(q clocks.max.mem), default applications SM $(q clocks.default_applications.graphics)"
sm=$(q clocks.default_applications.graphics); mem=$(q clocks.max.mem)
if nvidia-smi -lgc "$sm,$sm" >/tmp/lgc.log 2>&1; then echo "SM lock to $sm MHz: accepted"; else echo "SM lock refused: $(tail -1 /tmp/lgc.log)"; fi
if nvidia-smi -lmc "$mem,$mem" >/tmp/lmc.log 2>&1; then echo "memory lock to $mem MHz: accepted"; else echo "memory lock refused: $(tail -1 /tmp/lmc.log)"; fi
echo "after locking: SM $(q clocks.sm) MHz, memory $(q clocks.mem) MHz (idle readings; the test samples both under load)"
uv run python experiments/ce_fast_ab.py "${1:-40}"
status=$?
nvidia-smi -rgc >/dev/null 2>&1; nvidia-smi -rmc >/dev/null 2>&1
echo "clocks reset"
exit $status
