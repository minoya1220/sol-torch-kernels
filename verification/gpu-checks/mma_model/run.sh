#!/bin/sh
# usage: sh verification/gpu-checks/mma_model/run.sh   (from the repo root, on a GPU host)
set -u
H=verification/gpu-checks/mma_model
mkdir -p outputs
nvidia-smi > outputs/nvidia-smi.txt 2>&1; head -12 outputs/nvidia-smi.txt
PY=.venv/bin/python
[ -x $PY ] || { uv sync --frozen > outputs/uv-sync.log 2>&1 || uv sync > outputs/uv-sync.log 2>&1; }
$PY $H/gen.py outputs && $PY $H/gpu.py outputs 2>&1 | tee outputs/gpu.log
$PY $H/emul.py outputs > outputs/emul.json 2>&1; echo "emul exit=$?"; tail -40 outputs/emul.json
