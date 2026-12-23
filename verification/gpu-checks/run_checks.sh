#!/bin/sh
# usage: sh verify/run_checks.sh   correctness, then compute-sanitizer on a small subset, then edge tests
set -u
mkdir -p outputs
nvidia-smi > outputs/nvidia-smi.txt 2>&1
uv sync --frozen > outputs/uv-sync.log 2>&1 || uv sync > outputs/uv-sync.log 2>&1
PY=.venv/bin/python
$PY -c "import torch; print(torch.__version__, torch.cuda.get_device_name())" > outputs/env.txt 2>&1; cat outputs/env.txt
STAGES=${STAGES:-"correct bias san edge"}
has() { case " $STAGES " in *" $1 "*) return 0;; esac; return 1; }
if has correct; then
timeout ${CORRECT_MIN:-40}m $PY verify/gpu_checks.py correct outputs > outputs/correct.log 2>&1; echo "correct exit=$?"
grep -c . outputs/correct.log; grep -v "'pass': [0-9]*}" outputs/correct.log | tail -40
fi
if has bias; then
timeout ${BIAS_MIN:-10}m $PY verify/gpu_checks.py bias outputs > outputs/bias.log 2>&1; echo "bias exit=$?"; tail -60 outputs/bias.log
fi
if has san; then
# the binary needs its injection libraries and TreeLauncher helpers beside it: only the 13.4+ wheels ship
# that compute-sanitizer/ folder (the cu12 and 13.2/13.3 wheels' bin/ copy cannot start the target)
uv pip install --python $PY -q "nvidia-cuda-sanitizer-api==${SAN_VER:-13.4.92}" > outputs/san-install.log 2>&1
SAN=$(find .venv -type f -name compute-sanitizer -path '*cu13/compute-sanitizer/compute-sanitizer' | head -1)
chmod +x "$SAN" "$(dirname "$SAN")"/TreeLauncher* "$(dirname "$SAN")"/x86/TreeLauncher* 2>/dev/null; echo "sanitizer: $SAN" >> outputs/san-install.log; "$SAN" --version > outputs/san-version.txt 2>&1; tail -2 outputs/san-version.txt
timeout 3m "$SAN" --tool memcheck $PY -c "import torch; print('probe', torch.ones(4, device='cuda').sum().item())" > outputs/san-probe.txt 2>&1; echo "probe exit=$?"; tail -4 outputs/san-probe.txt
timeout 6m $PY verify/gpu_checks.py select outputs > outputs/select.log 2>&1; echo "select exit=$?"; tail -3 outputs/select.log
for spec in memcheck:4:8 synccheck:3:5 racecheck:2:8; do
  tool=${spec%%:*}; rest=${spec#*:}; per=${rest%%:*}; mins=${rest#*:}; extra="--report-api-errors no"
  [ $tool = memcheck ] && extra="$extra --leak-check no"
  PYTORCH_NO_CUDA_MEMORY_CACHING=1 timeout ${mins}m "$SAN" --tool $tool $extra --kernel-name kns=cutlass \
    --print-limit 40 --log-file outputs/san-$tool.txt $PY verify/gpu_checks.py sanitize outputs $tool $per \
    > outputs/san-$tool.out 2>&1
  echo "$tool exit=$?"; tail -4 outputs/san-$tool.txt; wc -l < outputs/sanitize-$tool.jsonl
done
fi
has edge || exit 0
if [ -f src/sol_kernels/attention_fwd.py ]; then
  PYTHONPATH=src timeout 8m $PY verify/edge_attention.py outputs > outputs/edge_attention.log 2>&1; echo "edge_attention exit=$?"; tail -30 outputs/edge_attention.log
fi
if [ -f src/sol_kernels/gemm.py ]; then
  PYTHONPATH=src timeout 6m $PY verify/edge_gemm.py outputs > outputs/edge_gemm.log 2>&1; echo "edge_gemm exit=$?"; tail -20 outputs/edge_gemm.log
fi
exit 0
