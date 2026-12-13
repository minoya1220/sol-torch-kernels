"""Card experiment, not for merge: attention_fwd at head dim 128 with another tile.

    python experiments/attention_tiles.py M_BLOCK THREADS [sol_eval.run arguments]

runs sol_eval.run with every D = 128 kernel built at M_BLOCK query rows per CTA on THREADS
threads; D = 64 keeps its tile. 64 128 is the kernel as it ships.
"""
import sys

import sol_kernels.attention_fwd as fwd
from sol_eval import run

m_block, threads = int(sys.argv[1]), int(sys.argv[2])
shipped = fwd.compile_kernel
fwd.compile_kernel = lambda dtype, d, causal: shipped(dtype, d, causal, m_block, threads) if d == 128 \
    else shipped(dtype, d, causal)
sys.argv = [sys.argv[0], *sys.argv[3:]]
print(f"attention_fwd at D = 128: {m_block} query rows per CTA, {threads} threads")
sys.exit(run.main())
