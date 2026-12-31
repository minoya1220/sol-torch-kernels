#!/usr/bin/env python3
"""newk.py K: write sol/Sol/TcK<K>/, the files that prove the GEMM's four results at one K.

K is a multiple of 64, 192 <= K <= 512 (at 64 and 128 the loop's last fragment prefetch reads a stage that no
copy wrote, and the proof's ldmatrix table needs a copy for every row it reads). The proofs are shared
(`Sol/Tc/Gemm*G`, `Gemm*E`); a K only has its recorded traces, the kernel checks on them and the final theorems.
Then build the files one at a time: a trace stretch can take 13 GB. A file that exists is left alone unless
FORCE=1. Two were changed by hand: `TcK512/GemmTr27` checks the last stretch in two halves, because it does not
fit in 15 GB at once, and `TcK256/GemmMain` keeps the names these theorems had first (`Sol.Tc.GemmOutG.gemm_correct`).
"""
import os, re, sys

K = int(sys.argv[1]); n = K // 64
assert K % 64 == 0 and 3 <= n <= 8
S = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../sol/Sol/')
D = f'{S}TcK{K}/'; ns = f'Sol.TcK{K}'
G, E = 578 * n + 964, 578 * n + 887  # steps of the full-tile trace and of the edge tiles' shared one
H = 16 if n <= 4 else 32             # a bound on the height of an output's add tree, of 4 n products

def write(name, text):
    p = f'{D}{name}.lean'
    if os.path.exists(p) and not os.environ.get('FORCE'):
        if open(p).read() != text: print('differs, kept:', os.path.normpath(p))
        return
    open(p, 'w').write(text)

def lit(doc, imp, opens, first, steps, inst):
    return (f'{imp}\n\n/-! # {doc} -/\n\n{opens}\n\nnamespace {ns}\n\nset_option maxHeartbeats 0\n'
            f'set_option maxRecDepth 100000\n\n{first}\n{steps}\n{inst}\n\nend {ns}\n')

def chain(v, cls, stages):
    """stages: [(literal, type, recorder, field)] each; stage i + 1 is stage i with the literals of its rows."""
    s = ''
    for i, r in enumerate(stages):
        loc = '' if cls == 'GKE' and i == 0 else f'letI := {v}{i}; '
        s += ''.join(f'#lit {ns}.{a} : {t} := {loc}{f}\n' for a, t, f, _ in r)
        if i + 1 < len(stages):
            s += f'def {v}{i+1} : {cls} := {{ {v}{i} with {", ".join(f"{x} := {a}" for a, _, _, x in r)} }}\n'
    return s

L = lambda t: f'List ({t})' if ' ' in t else f'List {t}'
full = [[('tablesL', 'TablesL', 'recTables', 'recLG')], [('cksL', L('CSt'), 'recCks', 'cksG')],
  [('cEndL', 'CSt', 'recCEnd', 'cEndLG'), ('tabsL', L(L('InfoL')), 'recTabs', 'tabsG')],
  [('ldmL', L('Nat'), 'recPos .ldm', 'ldmPosL'), ('mmaL', L('Nat'), 'recPos .mma', 'mmaPosL')],
  [('ldTabL', L(L('Nat')), 'recLdTab', 'ldTab'), ('wrTL', L('Nat'), 'recWrT', 'wrT'),
   ('cpaKeysL', L('Nat × Nat'), 'recCpaKeys', 'cpaKeyL'), ('ldKeysL', L('Nat × Nat'), 'recLdKeys', 'ldKeyL')],
  [('srcL', L(L('Bool × Nat')), 'recSrc', 'srcLT')],
  [('rowL', L(L('Nat × Nat × Nat')), 'recRowT', ''), ('wrT2L', L(L('Nat')), 'recWrT2', ''),
   ('wrL', L('SymTerm × SymTerm'), 'recWrLit', '')]]
edge = [[('tablesE', 'TablesE', 'recTables', 'recLE')], [('cksE', L('CSt'), 'recCks', 'cksE')],
  [('cEndE', 'CSt', 'recCEnd', 'cEndLE'), ('tabsE', L(L('InfoL')), 'recTabs', 'tabsE')],
  [('gsE', L('SymTerm'), 'recGs', 'gsE')], [('lensE', L('Nat'), 'recLens', 'lensV')],
  [('cEndsE', L('CSt'), 'recCEnds', ''), ('tabsVE', L(L('InfoL')), 'recTabsV', '')]]

os.makedirs(D, exist_ok=True)
SYM = 'open PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.PureCert Sol.Tc.SymTc Sol.Tc.GemmRun'
write('GemmLit', lit(f'The recorded trace of the full-tile GEMM at K = {K}, as literals (`GemmRecG`)',
  'import Sol.Tc.GemmRecG', SYM + 'G', f'def g0 : GK := rec0 {n} {K} {H}', chain('g', 'GK', full),
  f'''/-- The data of K = {K}. -/
instance gk : GK where
  nT := {n}; KK := {K}; nH := {H}
  recLG := tablesL; cksG := cksL; cEndLG := cEndL; tabsG := tabsL; ldmPosL := ldmL; mmaPosL := mmaL
  ldTab := ldTabL; wrT := wrTL; cpaKeyL := cpaKeysL; ldKeyL := ldKeysL; srcLT := srcL; rowTG := rowL
  wrT2G := wrT2L; wrLitG := wrL'''))
write('GemmLitE', lit(f'The recorded trace of the edge-tile GEMM at K = {K}, as literals (`GemmRecE`)',
  f'import Sol.Tc.GemmRecE\nimport {ns}.GemmLit', SYM + 'E\nopen Sol.Tc.GemmRunG (InfoL)', 'def e0 : GKE := rec0',
  chain('e', 'GKE', edge), f'''/-- The edge-tile data of K = {K}. -/
instance gkE : GKE where
  recLE := tablesE; cksE := cksE; cEndLE := cEndE; tabsE := tabsE
  gsE := gsE; lensV := lensE; cEndsV := cEndsE; tabsV := tabsVE'''))

def stretches(e, steps, what):
    N, r = divmod(steps, 200); g = e or 'G'
    for j in range(N + 1):
        m, b = (200, f'(ck {j+1})') if j < N else (r, f'cEndL{g}')
        write(f'GemmTr{e}{j:02d}', f'''import {ns}.GemmLit{e}
open Sol.Tc Sol.Tc.SymTc Sol.Tc.GemmRun{g}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Steps {200*j} to {min(200*j+200, steps)} of the {what}. -/
theorem {ns}.stretch{e}_{j:02d} : stretchTabOK Gemm.body iex decAll{g} ginfo {m} (ck {j}) {b} (tab {j}) = true := by
  decide +kernel
''')
    imp = '\n'.join(f'import {ns}.GemmTr{e}{j:02d}' for j in range(N + 1))
    names = ', '.join(f'stretch{e}_{j:02d}' for j in range(N))
    write(f'GemmChk{e}', f'''import Sol.Tc.GemmKernel{g}
{imp}

/-! # The kernel checks{' for the edge tiles' if e else ''} at K = {K} -/

open Sol.Tc

namespace {ns}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
instance : Checks{e} := gemm_checks{e} (by kcases; exacts [{names}]) stretch{e}_{N:02d}

end {ns}
''')

stretches('', G, 'trace'); stretches('E', E, "edge tiles' shared trace")

# the final theorems, in the words of K = 192
t = open(f'{S}TcK192/GemmMain.lean').read().replace('TcK192', f'TcK{K}')
for a in (192, 24576, 384): t = re.sub(rf'\b{a}\b', str(a // 192 * K), t)
write('GemmMain', t)
