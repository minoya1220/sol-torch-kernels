"""Shared pieces of the generator for fp32 three-input kernels with some inputs contiguous along the row
(`c`) and the others strided (`s`): reading the executor's emit, and the per-mix layout."""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent
SOL = ROOT / "Sol"
NAMES = ["a", "b", "e"]          # pointers of the three inputs
def clean(s): return s.replace('PtxSem.Semantics.', '').replace('PtxSem.Symbolic.', '')

def read_emit(path):
    defs, order, recs, guards = {}, [], {}, {}
    for line in open(path):
        line = line.rstrip('\n')
        mo = re.match(r'def n(\d+) : SymTerm := (.*)$', line)
        if mo:
            i = int(mo.group(1)); defs[i] = clean(mo.group(2)); order.append(i); continue
        mo = re.match(r'def (vec|tail\d+|exit)(W|R|B|G) : .* := (.*)$', line)
        if mo: recs[mo.group(1) + mo.group(2)] = clean(mo.group(3)); continue
        mo = re.match(r'-- (vec|tail\d+) guards \[(.*)\]$', line)
        if mo: guards[mo.group(1)] = [int(x) for x in re.findall(r'n(\d+)', mo.group(2))]
    return defs, order, recs, guards

class Mix:
    """`m` is a string over {c, s}, one letter per input."""
    def __init__(self, m):
        assert len(m) == 3 and set(m) <= {"c", "s"} and "c" in m and "s" in m
        self.m = m
        self.M = m.upper()
        self.ns = f"Sol.F32X{self.M}"
        self.cont = [i for i in range(3) if m[i] == "c"]      # contiguous inputs, in order
        self.strd = [i for i in range(3) if m[i] == "s"]      # strided inputs, in order
    def ptr(self, i): return 8 * i
    def rs(self, i): return 48 + 4 * i
    def step(self, i): return 64 + 4 * self.strd.index(i)
    # names
    def p(self, i): return NAMES[i]
    def r(self, i): return "s" + NAMES[i]
    def q(self, i): return "ss" + NAMES[i]
    def slot(self, i):   # Sh slot of a contiguous input
        return "a" if self.cont.index(i) == 0 else "b"
    def sargs(self):     # the strided inputs' launch constants, in order
        return " ".join(f"{self.p(i)} {self.r(i)} {self.q(i)}" for i in self.strd)
    def params(self):
        ps = [(0, "w64"), (8, "w64"), (16, "w64"), (24, "w64"), (32, "w32"), (36, "w32"), (40, "w32"),
              (44, "w32"), (48, "w32"), (52, "w32"), (56, "w32"), (60, "w32")]
        ps += [(64 + 4 * k, "w32") for k in range(len(self.strd))]
        return ps
