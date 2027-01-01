"""Add one more elementwise kernel to its template's table, next to a kernel of the same template.

Usage: gen_instance.py LIKE NAME PTX_FILE     for example  gen_instance.py EwAddF32 EwMaximumF32 maximum_f32.ptx

LIKE is a kernel in a table (`Sol/*Kernels*.lean`) that has the same data type, vector width and strides. The script
copies the PTX to `Sol/`, runs TensorLean's executor on it (`Sol/StoredValues.lean`) to read off what the kernel stores
as functions of its input elements, and adds `namespace Sol.NAME` after LIKE's: the body, those functions, and one line
that proves the template's theorem for them (`Sol/Instance.lean`). `dump_ptx.py` writes the PTX.

Nothing here is trusted: a kernel that doesn't fit the template, or a wrong function, fails the build."""
import re, shutil, subprocess, sys
from pathlib import Path

like, name, ptx = *sys.argv[1:3], Path(sys.argv[3])
root = Path(__file__).resolve().parent.parent
sol = root / "Sol"
table = next(f for f in sol.glob("*Kernels*.lean") if f"namespace Sol.{like}\n" in f.read_text())
text = table.read_text()
src = re.search(rf"^namespace Sol\.{like}\n.*?^end Sol\.{like}\n", text, re.M | re.S)[0]
if ptx.resolve() != (sol / ptx.name).resolve():
    shutil.copy(ptx, sol / ptx.name)
template = re.search(r"template's theorem\s+`(Sol\.\w+)\.\w+`", text)[1]
paths = re.search(r"^import (Sol\.\w+)Theorem(\w*)$", text, re.M)
body = f'stmt% (include_str "{ptx.name}")'

probe = sol / f"Probe_{name}.lean"
probe.write_text(f"""import {paths[1]}Paths{paths[2]}
import Sol.StoredValues
open PtxSem.Semantics PtxSem.Symbolic Frontend
def Sol.probeBody : Stmt := {body}
set_option pp.fieldNotation false
set_option format.width 100000
#stored_values {template}.kernel {template}.sample Sol.probeBody
""")
run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=root, capture_output=True, text=True)
probe.unlink()
values = re.findall(r"^(?:.*info: )?(\w+)(?: \(lane (\d+)\))? \(([\w ]+)\) := (.*)$", run.stdout, re.M)
if run.returncode or not values:
    sys.exit(f"{name}: the executor did not run the template's paths:\n{run.stdout[-2000:]}{run.stderr[-2000:]}")


def short(term):
    """`SymTerm.app2 (Fn2.fbin FBin.add { } FTy.f32) x y` as `.app2 (.fbin .add {} .f32) x y`"""
    return re.sub(r"\b(?:SymTerm|Fn[123]|FBin|FTy|Cmp|Width|PackTy|FUn|CTy|FRnd|IRnd|Rnd|IBin|PBin)\.(?=\w)", ".", " ".join(term.split())).replace("{ }", "{}")


out = re.sub(r"^def body : Stmt := .*$", lambda _: f"def body : Stmt := {body}", src, flags=re.M)
for f in dict.fromkeys(v[0] for v in values):
    found = [(lane, args, short(term)) for g, lane, args, term in values if g == f]
    if len({lane for lane, _, _ in found}) < len(found):
        sys.exit(f"{name}: two windows store different functions where the template has one, `{f}`")
    if found[0][0] == "":  # one function; the instance keeps its names for the operands
        old = re.search(rf"^def {f} \(([\w ]+) : SymTerm\) : SymTerm :=.*?(?=\n(?:def|instance_of) )", out, re.M | re.S)
        names = dict(zip(found[0][1].split(), old[1].split()))
        term = re.sub(r"(?<![.\w])[xyz]\d*\b", lambda v: names[v[0]], found[0][2])
        new = f"def {f} ({old[1]} : SymTerm) : SymTerm := {term}"
    else:  # one function for each vector lane
        old = re.search(rf"^def {f} : .*?(?=\n(?:def|instance_of) )", out, re.M | re.S)
        new = old[0].split("\n")[0] + "".join(
            f"\n  | {'_' if k + 1 == len(found) else k} => fun {args} => {term}" for k, (_, args, term) in enumerate(found))
    out = out[:old.start()] + new + out[old.end():]
out = out.replace(f"Sol.{like}\n", f"Sol.{name}\n")
table.write_text(text.replace(src, src + "\n" + out))
print(f"{table}: added Sol.{name}")
