"""Generate Sol/T16SEval.lean: match each term of the strided three-input 16-bit kernel (Sol/T16SNodes.lean)
against a term of the strided one-input kernel (Sol/UsBNodes.lean) with the parameters renamed for one of
the three inputs, and emit the `rfl` lemma for each match and the value lemma it inherits from
Sol/UsBEval.lean. Usage: gen_t16seval.py (from anywhere). Nothing here is trusted: Lean checks every
lemma."""
import re,sys,json
from pathlib import Path
SOL=str(Path(__file__).resolve().parent.parent / 'Sol')+'/'
def load(path):
    d={}
    for line in open(path):
        mo=re.match(r'def n(\d+) : SymTerm := (.*)$',line.strip())
        if mo: d[int(mo.group(1))]=mo.group(2).replace('PtxSem.Semantics.','').replace('PtxSem.Symbolic.','')
    return d
norm=lambda s: re.sub(r'\((Width\.\w+)\)',r'\1',s)
def expand(d,sub=None):
    memo={}
    def ex(i):
        if i in memo: return memo[i]
        s=norm(d[i])
        if sub: s=re.sub(r'Var\.param (\d+) ',lambda m:f"Var.param {sub[int(m.group(1))]} ",s)
        s=re.sub(r'\bn(\d+)\b',lambda m:'['+ex(int(m.group(1)))+']',s)
        memo[i]=s; return s
    return {i:ex(i) for i in d}
usb=load(SOL+'UsBNodes.lean'); t16=load(SOL+'T16SNodes.lean')
base={8:24,16:32,20:36,24:40,36:60,28:44}
roles={'t':{**base,0:0,32:48,40:64},'u':{**base,0:8,32:52,40:68},'v':{**base,0:16,32:56,40:72}}
T=expand(t16)
rmap={}
for r,sub in roles.items():
    E=expand(usb,sub); inv={}
    for j,v in E.items(): inv.setdefault(v,j)
    rmap[r]=inv
mp={}; miss=[]
for k,v in T.items():
    for r in 'tuv':
        if v in rmap[r]: mp[k]=(r,rmap[r][v]); break
    else: miss.append(k)
print('mapped',len(mp),'miss',miss,file=sys.stderr)
# UsB e lemmas
src=open(SOL+'UsBEval.lean').read()
src=re.sub(r'\n\s+',' ',src)
lem={}
for mo in re.finditer(r'theorem e(\d+) \{s : Sh\} (\(h : (PreT|PreW) s\) )?(\(a sa ss : ℤ\)|\{a sa ss : ℤ\} \(hs : PreS s a sa ss\)) : N\.n(\d+)\.eval \(envIS s a sa ss\) = some (.*?) :=',src):
    j=int(mo.group(1)); lem[j]=dict(h=mo.group(3),kind='A' if mo.group(4).startswith('(') else 'B',val=mo.group(6))
print('usb lemmas',len(lem),file=sys.stderr)
A="a sa ssa b sb ssb e se sse"
args={'t':'a sa ssa','u':'b sb ssb','v':'e se sse'}
hsr={'t':'hs.1','u':'hs.2.1','v':'hs.2.2'}
out=["""import Sol.T16SNodes
import Sol.UsBEval

/-! # Address facts for the 16-bit three-input kernel with all inputs strided

As `UsBBEval.lean` with a third input: each term is a term of the strided 16-bit one-input kernel
(`UsBEval.lean`) with the parameters at other offsets, so the output addresses, guards and first input's
reads evaluate like that kernel's under `(a, sa, ssa)` (`t`, `rfl`), the second input's reads under
`(b, sb, ssb)` (`u`, `rfl`) and the third input's under `(e, se, sse)` (`v`, `rfl`). Element `k` of the
thread's row is read at `a + 2 q sa + 2 (k ssa)`, `b + 2 q sb + 2 (k ssb)` and `e + 2 q se + 2 (k sse)`.
Generated from the node files. -/

open PtxSem.Semantics PtxSem.Symbolic

namespace Sol.T16S
open Sol.AddSym (Sh Sh.t Sh.q Sh.r Sh.P PreT PreW qW rFacts)
open Sol.UsB (envIS PreS Sh.AS)

/-- The kernel's integer valuation: the three inputs' pointers, row strides and element steps from the
arguments, the output and launch values from the shape. -/
def envI3 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : Var → Option ℤ
  | .tid => some s.tid
  | .sreg .ctaidX => some s.cx
  | .param 0 .w64 => some a
  | .param 8 .w64 => some b
  | .param 16 .w64 => some e
  | .param 24 .w64 => some s.o
  | .param 32 .w32 => some s.n
  | .param 36 .w32 => some s.W
  | .param 40 .w32 => some s.T
  | .param 48 .w32 => some sa
  | .param 52 .w32 => some sb
  | .param 56 .w32 => some se
  | .param 60 .w32 => some s.so
  | .param 64 .w32 => some ssa
  | .param 68 .w32 => some ssb
  | .param 72 .w32 => some sse
  | _ => none

/-- All three inputs meet the strided one-input kernel's input conditions. -/
def PreS3 (s : Sh) (a sa ssa b sb ssb e se sse : ℤ) : Prop :=
  PreS s a sa ssa ∧ PreS s b sb ssb ∧ PreS s e se sse
"""]
for k in sorted(mp):
    r,j=mp[k]
    out.append(f"theorem {r}{k} (s : Sh) ({A} : ℤ) : N.n{k}.eval (envI3 s {A}) = UsB.N.n{j}.eval (envIS s {args[r]}) := rfl")
out.append("")
cnt=0
for k in sorted(mp):
    r,j=mp[k]
    if j not in lem: continue
    L=lem[j]; cnt+=1
    if L['kind']=='A':
        assert r=='t' or not re.search(r'\b(a|sa|ss)\b',L['val'])
        out.append(f"theorem e{k} {{s : Sh}} (h : {L['h']} s) ({A} : ℤ) : N.n{k}.eval (envI3 s {A}) = some {L['val']} :=\n  ({r}{k} s {A}).trans (UsB.e{j} h {args[r]})")
    else:
        pa,ps_,pss=args[r].split()
        val=re.sub(r'\bss\b',pss,re.sub(r'\bsa\b',ps_,re.sub(r'\ba\b',pa,L['val'])))
        hh=f"(h : {L['h']} s) " if L['h'] else ""
        harg="h " if L['h'] else ""
        out.append(f"theorem e{k} {{s : Sh}} {hh}{{{A} : ℤ}} (hs : PreS3 s {A}) :\n    N.n{k}.eval (envI3 s {A}) = some {val} :=\n  ({r}{k} s {A}).trans (UsB.e{j} {harg}{hsr[r]})")
out.append("\nend Sol.T16S")
open(SOL+'T16SEval.lean','w').write("\n".join(out)+"\n")
print('elemmas',cnt,file=sys.stderr)
