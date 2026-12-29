# Split a `def NAME : Bool := (List.range N).all fun k => BODY` check into chunked kernel checks.
import re,sys
path,name,chunk=sys.argv[1],sys.argv[2],int(sys.argv[3]); NN=int(sys.argv[4]) if len(sys.argv)>4 else None
s=open(path).read()
m=re.search(rf'def {name} : Bool :=\s*\(List\.range (\w+)\)\.all fun k =>\s*(.*?)\n\n',s,re.S)
assert m, 'def not found'
sym=m.group(1); N=int(sym) if sym.isdigit() else NN; body=m.group(2); body=body if body[:1].isspace() else '    '+body
pf=re.search(rf'(set_option maxRecDepth \d+ in\n)?theorem {name}_ok : {name} = true := by decide \+kernel\n',s)
assert pf, 'proof not found'
parts=[]; a=0; i=0
while a<N:
    n=min(chunk,N-a)
    parts.append((i,a,n)); a+=n; i+=1
out=''
for i,a,n in parts:
    out+=f'set_option maxRecDepth 100000 in\ntheorem {name}_c{i} : (List.range\' {a} {n}).all (fun k =>\n{body}) = true := by decide +kernel\n\n'
cases=' '.join(f'· exact List.all_eq_true.mp {name}_c{i} k (List.mem_range\'_1.mpr ⟨by omega, by omega⟩)' for i,a,n in parts)
conds=' ∨ '.join(f'k < {a+n}' for i,a,n in parts)
out+=f'theorem {name}_ok : {name} = true := by\n  unfold {name}\n  refine List.all_eq_true.mpr fun k hk => ?_\n  have hk\' := List.mem_range.mp hk\n'+('' if sym.isdigit() else f'  have hN : {sym} = {N} := rfl\n')
# case split by ranges
first=True
for i,a,n in parts:
    hyp=f'k < {a+n}'
    if i<len(parts)-1:
        out+=f'  by_cases h{i} : {hyp}\n  · exact List.all_eq_true.mp {name}_c{i} k (List.mem_range\'_1.mpr ⟨by omega, by omega⟩)\n'
    else:
        out+=f'  exact List.all_eq_true.mp {name}_c{i} k (List.mem_range\'_1.mpr ⟨by omega, by omega⟩)\n'
s=s[:pf.start()]+out+s[pf.end():]
open(path,'w').write(s); print('split',name,len(parts))
