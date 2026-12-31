# Split an `allPlaces fun m k => BODY` check into chunks of the shared trace plus the tails.
import re,sys
path,name,chunk,N=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
s=open(path).read()
m=re.search(rf'def {name} : Bool := allPlaces fun m k =>(.*?)\n\n',s,re.S); assert m
body=m.group(1); body=body if body[:1]=='\n' else ' '+body
f=f'(fun m k =>{body})'
pf=re.search(rf'(set_option maxRecDepth \d+ in\n)?theorem {name}_ok : {name} = true := by decide \+kernel\n',s); assert pf
parts=[]; a=0
while a<N: n=min(chunk,N-a); parts.append((len(parts),a,n)); a+=n
out=''
for i,a,n in parts:
    out+=f"set_option maxRecDepth 100000 in\ntheorem {name}_c{i} : (List.range' {a} {n}).all ({f} 0) = true := by decide +kernel\n\n"
out+=f"set_option maxRecDepth 100000 in\ntheorem {name}_t : ((List.range 16).all fun m => (List.range (lenV m)).all fun j => {f} m (kE + j)) = true := by decide +kernel\n\n"
out+=f"theorem {name}_ok : {name} = true := by\n  unfold {name} allPlaces\n  rw [Bool.and_eq_true]\n  refine ⟨List.all_eq_true.mpr fun k hk => ?_, {name}_t⟩\n  have hk' := List.mem_range.mp hk\n  have hN : kE = {N} := rfl\n"
for i,a,n in parts:
    ex=f"exact List.all_eq_true.mp {name}_c{i} k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)"
    if i<len(parts)-1: out+=f"  by_cases h{i} : k < {a+n}\n  · {ex}\n"
    else: out+=f"  {ex}\n"
s=s[:pf.start()]+out+s[pf.end():]; open(path,'w').write(s); print('split',name,len(parts))
