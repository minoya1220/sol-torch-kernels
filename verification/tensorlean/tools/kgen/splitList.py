# Split `def NAME : Bool := LIST.all F` (proof by decide +kernel) into 4 pieces of 16.
import re,sys
path,name,lst=sys.argv[1],sys.argv[2],sys.argv[3]; Z=int(sys.argv[4]) if len(sys.argv)>4 else 16
s=open(path).read()
m=re.search(rf'def {name} : Bool := {lst}\.all (fun .*?)\n\nset_option maxRecDepth 100000 in\ntheorem {name}_ok : {name} = true := by decide \+kernel\n',s,re.S)
assert m
F=m.group(1)
def nest(j):
    x=lst
    for _ in range(j): x=f'(List.drop {Z} {x})'
    return x
t=''
for j in range(4):
    l = f'(List.take {Z} {nest(j)})' if j<3 else nest(3)
    t+=f'set_option maxRecDepth 100000 in\ntheorem {name}_{j} : {l}.all ({F}) = true := by decide +kernel\n\n'
t+=f'theorem {name}_ok : {name} = true := by\n  unfold {name}\n'
for j in range(3):
    t+=f'  rw [← List.take_append_drop {Z} {nest(j)}, List.all_append, Bool.and_eq_true]\n  refine ⟨{name}_{j}, ?_⟩\n'
t+=f'  exact {name}_3\n'
s=s[:m.start()]+f'def {name} : Bool := {lst}.all {F}\n\n'+t+s[m.end():]
open(path,'w').write(s); print('split',name)
