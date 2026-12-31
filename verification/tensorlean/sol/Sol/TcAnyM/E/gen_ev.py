import os
d='/root/ext/tlA/sol/Sol/TcAnyM/E'
os.makedirs(d, exist_ok=True)
names=[]; joins={}
def write(n, stmt):
    open(f'{d}/{n}.lean','w').write(f'''import Sol.TcAnyM.EventLit

namespace Sol.TcAnyM
open Sol.TcAnyS.K Sol.TcKS.GemmRunG

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {n.lower()} : {stmt} := by
  decide +kernel

end Sol.TcAnyM
''')
    names.append(n)
# 16-tile start: ck j every 200, then 134 to s4134
parts=[]
for j in range(20):
    n=f'E16_{j:02d}'
    write(n, f'evW iex (decS 16) 200 {200*j} (ck {j}) (evIn ev16 {200*j} {200*(j+1)}) (ck {j+1}) = true')
    parts.append((n.lower(),200))
n='E16_20'; write(n, 'evW iex (decS 16) 134 4000 (ck 20) (evIn ev16 4000 4134) s4134 = true'); parts.append((n.lower(),134))
joins[16]=parts
for T0,(L,r) in {9:(21,32),10:(27,10),11:(32,88)}.items():
    parts=[]; idx=0
    while idx+2 <= L-1:
        n=f'E{T0}_{idx:02d}'
        write(n, f'evW (iexL stw{T0}) (decS {T0}) 200 {100*idx} (ckD{T0}.getD {idx} s4134) (evIn evD{T0} {100*idx} {100*idx+200}) (ckD{T0}.getD {idx+2} s4134) = true')
        parts.append((n.lower(),200)); idx+=2
    last=(L-1-idx)*100 + r
    n=f'E{T0}_end'
    write(n, f'evW (iexL stw{T0}) (decS {T0}) {last} {100*idx} (ckD{T0}.getD {idx} s4134) (evIn evD{T0} {100*idx} {100*idx+last}) endD{T0}.2 = true')
    parts.append((n.lower(),last))
    joins[T0]=parts
open('/tmp/gk/ev_names.txt','w').write('\n'.join(names))
import json; json.dump(joins, open('/tmp/gk/ev_joins.json','w'))
print(len(names))
