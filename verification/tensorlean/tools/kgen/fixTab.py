import re,sys,json
k=int(sys.argv[1]); tabtxt=open(sys.argv[2]).read(); L=int(sys.argv[3])
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
hdr=tabtxt.split('\n')[0]; print(hdr)
m=dict(re.findall(r'(\w+)=(\w+)',hdr)); assert m['bad']=='false', hdr
nldm=int(m['nldm']); nmma=int(m['nmma']); NC=int(m['NC']); BB=int(m['BB']); PB=int(m['PB'])
defs={mm.group(1):mm.group(0) for mm in re.finditer(r'^def (\w+) : [^\n]*$',tabtxt,re.M)}
p=f'{d}/GemmLdTabG.lean'; s=open(p).read()
s=re.sub(r'^def ldmPosL : List Nat := [^\n]*$',lambda _: defs['ldmPosL'],s,flags=re.M)
s=re.sub(r'^def ldRow\d+ : List Nat := [^\n]*\n','',s,flags=re.M)
s=re.sub(r'^def ldTab : List \(List Nat\) := [^\n]*$',lambda _: '\n'.join(defs[f'ldRow{j}'] for j in range(nldm))+'\n'+defs['ldTab'],s,flags=re.M)
s=s.replace('theorem ldPos_2 : ldPosR 2200 3276',f'theorem ldPos_2 : ldPosR 2200 {max(L,2200)}')
s=s.replace('(e / 32, e % 32)',f'(e / {BB}, e % {BB})').replace('decide (i < 32)',f'decide (i < {NC})').replace('decide (p ≤ 6)',f'decide (p ≤ {PB})')
q=[nldm*j//4 for j in range(5)]
for j,(a,b) in enumerate([(0,17),(17,34),(34,51),(51,68)]):
    s=s.replace(f'theorem ldOK_{j} : ldOKR {a} {b} = true',f'theorem ldOK_{j} : ldOKR {q[j]} {q[j+1]} = true')
s=s.replace('(List.range 3276)',f'(List.range {L})').replace('(List.range 3277)',f'(List.range {L+1})')
s=s.replace("trace's 68 `ldmatrix`",f"trace's {nldm} `ldmatrix`")
open(p,'w').write(s)
p=f'{d}/GemmMmaTabG.lean'; s=open(p).read()
s=re.sub(r'^def mmaPosL : List Nat := [^\n]*$',lambda _: defs['mmaPosL'],s,flags=re.M)
s=s.replace('mmaPosR 2200 3276',f'mmaPosR 2200 {max(L,2200)}').replace("trace's 128 `mma.sync`",f"trace's {nmma} `mma.sync`")
s=s.replace('(List.range 3276)',f'(List.range {L})').replace('(List.range 3277)',f'(List.range {L+1})')
open(p,'w').write(s)
json.dump({'nldm':nldm,'nmma':nmma,'NC':NC,'BB':BB,'PB':PB},open(f'/tmp/gk/cnt{k}.json','w'))
print('ok')
