# K-size rules: K columns, T = K/64 k-tiles (trips), C = K/16 k-chunks
import sys,os
k=int(sys.argv[1]); K=k; T=K//64; C=K//16
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
R={
 'GemmOutTabG':[
   ('∧ p / 256 < 4 then', f'∧ p / 256 < {T} then'),
   ('addTree T && (leaves T).length == 16 &&', f'addTree T && (leaves T).length == {C} &&'),
   ('(List.range 16).all fun ch => ((leaves T)', f'(List.range {C}).all fun ch => ((leaves T)'),
   ('#lit rowTG : List (List (Nat × Nat × Nat)) := (List.range 128).map fun ki =>', f'#lit rowTG : List (List (Nat × Nat × Nat)) := (List.range {32*T}).map fun ki =>'),
   ('def rowTOK : Bool := rowTG == (List.range 128).map fun ki =>', f'def rowTOK : Bool := rowTG == (List.range {32*T}).map fun ki =>'),
 ],
}
import re
KS=['GemmFragG','GemmFragE','GemmGridDefE','GemmGridE','GemmGridDefG','GemmGridG','GemmOutG','GemmOutE','GemmOutValE','GemmErrG','GemmErrE']
def ksize(s):
    s=re.sub(r'(?<!p / )(?<!pa / )(?<!pb / )\b256\b(?! \* na\b)(?! \* n\b)','@K1@',s)
    s=re.sub(r'\b32768\b','@K128@',s)
    s=re.sub(r'\b512\b','@K2@',s)
    s=re.sub(r'\b496\b','@K2m@',s)
    s=s.replace('@K1@',str(K)).replace('@K128@',str(128*K)).replace('@K2@',str(2*K)).replace('@K2m@',str(2*K-16))
    s=s.replace('chunk s (p / 256) < 16',f'chunk s (p / 256) < {C}')
    return s
only=sys.argv[2:]
for f in KS:
    if only and f not in only: continue
    p=f'{d}/{f}.lean'; t=open(p).read(); open(p,'w').write(ksize(t))
for f,rules in R.items():
    if only and f not in only: continue
    p=f'{d}/{f}.lean'; s=open(p).read()
    for a,b in rules:
        n=s.count(a)
        if n==0: print('MISSING',f,a[:60])
        s=s.replace(a,b)
    open(p,'w').write(s)
print('ok')
