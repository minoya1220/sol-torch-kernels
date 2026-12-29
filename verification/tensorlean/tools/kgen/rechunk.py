# Re-cut the ldPosR and ldOKR checks into smaller chunks, and the proofs that join them.
import re,sys
k=int(sys.argv[1]); L=int(sys.argv[2]); NL=int(sys.argv[3]); ps=int(sys.argv[4]); ls=int(sys.argv[5])
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
def cuts(n,st): 
    r=list(range(0,n,st))+[n]; return list(zip(r,r[1:]))
P=cuts(L,ps); Q=cuts(NL,ls)
p=f'{d}/GemmLdTabG.lean'; s=open(p).read()
s=re.sub(r'(set_option maxRecDepth 100000 in\n)?theorem ldPos_\d+ : ldPosR \d+ \d+ = true := by decide \+kernel\n\n?','',s)
s=re.sub(r'(set_option maxRecDepth 100000 in\n)?theorem ldOK_\d+ : ldOKR \d+ \d+ = true := by decide \+kernel\n\n?','',s)
a=s.find('def ldPosR'); a=s.find('\n\n',a)+2
s=s[:a]+''.join(f'set_option maxRecDepth 100000 in\ntheorem ldPos_{i} : ldPosR {x} {y} = true := by decide +kernel\n\n' for i,(x,y) in enumerate(P))+s[a:]
b=s.find('def ldOKR'); b=s.find('\n\n',b)+2
s=s[:b]+''.join(f'set_option maxRecDepth 100000 in\ntheorem ldOK_{i} : ldOKR {x} {y} = true := by decide +kernel\n\n' for i,(x,y) in enumerate(Q))+s[b:]
open(p,'w').write(s)
def chain(var,hb,names,rng,last):
    out=''
    for i,(x,y) in enumerate(rng):
        if i<len(rng)-1: out+=f'  by_cases h{i} : {var} < {y}\n  · exact go {x} {y} {names}_{i} (by omega) h{i}\n'
        else: out+=f'  · exact go {x} {y} {names}_{i} (by omega) {last}\n'
    return out
p=f'{d}/GemmLdmDataG.lean'; s=open(p).read()
s=re.sub(r'  by_cases h1 : k < 1100\n.*?  · exact go 2200 \d+ ldPos_2 \(by omega\) hk\n',lambda m: chain('k','',  'ldPos',P,'hk'),s,flags=re.S)
open(p,'w').write(s)
p=f'{d}/GemmReadG.lean'; s=open(p).read()
s=re.sub(r'  by_cases h17 : pi < 33\n.*?  · exact go 99 \d+ ldOK_3 \(by omega\) hpi\n',lambda m: chain('pi','','ldOK',Q,'hpi'),s,flags=re.S)
open(p,'w').write(s); print(len(P),len(Q))
