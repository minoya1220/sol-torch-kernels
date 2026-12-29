import re,sys,json
k=int(sys.argv[1]); P=json.load(open(sys.argv[2]))
nC=len(P['cpa']); nst=min(24,nC)
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in ['GemmAddrG','GemmAddrE']:
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    s=s.replace('(List.range 32).all fun i =>',f'(List.range {nC}).all fun i =>')
    s=re.sub(r'\b24\b',str(nst),s)
    s=s.replace('3072',str(128*nst))
    s=s.replace('cpaPos.idxOf q < 32',f'cpaPos.idxOf q < {nC}').replace('cpaPos.length = 32',f'cpaPos.length = {nC}').replace('(hi : i < 32)',f'(hi : i < {nC})')
    if s!=o: open(p,'w').write(s); print('patched',f)
