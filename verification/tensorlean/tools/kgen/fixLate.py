import re,sys,os
k=int(sys.argv[1]); S=int(sys.argv[2]); D=int(sys.argv[3])   # S = full G stretches, D = L - 3276
B=3200+D; base=200*S; dl=B-base
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in ['GemmFootG','GemmGridDefG','GemmGridG','GemmCoverG','GemmOutG','GemmOutTabG','GemmErrG','GemmInstrG']:
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    s=s.replace('(ck 16)',f'(ck {S})').replace('reach_ck 16 le_rfl',f'reach_ck {S} le_rfl')
    s=s.replace(f'show {B} + m = 200 * 16 + m by rfl',f'show {base} + m = 200 * {S} + m by rfl')
    for a in (8,31,54,74):
        s=re.sub(rf'\b(wrList|wrAt\'|stvAt) {a}\b',lambda m: f'{m.group(1)} {a+dl}',s)
        s=s.replace(f'{B} + {a}',f'{base} + {a+dl}')
        s=re.sub(rf'\(key {a} (l\d) (h\d) h\)',lambda m: f'(key {a+dl} {m.group(1)} {m.group(2)} h)',s)
    s=s.replace(f'{B} + m',f'{base} + m').replace(f'place {B}:',f'place {base}:').replace(f'at `{B} + m`',f'at `{base} + m`')
    if s!=o: open(p,'w').write(s); print('patched',f)
