# Error bound at large K: tree height bound H (= K/16 when above 16) and the tile-sum bound 2^B.
import sys,math
k=int(sys.argv[1]); C=k//16; H=max(16,C); B=80+math.ceil(math.log2(k))
B=max(B,88)
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
p=f'{d}/GemmErrBase.lean'; s=open(p).read(); o=s
s=s.replace('theorem q_le : (1 + (u32 : 𝕜)) ^ 16 ≤ 2 := by',f'theorem q_le : (1 + (u32 : 𝕜)) ^ {H} ≤ 2 := by')
if s!=o: open(p,'w').write(s); print('patched GemmErrBase')
for f in ['GemmErrG','GemmErrE']:
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    for a,b in [('(1 + u32) ^ 16',f'(1 + u32) ^ {H}'),('(1 + u32 : 𝕜) ^ 16',f'(1 + u32 : 𝕜) ^ {H}'),
                ('height T ≤ 16',f'height T ≤ {H}'),('height T0 ≤ 16',f'height T0 ≤ {H}'),('height T1 ≤ 16',f'height T1 ≤ {H}'),
                ('tree_hw U 16 ',f'tree_hw U {H} '),('2 ^ (88 : ℕ)',f'2 ^ ({B} : ℕ)'),('(2 : 𝕜) ^ (88 : ℕ)',f'(2 : 𝕜) ^ ({B} : ℕ)'),
                ('height at most 16',f'height at most {H}'),('3 * S + 64',f'3 * S + {max(64,4*C)}'),
                (f'4 * (2 : 𝕜) ^ ({B} : ℕ) + 64 ≤',f'4 * (2 : 𝕜) ^ ({B} : ℕ) + {max(64,4*C)} ≤')]:
        s=s.replace(a,b)
    import re
    if H>16 and 'set_option maxRecDepth 100000\n' not in s:
        m=re.search(r'^namespace [^\n]*\n',s,re.M); s=s[:m.end()]+'set_option maxRecDepth 100000\n'+s[m.end():]
    if s!=o: open(p,'w').write(s); print('patched',f)
