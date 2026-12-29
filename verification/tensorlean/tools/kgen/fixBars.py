import re,sys,json
k=int(sys.argv[1]); P=json.load(open(sys.argv[2])); bars=P['bars']; nb=len(bars)
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in ['GemmThreadG','GemmThreadE','GemmCtaE','GemmCtaG']:
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    # ph_small simp list
    s=re.sub(r'simp \[show ¬ \(312 < k\) from this,(?:\s*show ¬ \(\d+ < k\) by omega,?)+\]',
             'simp [show ¬ (312 < k) from this, '+', '.join(f'show ¬ ({b} < k) by omega' for b in bars[1:])+']', s)
    s=re.sub(r'simp \[(?:\s*show \d+ < k by omega,?)+\]',
             'simp ['+', '.join(f'show {b} < k by omega' for b in bars)+']', s)
    s=s.replace('theorem bar_le {p : Nat} (hp : p < 8) : barsL.getD p 0 ≤',f'theorem bar_le {{p : Nat}} (hp : p < {nb}) : barsL.getD p 0 ≤')
    if s!=o: open(p,'w').write(s); print('patched',f)
