import re,sys
k=int(sys.argv[1]); D=int(sys.argv[2])  # D = L(K) - 3276
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
import sys as _s
ONLY=_s.argv[3:]
files=[f for f in open('/tmp/gk/order.txt').read().split() if not f.startswith('GemmTr') and f not in ('GemmRun','GemmRunG','GemmLitG','GemmRunE','GemmLitE','GemmTraceG','GemmTraceE','GemmLdTabG','GemmMmaTabG','GemmPosG')]
POS={3010,3012,3013,3040,3042,3070,3072,3073,3199,3200,3208,3231,3254,3274,3276,3277}
for f in files:
    if ONLY and f not in ONLY: continue
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    def rep(m):
        n=int(m.group(0))
        if n not in POS: return m.group(0)
        # slot count 3072 in Addr modules is not a position
        a=m.start(); ctx=s[max(0,a-20):a]
        if n==3072 and f in ('GemmAddrG','GemmAddrE') : return m.group(0)
        return str(n+D)
    s=re.sub(r'(?<![\d.])\d{4}(?![\d.])',rep,s)
    if s!=o: open(p,'w').write(s); print(f, sum(1 for _ in re.finditer(r'(?<![\d.])\d{4}(?![\d.])',o)))
