import re,os,sys
k=int(sys.argv[1]); src='/root/ext/tlA/sol/Sol/Tc'; dst=f'/root/ext/tlA/sol/Sol/TcK{k}'
os.makedirs(dst,exist_ok=True)
kd=open('/tmp/gk/kdep.txt').read().split()
kds=set(kd)
KNS=set('GemmAddrE GemmAddrG GemmBridgeE GemmCtaE GemmCtaG GemmEnvE GemmEnvG GemmEpiE GemmEpiG GemmEpiTabG GemmErrE GemmErrG GemmFootE GemmFootG GemmFragE GemmFragG GemmGridE GemmGridG GemmIexE GemmIexG GemmInstrE GemmInstrG GemmInvE GemmInvG GemmLaunchE GemmLaunchG GemmOutE GemmOutG GemmPosE GemmPosG GemmRun GemmRunE GemmRunG GemmSoundE GemmSoundG GemmThreadE GemmThreadG GemmWarpE GemmWarpG'.split())
pre=f'Sol.TcK{k}'
def conv(s):
    s=re.sub(r'^import Sol\.Tc\.(\w+)', lambda m: f'import {pre}.{m.group(1)}' if m.group(1) in kds else m.group(0), s, flags=re.M)
    s=re.sub(r'\bSol\.Tc\.(Gemm[A-Z]\w*)', lambda m: f'{pre}.{m.group(1)}' if (m.group(1) in KNS or m.group(1) in kds) else m.group(0), s)
    s=re.sub(r'^(namespace Sol\.TcK\d+\.\S+)\n', lambda mm: mm.group(1)+'\nopen Sol.Tc\n', s, flags=re.M)
    return s
only=sys.argv[3:] if len(sys.argv)>3 else None
for f in kd:
    if only and f not in only: continue
    p=f'{dst}/{f}.lean'
    if os.path.exists(p) and len(sys.argv)<3: continue
    s=open(f'{src}/{f}.lean').read()
    s=conv(s)
    if f=='GemmRun': s=s.replace('def KK : Int := 256',f'def KK : Int := {k}')
    open(p,'w').write(s)
print('ok',len(kd))
