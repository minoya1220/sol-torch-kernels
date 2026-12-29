import re,sys,json
k=int(sys.argv[1]); P=json.load(open(sys.argv[2]))
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
bars=P['bars']; cms=P['cms']; waits=P['waits']; cpa=P['cpa']; stsh=P['stsh']; L=P['L']
nb=len(bars); nc=len(cms)
p=f'{d}/GemmInvG.lean'; s=open(p).read()
s=s.replace('def barsL : List Nat := [312, 551, 1221, 1799, 2319, 2839, 3012, 3072]','def barsL : List Nat := '+json.dumps(bars).replace('[','[').replace(']',']'))
s=s.replace('def cmsL : List Nat := [381, 511, 877, 1455, 1975, 2495]','def cmsL : List Nat := '+json.dumps(cms))
s=s.replace('def waitsL : List (Nat × Nat) := [(549, 1), (1219, 1), (1797, 1), (2317, 1), (2837, 1), (3010, 0)]','def waitsL : List (Nat × Nat) := ['+', '.join(f'({a}, {b})' for a,b in waits)+']')
s=re.sub(r'def cpaPos : List Nat := \[[^\]]*\]', 'def cpaPos : List Nat := '+json.dumps(cpa), s, flags=re.S)
s=s.replace('def epiStart : Nat := 3040',f'def epiStart : Nat := {stsh[0]}').replace('k ≤ 3070 ∧',f'k ≤ {stsh[-1]} ∧')
s=s.replace('def endPos : Nat := 3276',f'def endPos : Nat := {L}')
s=s.replace('(List.range 3276)',f'(List.range {L})').replace('(List.range 3277)',f'(List.range {L+1})').replace('hk : k ≤ 3276',f'hk : k ≤ {L}')
late=bars[-2]+1
s=s.replace('3013',str(late))
s=s.replace('(List.range 264)',f'(List.range {L+1-late})')
s=s.replace('7 ≤ ph k',f'{nb-1} ≤ ph k').replace('Phase 7',f'Phase {nb-1}').replace('phase 7',f'phase {nb-1}').replace('hp7 : 7 ≤ p','hp7 : '+str(nb-1)+' ≤ p')
s=s.replace('== 6 && lw','== '+str(nc)+' && lw').replace('lw ('+str(late)+' + j) == 6','lw ('+str(late)+' + j) == '+str(nc)).replace('decide (cm q < 6)',f'decide (cm q < {nc})').replace('all six commits',f'all {nc} commits')
s=s.replace('(p < 8 → k ≤ barsL',f'(p < {nb} → k ≤ barsL').replace('(p < 8 ∧ k = barsL',f'(p < {nb} ∧ k = barsL').replace('ple : p ≤ 8',f'ple : p ≤ {nb}')
open(p,'w').write(s)
print('ok')
