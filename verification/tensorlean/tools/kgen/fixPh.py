import re,sys,json,os
k=int(sys.argv[1]); P=json.load(open(sys.argv[2])); nb=len(P['bars'])
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in open('/tmp/gk/order.txt').read().split():
    p=f'{d}/{f}.lean'
    if not os.path.exists(p): continue
    s=open(p).read(); o=s
    s=re.sub(r'\bp < 8\b',f'p < {nb}',s); s=re.sub(r'\bp ≤ 8\b',f'p ≤ {nb}',s)
    s=re.sub(r'\bp \+ 1 < 8\b',f'p + 1 < {nb}',s)
    s=s.replace('have : p < 7 := by omega',f'have : p < {nb-1} := by omega')
    s=re.sub(r'\b7 ≤ (p|ph)\b',lambda m: f'{nb-1} ≤ {m.group(1)}',s)
    s=re.sub(r'(ph [^\n=]{1,40}) = 8 :=',lambda m: f'{m.group(1)} = {nb} :=',s)
    s=re.sub(r'\bph b < 8\b',f'ph b < {nb}',s)
    s=s.replace('simp only [barsL, List.mem_cons, List.not_mem_nil, or_false] at hb\n  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide',
      'simp only [barsL, List.mem_cons, List.not_mem_nil, or_false] at hb\n  rcases hb with '+' | '.join(['rfl']*nb)+' <;> decide')
    s=s.replace('(ph k == 8)',f'(ph k == {nb})').replace('ph k = 8 ↔',f'ph k = {nb} ↔').replace('by_cases h1 : ph k = 8',f'by_cases h1 : ph k = {nb}').replace('have hp8 : p = 8 := by',f'have hp8 : p = {nb} := by')
    if s!=o: open(p,'w').write(s); print('patched',f)
