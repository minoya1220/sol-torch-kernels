import re,sys,json,os
k=int(sys.argv[1]); C=json.load(open(f'/tmp/gk/cnt{k}.json')); n=C['nldm']
q=[n*j//4 for j in range(5)]
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in open('/tmp/gk/order.txt').read().split():
    if f=='GemmLdTabG': continue
    p=f'{d}/{f}.lean'
    if not os.path.exists(p): continue
    s=open(p).read(); o=s
    if f in ('GemmReadG','GemmReadE'):
        s=s.replace('by_cases h17 : pi < 17\n  · exact go 0 17 ldOK_0 (by omega) h17',f'by_cases h17 : pi < {q[1]}\n  · exact go 0 {q[1]} ldOK_0 (by omega) h17')
        s=s.replace('by_cases h34 : pi < 34\n  · exact go 17 34 ldOK_1 (by omega) h34',f'by_cases h34 : pi < {q[2]}\n  · exact go {q[1]} {q[2]} ldOK_1 (by omega) h34')
        s=s.replace('by_cases h51 : pi < 51\n  · exact go 34 51 ldOK_2 (by omega) h51',f'by_cases h51 : pi < {q[3]}\n  · exact go {q[2]} {q[3]} ldOK_2 (by omega) h51')
        s=s.replace('· exact go 51 68 ldOK_3',f'· exact go {q[3]} 68 ldOK_3')
    s=re.sub(r'\b68\b',str(n),s)
    PB=C['PB']; NC=C['NC']; BB=C['BB']
    if f in ('GemmReadG','GemmReadE'):
        s=s.replace('ph k ≤ 6',f'ph k ≤ {PB}').replace('(hp6 : p ≤ 6)',f'(hp6 : p ≤ {PB})').replace('theorem bar6 {p : Nat} (hp : p ≤ 6)',f'theorem bar6 {{p : Nat}} (hp : p ≤ {PB})').replace('`1 ≤ p ≤ 6`',f'`1 ≤ p ≤ {PB}`')
    s=s.replace('cpaPos.length = 32 := rfl',f'cpaPos.length = {NC} := rfl')
    if f in ('GemmFragG','GemmFragE','GemmMmaDataG','GemmMmaDataE'):
        s=s.replace('(hi : i < 32)',f'(hi : i < {NC})')
        s=s.replace('(ldEnt pi t).2 < 32 := by',f'(ldEnt pi t).2 < {BB} := by')
    if f in ('GemmFragG','GemmFragE'):
        s=s.replace('(List.range 32).map fun i =>',f'(List.range {NC}).map fun i =>').replace('(List.range 32).all fun i =>',f'(List.range {NC}).all fun i =>')
    if f=='GemmMmaDataG':
        s=s.replace('def ldTabOK : Bool := ldTab.all fun row => row.all fun e => decide (e < 4096)',
          f'def ldTabOK : Bool := ldTab.all fun row => row.all fun e => decide (e < {128*BB}) && decide (e % {BB} < {NC})') if ' % ' not in s[s.find('def ldTabOK'):s.find('def ldTabOK')+200] else s
        a=s.find('theorem ldEnt_lt (pi t : Nat)'); b=s.find('theorem cpaPos_getD_mem')
        if a>=0 and b>a:
            s=s[:a]+f'''theorem ldEnt_lt (pi t : Nat) : (ldEnt pi t).1 < 128 ∧ (ldEnt pi t).2 < {NC} := by
  simp only [ldEnt]
  have h : (ldTab.getD pi []).getD t 0 < {128*BB} ∧ (ldTab.getD pi []).getD t 0 % {BB} < {NC} := by
    rcases Nat.lt_or_ge pi ldTab.length with hp | hp
    · have e1 : ldTab.getD pi [] = ldTab[pi] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
      rw [e1]
      have hrow := List.all_eq_true.mp ldTabOK_ok _ (List.getElem_mem hp)
      rcases Nat.lt_or_ge t ldTab[pi].length with ht | ht
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
        simpa using List.all_eq_true.mp hrow _ (List.getElem_mem ht)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]; simp
    · have e1 : ldTab.getD pi [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp, Option.getD_none]
      rw [e1]; simp
  omega

'''+s[b:]
    if s!=o: open(p,'w').write(s); print('patched',f)
