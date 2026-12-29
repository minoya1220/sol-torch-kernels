import re,sys
k=int(sys.argv[1]); T=k//64; C=k//16
d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in ['GemmOutG','GemmOutE','GemmErrG','GemmErrE','GemmOutValE']:
    p=f'{d}/{f}.lean'
    try: s=open(p).read()
    except FileNotFoundError: continue
    o=s
    s=s.replace('(hs : mmaSites.idxOf s < 32) (hn : n < 4) (hw : w < 4)',f'(hs : mmaSites.idxOf s < 32) (hn : n < {T}) (hw : w < 4)')
    s=s.replace('have h : rowTG = (List.range 128).map fun ki =>',f'have h : rowTG = (List.range {32*T}).map fun ki =>')
    s=s.replace('have hk : kIdx s n < 128 := by',f'have hk : kIdx s n < {32*T} := by')
    s=s.replace(f'(List.range 16).flatMap fun ch => (List.range 16).map (16 * ch + ·)',f'(List.range {C}).flatMap fun ch => (List.range 16).map (16 * ch + ·)')
    s=s.replace('theorem perm16 {l : List Nat} (hlen : l.length = 16) (hc : ∀ ch < 16, l.count ch = 1) : l.Perm (List.range 16)',
                f'theorem perm16 {{l : List Nat}} (hlen : l.length = {C}) (hc : ∀ ch < {C}, l.count ch = 1) : l.Perm (List.range {C})')
    s=s.replace('have hsub : (List.range 16).Subperm l',f'have hsub : (List.range {C}).Subperm l')
    s=s.replace('((leaves T).map ch).Perm (List.range 16)',f'((leaves T).map ch).Perm (List.range {C})').replace('((leaves T).map chf).Perm (List.range 16)',f'((leaves T).map chf).Perm (List.range {C})')
    if f in ('GemmErrG','GemmErrE'):
        for a,b in [('nodes T0 == 16 && nodes T1 == 16',f'nodes T0 == {C} && nodes T1 == {C}'),
                    ('nodes T = 16 ∧ height T ≤ 16',f'nodes T = {C} ∧ height T ≤ 16'),
                    ('(rhoM * S + 16 * tauM amax) + ((1 + u32) ^ 16 - 1) * S + 16 * (1 + u32) ^ 16 * e32',
                     f'(rhoM * S + {C} * tauM amax) + ((1 + u32) ^ 16 - 1) * S + {C} * (1 + u32) ^ 16 * e32'),
                    ('Stile L M₀ c r cc = ((List.range 16).map (Sch L M₀ c r cc)).sum',f'Stile L M₀ c r cc = ((List.range {C}).map (Sch L M₀ c r cc)).sum'),
                    ('rhoM * Stile L M₀ c r cc + 16 * τ',f'rhoM * Stile L M₀ c r cc + {C} * τ'),
                    ('(leaves T).length = 16',f'(leaves T).length = {C}'),
                    ('(leaves T0).length == 16 && (leaves T1).length == 16',f'(leaves T0).length == {C} && (leaves T1).length == {C}'),
                    ('(h : leafRC o v = some (ra, rb, ch)) : ch < 16',f'(h : leafRC o v = some (ra, rb, ch)) : ch < {C}'),
                    ('(hr : r < 64) (hcc : cc < 64) (hch : ch < 16)',f'(hr : r < 64) (hcc : cc < 64) (hch : ch < {C})')]:
            s=s.replace(a,b)
        for a,b in [('16 * τ',f'{C} * τ'),('(S + 16)',f'(S + {C})'),('S + 16 :=',f'S + {C} :='),('16 * q * e ≤ 32',f'{C} * q * e ≤ {2*C}'),
                    ('2 * (16 * ((2 : 𝕜) ^ (84 : ℕ) + 1) + 16 * 2 ^ (84 : ℕ)) + 32',f'2 * ({C} * ((2 : 𝕜) ^ (84 : ℕ) + 1) + {C} * 2 ^ (84 : ℕ)) + {2*C}'),
                    ('2 * (2 * (2 : 𝕜) ^ (88 : ℕ) + 16) + 32',f'2 * (2 * (2 : 𝕜) ^ (88 : ℕ) + {C}) + {2*C}')]:
            s=s.replace(a,b)
    if s!=o: open(p,'w').write(s); print('patched',f)
