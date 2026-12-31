# Move the epilogue stores' replay from the last full checkpoint ck S to the mid checkpoint ckMidG (S*200 + H).
import re,sys
k=int(sys.argv[1]); S=int(sys.argv[2]); H=int(sys.argv[3])
base=200*S; mid=base+H; d=f'/root/ext/tlA/sol/Sol/TcK{k}'
for f in ['GemmFootG','GemmGridDefG','GemmGridG','GemmCoverG','GemmOutG','GemmOutTabG']:
    p=f'{d}/{f}.lean'; s=open(p).read(); o=s
    s=s.replace(f'(ck {S})','ckMidG')
    s=s.replace(f'rw [show {base} + m = 200 * {S} + m by rfl, cstepN_add, reach_ck {S} le_rfl, Option.bind_some]',
                f'rw [show {mid} + m = 200 * {S} + {H} + m by rfl, cstepN_add, cstepN_add, reach_ck {S} le_rfl, Option.bind_some,\n    (stretchTabOK_eq stretch_27a).1, Option.bind_some]')
    s=re.sub(rf'\b(wrList|wrAt\'|stvAt|key) (\d+)\b',lambda m: f'{m.group(1)} {int(m.group(2))-H}' if int(m.group(2))>=H else m.group(0),s)
    s=re.sub(rf'\b{base} \+ (\d+)\b',lambda m: f'{mid} + {int(m.group(1))-H}',s)
    s=s.replace(f'{base} + m',f'{mid} + m').replace(f'place {base}',f'place {mid}')
    if s!=o: open(p,'w').write(s); print('patched',f)
