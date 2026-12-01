import json,sys
S,which,out=sys.argv[1],sys.argv[2],sys.argv[3]
insts=json.load(open(S+'/certs.json'))
idx=[max(range(len(insts)),key=lambda i:insts[i]['nodes'])] if which=='max' else list(range(len(insts)))
src=open(S+'/SatChecker.lean.in').read()
for i in idx:
    I=insts[i]
    cl=',\n  '.join(f'({a}, {b})' for a,b in I['clauses'])
    src+=f'\ndef cl{i} : List (Nat × Nat) := [\n  {cl}]\ndef cert{i} : Nat := {I["packed"]}\n'
    src+=f'/-- kernel {i}: {I["nodes"]} nodes, {I["tokens"]} tokens -/\ntheorem unsat{i} : node cl{i} {I["tokens"]+1} [] cert{i} = some 0 := by decide +kernel\n'
src+='end Spike\n'
open(out,'w').write(src)
print('wrote',len(idx),'instances; nodes',sum(insts[i]['nodes'] for i in idx))
