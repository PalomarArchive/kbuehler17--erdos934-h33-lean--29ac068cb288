import itertools
from collections import deque
lines=[sorted({i%7,(i+1)%7,(i+3)%7}) for i in range(7)]
E=set()
for L,pts in enumerate(lines):
    for p in pts: E.add((p,7+L))
E.remove((0,7)); E|={(0,14),(7,14)}
n=15
adj={v:set() for v in range(n)}
for a,b in E: adj[a].add(b); adj[b].add(a)
print(len(E), max(len(adj[v]) for v in adj), sorted(E))
def bfs(s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return d
D={v:bfs(v) for v in range(n)}
bad=[(e,f) for e in E for f in E if min(D[a].get(b,99) for a in e for b in f)>=3]
print("far pairs",len(bad))
