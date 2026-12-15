"""Verify a 23-edge upper-bound witness for stab(C15;1). No dependencies."""
import json
from collections import defaultdict
edges = [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(2,6),(3,5),(3,7),
         (4,8),(5,9),(6,7),(6,9),(7,8),(8,9)]
subdivide = {(0,3),(1,5),(6,9),(7,8)}
expanded = []
next_vertex = 10
for u,v in edges:
    if (u,v) in subdivide:
        expanded.extend([(u,next_vertex),(next_vertex,next_vertex+1),(next_vertex+1,v)])
        next_vertex += 2
    else:
        expanded.append((u,v))
g = defaultdict(set)
for u,v in expanded:
    g[u].add(v)
    g[v].add(u)
assert len(expanded) == 23 == len({tuple(sorted(e)) for e in expanded})
assert len(g) == 18
def witness(deleted):
    for start in sorted(g):
        if start == deleted: continue
        def visit(path, seen):
            if len(path) == 15:
                return path if start in g[path[-1]] else None
            for v in sorted(g[path[-1]]):
                if v == deleted or v <= start or v in seen: continue
                found = visit(path+[v], seen|{v})
                if found: return found
            return None
        answer = visit([start], {start})
        if answer: return answer
    return None
cert = {v: witness(v) for v in sorted(g)}
for deleted, cycle in cert.items():
    assert cycle is not None and len(set(cycle)) == 15 and deleted not in cycle
    assert all(v in g[u] for u,v in zip(cycle,cycle[1:]+cycle[:1]))
print(json.dumps({"edges":expanded, "cycles_after_deletion":cert}, indent=2))
