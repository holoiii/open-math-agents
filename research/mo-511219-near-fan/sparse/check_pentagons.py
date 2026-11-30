"""Verify every coefficient against exact distances for every root through the decagon."""
from collections import defaultdict, deque
from itertools import combinations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from near import tri

def maximum_packing(root, n):
    boundary = {(i,i+1) for i in range(n-1)} | {(0,n-1)}
    triangles = [set(t) for t in combinations(range(n),3)
                 if set(combinations(t,2)) <= root | boundary]
    masks = [sum(1 << i for i in group) for group in combinations(range(n-2),3)
             if sum(len(triangles[i] & triangles[j]) == 2 for i,j in combinations(group,2)) == 2]
    best = {}
    def pack(vertices):
        if vertices not in best:
            best[vertices] = max((1 + pack(vertices ^ m) for m in masks if vertices & m == m),default=0)
        return best[vertices]
    return pack((1 << len(triangles))-1)

def check(n):
    roots = tri(0,n-1)
    faces = defaultdict(list)
    for i, t in enumerate(roots):
        for e in t:
            faces[t-{e}].append(i)
    graph = [[] for t in roots]
    for i,j in faces.values():
        graph[i].append(j)
        graph[j].append(i)
    d = n-3
    for i,t in enumerate(roots):
        m = maximum_packing(t,n)
        assert 5*m >= d-1
        coeff = [comb(d-2*m,k) for k in range(d-2*m+1)]
        for _ in range(m):
            larger = [0]*(len(coeff)+2)
            for k,c in enumerate(coeff):
                for j,w in enumerate((1,2,2)):
                    larger[k+j] += w*c
            coeff = larger
        distances = {i:0}
        queue = deque([i])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in distances:
                    distances[v] = distances[u]+1
                    queue.append(v)
        counts = list(distances.values())
        assert all(counts.count(k) >= bound for k,bound in enumerate(coeff))
    print(n,len(roots))
if __name__ == '__main__':
    for n in range(3,11):
        check(n)
