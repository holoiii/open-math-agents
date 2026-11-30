from pathlib import Path
import sys
from hashlib import sha256
for path in map(Path,sys.argv[1:]):
    n,deficit,*raw=map(int,path.read_text().split())
    assert not deficit and len(raw)==n*(n-1)
    tokens=list(range(n)); first=[{i:0} for i in tokens]
    for t,(a,b) in enumerate(zip(raw[::2],raw[1::2]),1):
        assert 0<=a<n and 0<=b<n and a!=b
        tokens[a],tokens[b]=tokens[b],tokens[a]
        for box in [a,b]:
            assert tokens[box] not in first[box],(t,box,tokens[box])
            first[box][tokens[box]]=t
    assert all(len(f)==n for f in first)
    print(f'n={n}, {t} trades, {n*n} box/token visits, SHA-256 {sha256(path.read_bytes()).hexdigest()}')
