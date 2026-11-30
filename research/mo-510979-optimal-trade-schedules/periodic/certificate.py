"""Verify the two bounded-window certificates using only Python's standard library."""
from pathlib import Path
from collections import Counter
from itertools import chain
import hashlib
import json

HERE=Path(__file__).resolve().parent

def degree(n,x):
    return (7 if x<n-7 else 6) if x%2==0 else -(6 if x<6 else 5)

def seed(n0):
    text=(HERE/f'rounds-{n0}-3-12-0-0-5-4-7.txt').read_text()
    rows=[[0]*n0 for _ in range(12)]
    for line in text.splitlines():
        t,a,b=map(int,line.split())
        assert 0<=t<12 and 0<=a<b<n0
        d=(b-a+n0//2)%n0-n0//2
        assert d and abs(d)<=7 and rows[t][a]==rows[t][b]==0
        rows[t][a],rows[t][b]=d,-d
    return rows

def columns(rows):
    n=len(rows[0])
    return [(degree(n,x),)+tuple(row[x] for row in rows) for x in range(n)]

def grow(xs,s=7,p=4):
    return xs[:s]+xs[s:s+p]+xs[s:]

def windows(cols):
    return [tuple(cols[(a+j)%len(cols)] for j in range(8)) for a in range(len(cols))]

def local(window):
    # Any jump to the right at the first site of an 8-site window is reciprocated.
    # Any jump to the left at the last site is reciprocated.
    for t in range(1,13):
        a,b=window[0][t],window[7][t]
        assert abs(a)<=7 and abs(b)<=7
        if a>0: assert window[a][t]==-a
        if b<0: assert window[7+b][t]==-b
    # All trajectories lie in one such window, with their origin at an end.
    for i,want in [(0,1),(7,-1)]:
        d=window[i][0]
        if d*want<0:continue
        pos=i
        trail=[pos]
        for t in range(1,13):
            pos+=window[pos][t]
            assert 0<=pos<=7
            if pos!=trail[-1]:trail.append(pos)
        assert sorted(trail)==list(range(min(i,i+d),max(i,i+d)+1))

def independent_physical(rows):
    n=len(rows[0]);m=n//2
    boxes=list(range(n))
    seen=[1<<x for x in boxes]
    tape=[]
    def exchange(u,v):
        i,j=boxes[u],boxes[v]
        assert not seen[i]>>v&1 and not seen[j]>>u&1
        seen[i]|=1<<v;seen[j]|=1<<u
        boxes[u],boxes[v]=j,i
    for t in range((m-3)*n):
        exchange(2*t%n,(2*t+1)%n)
    for t,row in enumerate(rows):
        for u,d in enumerate(row):
            v=(u+d)%n
            if u<v:
                assert row[v]==-d
                exchange(u,v)
                tape.append((u,v))
    assert set(seen)=={(1<<n)-1}
    assert (m-3)*n+len(tape)==n*(n-1)//2

def verify():
    out={}
    for n0 in [21,23]:
        row0=seed(n0)
        row=[grow(r,s=5) for r in row0]
        n=n0+4
        cols=columns(row)
        assert cols[7:14]==cols[11:18]
        for w in windows(cols):local(w)
        independent_physical(row0)
        independent_physical(row)
        # This also independently checks the cyclic factor-count formula for t=1..20.
        w0=Counter(windows(cols))
        extra=Counter(windows(cols)[7:11])
        for h in range(1,21):
            cs=cols[:7]+cols[7:11]*h+cols[7:]
            assert all(q[0]==degree(len(cs),a) for a,q in enumerate(cs))
            assert Counter(windows(cs))==w0+Counter({w:t*h for w,t in extra.items()})
        record={}
        for k,r in [(n0,row0),(n,row)]:
            record[k]={'signed_rows':r,'weights':[sum(x!=0 for x in rr)//2 for rr in r]}
            print(f'n={k}, row swap counts = {record[k]["weights"]}, total={sum(record[k]["weights"])}')
        out[n0]=record
    p=HERE/'certificates.json'
    p.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('certificates.json sha256',hashlib.sha256(p.read_bytes()).hexdigest())
    print('Both marked width-eight circular window checks passed.')
if __name__=='__main__':verify()
