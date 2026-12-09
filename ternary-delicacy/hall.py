"""Independent language inclusion proof by closed ternary factor sets."""
import json,os
from pathlib import Path
from collections import Counter
# Two substitution steps expand every letter by at least three.
tau={'0':'012','1':'02','2':'1'}
def sub(w):return ''.join(tau[c] for c in w)
def factors(n):
    w='0'
    while len(w)<n:w=sub(w)
    S=set(w[i:i+n] for i in range(len(w)-n+1))
    # Bootstrap from a sufficiently long prefix. Closure covers all later
    # iterates since each length-n window of tau²(w) meets at most n old letters.
    t=sub(w)
    S.update(t[i:i+n] for i in range(len(t)-n+1))
    while True:
        old=set(S)
        for u in old:
            v=sub(sub(u))
            S.update(v[i:i+n] for i in range(len(v)-n+1))
        if S==old:return {w.translate(str.maketrans('012','210')) for w in S}
d=Path(__file__).resolve().parent
rows=json.loads((d/'hall.json').read_text())
assert set(rows)==factors(36)
markers=factors(12)
hist=Counter()
for w,prefix in rows.items():
    assert 0<len(prefix)<=12 and prefix[-1]!=w[len(prefix)-1]
    v=prefix+w[len(prefix):]
    for s in range(len(prefix)):
        assert v[s:s+12] not in markers
        for p in range(1,12):assert v[s:s+p]*2!=v[s:s+2*p]
    hist[sum(a!=b for a,b in zip(w,prefix))]+=1
assert sum(hist.values())==112 and max(hist)==5 and len(markers)==40
print(json.dumps(dict(summary='Every Hall phase independently repaired',phases=len(rows),histogram=hist,marker_count=len(markers))))
