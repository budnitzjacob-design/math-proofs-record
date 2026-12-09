"""Replay with period-by-period direct substring comparisons, independent of search."""
import json
from pathlib import Path
from itertools import product

def square_free(word):
    # Equality at positions separated by p forms runs. A run of p is a square.
    masks = [int(''.join('1' if c == letter else '0' for c in word), 2)
             for letter in '012']
    for p in range(1, len(word)//2+1):
        equal = sum(m & (m >> p) for m in masks)
        step = 1
        while equal and step * 2 <= p:
            equal &= equal >> step
            step *= 2
        if equal & (equal >> (p-step)):
            return False
    return True

def audit_gap():
    cert = json.loads(Path(__file__).with_name('power.json').read_text())
    for w, patch in cert.items():
        m = len(patch)
        assert 1 <= m <= 4 and len(w) == 10*m and w[:m] != patch
        assert square_free(patch+w[m:])
    count = 0
    def walk(w):
        nonlocal count
        if len(w)==40:
            assert any(w[:i] in cert for i in (10,20,30,40))
            count += 1
            return
        for c in '012':
            t = w+c
            for p in range(1,len(t)):
                size = (9*p)//5+1
                if size > len(t):
                    break
                if all(t[-j]==t[-j-p] for j in range(1,size-p+1)):
                    break
            else:
                walk(t)
                continue
            if size > len(t):
                walk(t)
    walk('01')
    return dict(words=count, patches=len(cert))

result=audit_gap()
assert result==dict(words=29729,patches=1011)
print(result)
