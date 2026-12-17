"""Check all restrictions by grouping bipartitions by their two rank extremes."""
from fractions import Fraction
for m in range(1,1001):
    r=12*m+10
    assert (r*m)//r==m and r*Fraction(1,r)==1 and m*Fraction(1,r)==Fraction(m,r)
    assert 10+12*m==r and r+1+m==13*m+11
assert 79347**2 > 3*22000*79347+2*22000**2
for a,b in [('0011','0101'),('001122','011223'),('00112345','01234455'),('001123456789','001122334455'),('001123456789','001233445566')]:
    count=1<<len(a)
    def ranks(x):
        return [len({j for i,j in enumerate(x) if s>>i&1}) for s in range(count)]
    x,y=ranks(a),ranks(b)
    bad=[]
    for s in range(1,count):
        p=s
        frontier={}
        while p:
            q=s^p
            key=max(x[p],x[q])
            frontier[key]=max(frontier.get(key,-1),min(y[p],y[q]))
            p=(p-1)&s
        q=s
        while q:
            p=s^q
            if any(k<min(x[p],x[q]) and v>max(y[p],y[q]) for k,v in frontier.items()):
                bad.append(s)
                break
            q=(q-1)&s
    print(a,b,bad)
    assert bad==[count-1]
