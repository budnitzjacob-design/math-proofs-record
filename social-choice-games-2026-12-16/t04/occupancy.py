from itertools import permutations,combinations,product
def test(b,rank):
 return all(rank[i][b[i]]<=rank[i][j] or rank[j][b[j]]<=rank[j][i] for i,j in combinations(range(len(b)),2))
for n in (2,3,4):
 A=range(n);count=0
 for orders in product(*(permutations(set(A)-{i}) for i in A)):
  r=[[ (orders[i]+(i,)).index(j) for j in A] for i in A]
  odd=[]
  for p in permutations(A):
   pred=[p.index(i) for i in A]
   if not test(pred,r) or any(r[i][p[i]]>r[i][pred[i]] for i in A):continue
   odd.append(sum(p[p[p[i]]]==i!=p[i] for i in A)//3)
  assert odd and len(set(odd))==1
  best=n
  for bits in product(range(2),repeat=n*(n-1)//2):
   adj=[{i} for i in A]
   for flag,(i,j) in zip(bits,combinations(A,2)):
    if flag:adj[i].add(j);adj[j].add(i)
   b=[min(adj[i],key=r[i].__getitem__) for i in A]
   if not test(b,r):continue
   count+=1
   asym=sum(b[b[i]]!=i for i in A)
   assert asym>=odd[0]
   if all(len(row)<=3 and (len(row)<3 or all(len(adj[j])==2 for j in row-{i})) for i,row in enumerate(adj)):
    assert asym==sum(len(row)==3 for row in adj)
    best=min(best,asym)
  assert best==odd[0]
 print(n,count,'stable profile and graph pairs passed')
# One empty endpoint leaves an occupied edge on a path of three seats.
b=[1,0]
assert test(b,[[1,0],[0,1]]) and sum(b[b[i]]!=i for i in range(2))==0
print('Vacant endpoint gives zero asymmetric agents on one path')
