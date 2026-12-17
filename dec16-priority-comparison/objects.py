from itertools import combinations, combinations_with_replacement as multisets
import networkx as nx, sympy as s
cells=[(i,j) for i,w in enumerate([4,2,1,1]) for j in range(w)]
A=s.Matrix(8,8,lambda i,j:int(i!=j and any(x==y for x,y in zip(cells[i],cells[j]))))
L=s.diag(*map(sum,A.tolist()))-A
B=L[1:,1:];det=B.det();adj=B.adjugate()
# Effective divisors of fixed degree are equivalent iff the difference of
# their reduced vectors is in the integer column lattice of B.
for deg in (3,4):
 classes={}
 for D in multisets(range(8),deg):
  key=tuple(x%det for x in adj*s.Matrix([D.count(i) for i in range(1,8)]))
  classes.setdefault(key,set()).update(D)
  if D==(0,0,0,5):wit=key
 print(deg,len(classes),sum(len(v)==8 for v in classes.values()))
 if deg==3:assert max(map(len,classes.values()))<8
 else:assert len(classes[wit])==8
def eta(g):
 ds=dict(nx.all_pairs_shortest_path_length(g))
 return sum(sum(ds[x][i]<ds[y][i] for i in g)*sum(ds[x][i]>ds[y][i] for i in g) for x,y in g.edges)-sum(ds[x][y] for x,y in combinations(g,2))
cones=[]
for i in range(2,5):
 for j in range(i,10-i):
  if i+j>8 and (i,j)!=(2,7):continue
  g=nx.disjoint_union(nx.complete_graph(i),nx.complete_graph(j))
  nx.add_path(g,[0,*range(i+j,9),i]);g.add_edges_from((9,k) for k in range(9))
  assert eta(g)==20 and nx.is_biconnected(g) and all(not nx.is_isomorphic(g,t) for t in cones)
  cones.append(g)
  print(i,j,10-i-j,eta(g),nx.to_graph6_bytes(g,header=False).decode().strip())
assert len(cones)==10
# Compare the two independent parameterizations of He Theorem 1(1).
for n in range(10,25):
 for a in range(2,n//2+1):
  b=n-a
  g=nx.cycle_graph(4)
  for v in range(4,a+2):g.add_edges_from((v,u) for u in [0,1,*range(4,v)])
  for v in range(a+2,n):g.add_edges_from((v,u) for u in [1,2,*range(a+2,v)])
  order=[1,0,*range(4,a+2),2,*range(a+2,n),3]
  edges=list(combinations(range(a),2))+list(combinations([0,*range(a,n-1)],2))+[(1,n-1),(a,n-1)]
  assert g.number_of_edges()==len(edges) and all(g.has_edge(order[i],order[j]) for i,j in edges) and eta(g)==2*n
print('All component checks passed')
