"""Earlier hypotheses actually used by the single term argument."""
import verify_all as v
import blocks
if not __debug__:raise RuntimeError("enable assertions")
for k,t,d in [(11,112,0),(12,136,0),(11,113,3)]:
 B,X=blocks.primary(k,t)
 assert X.shape[1]==d
v.existence.run()
for n,j,e in [(8,1,1),(8,2,0)]:
 counts=v.sample(n,j,e)[0][:e+1]
 print(n,j,counts)
 assert counts==[len(v.labels(n,i)) for i in range(e+1)]
for t in [(9,1,3),(9,2,2),(10,1,4),(10,2,2),(11,2,2),(11,3,1),(12,2,3),(12,3,2),(13,3,2)]:v.elementary(*t)
for t in [(2,3,0),(3,2,0),(4,2,0),(4,3,0),(4,3,1,1),(4,3,2,2),(5,2,2),(7,1,3)]:v.joint(*t)
for e,d in enumerate([1,9,27]):
 G=v.gamma(12,e)
 assert G.shape==(d,d) and v.rank(G)==d
for k,a in {4:2,5:7,6:13,7:20,8:29,9:39}.items():
 b={5:7,6:13,7:20,8:29,9:39,10:50}[k+1]
 def gap(n):return (3*n-k)*(b+1-a)-k*(4*n-4)+2*a
 assert gap(5)>=gap(4)>0
v.boundary.test()
v.singlet.run()
print("Earlier tests passed.")

