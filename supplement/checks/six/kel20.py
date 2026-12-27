from kelvin import *
def pW(e,x=-1,y=0,v=1):
 n=5+e # D6d=11+e A0/4pairs degree d+2-8
 R=[Q(0)]*len(labels(6,e))
 for t in range(1,n+2):
  z=(v+t,v+2*t,v+3*t,x)
  assert y not in z
  R=add(R,value_AC(6,e,'p',(y,)+z),(-1)**(t-1)*comb(n+1,t))
 return R
def ppC(e=3):
 V=[]
 for op,count in [('pp',28),('c',21)]:
  for x in points(4,count):
   V.append(clear(value_AC(6,e,op,x)))
  print(op,len(select(V)[0]),flush=True)
 return V
def test():
 tm=perf_counter()
 V=ppC()
 for X in points(6,3):
  V.append(clear(mult(descent(6,3),Value(X).values(2))))
 print('D',len(select(V)[0]),perf_counter()-tm,flush=True)
 for x in range(1,8):
  V.append(clear(pW(3,-x)))
  print('pW',len(select(V)[0]),perf_counter()-tm,flush=True)
  if len(select(V)[0])==42:break
 for X in points(7,6):
  R=[[Q(0)]*len(labels(6,3)) for j in range(4)]
  for x in X:
   dif=[y-x for y in X if x!=y]
   W=Value([F(1,z)for z in dif]).values(3)
   for j in range(4):
    R[j]=add(R[j],W,prod(dif)**5*x**j)
  V+=[clear(v)for v in R]
  I,J=select(V)
  print('kel20',len(I),perf_counter()-tm,flush=True)
  if len(I)==49:break
 assert len(I)==49
 g=det_poly([[V[i][j]for j in J]for i in I])
 print('deg',g.degree(),perf_counter()-tm,flush=True)
 checkpoly(g)
 print('done',perf_counter()-tm,flush=True)
if __name__=='__main__':
 assert __debug__
 test()
