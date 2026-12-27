"""Verify the complete spin ladder of one exact ten-body contact, including the sphere metric.
Uses only the Python standard library. Supply an existing sample64.json.gz to verify its entries.
"""
from contact import *
def main():
 k,m,F,N=10,95,23,12
 J2=k*F-2*m
 c=[comb(F,j)for j in range(F+1)]
 L=raw_row(k,m,1,HERE/'rows64.json')
 d,scale=project(L,k,m,F)
 print('terms',len(d),flush=True)
 assert 0<len(d)<=23601 and J2==40
 norm=norm2(d,k,F)
 if len(sys.argv)>1:
  with gzip.open(sys.argv[1],'rt',encoding='utf8')as f:
   a=json.load(f)
   assert a['k']==k and a['m']==m and a['F']==F and a['N']==N and a['2J']==J2
   assert Fraction(a['Z'])==norm and Fraction(a['scale'])==scale
   assert Fraction(a['contact_prefactor_squared'])*norm==comb(N,k)*(J2+1)
   assert a['rows']==[[*b,v]for b,v in sorted(d.items())]
 # Since d/scale=L E, its inner product with d equals that of L with d.
 ZL=sum(u*d.get(b,0)*prod(c[j]for j in b)for b,u in L.items()if b[-1]<=F)
 assert ZL*scale==norm*factorial(k)
 print('norm bits',norm.numerator.bit_length(), 'raw identity OK',flush=True)
 v=d
 prev={}
 for j in range(J2+1):
  z=norm2(v,k,F)
  assert z==comb(J2,j)*norm
  assert all(sum(b)==m+j for b in v)
  assert transpose_step(v,F,'U')=={b:(J2-j+1)*x for b,x in prev.items()}
  print('level',j,'terms',len(v),'norm ratio',z/norm,flush=True)
  q=transpose_step(v,F,'D')
  assert all(x%(j+1)==0 for x in q.values())
  prev=v;v={b:x//(j+1)for b,x in q.items()}
 assert not v
 print('PASS: all 41 levels, both adjoint ladders and the normalized contact projector',flush=True)
if __name__=='__main__':main()
