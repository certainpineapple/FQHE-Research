"""Compute the exact Euclidean Gram matrices of the unbounded allowed columns."""
import gzip,json,sys
from pathlib import Path
from time import perf_counter
import numpy as np
from flint import fmpz_mat
here=Path(__file__).resolve().parent
def location(k,dir=here):
 t={9:72,10:95}[k]
 return dir/f'Y{k}_{t}.npz',dir/f'G{k}_{t}.json.gz'
def read(k,directory=here):
 p,_=location(k,directory)
 with np.load(p,allow_pickle=False)as f:
  labels=f['labels']
  y=f['lo'].astype(object)+f['hi'].astype(object)*(1<<64)
 assert y.shape[0]==len(labels) and y.shape[1]=={9:9,10:246}[k]
 return list(map(tuple,labels.tolist())),y
def gram(k,Y,directory=here):
 t=perf_counter();C=Y.shape[1];G=fmpz_mat(C,C)
 for j in range(0,len(Y),1024):
  Z=fmpz_mat(Y[j:j+1024].tolist())
  G+=Z.transpose()*Z
  if j%4096==0:print(k,'rows',min(j+1024,len(Y)),'time',round(perf_counter()-t,2),flush=True)
 p=location(k,directory)[1]
 assert G.transpose()==G and all(G[j,j]>0 for j in range(C))
 for n in (65521,65519):
  from flint import nmod_mat
  g=nmod_mat([[int(x)%n for x in r]for r in G.tolist()],n)
  if g.rank()==C:break
 else:raise AssertionError('check rank over the rationals')
 s=json.dumps([[int(x)for x in row]for row in G.tolist()],separators=(',',':'))
 if p.exists():
  with gzip.open(p,'rt',encoding='ascii')as f:assert f.read()==s
 else:
  with gzip.open(p,'wt',encoding='ascii')as f:f.write(s)
 print('PASS: Euclidean Gram',k,C,'time',round(perf_counter()-t,2),flush=True)
 return G
def loadgram(k,directory=here):
 with gzip.open(location(k,directory)[1],'rt',encoding='ascii')as f:return fmpz_mat(json.load(f))
if __name__=='__main__':
 for n in map(int,sys.argv[1:]or [9,10]):
  B,Y=read(n);gram(n,Y)
