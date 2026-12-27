"""Read-only consistency checks on existing certificates. Python standard library.
This does not regenerate the local contact matrices, see 复算说明.md for those."""
from pathlib import Path
from math import comb
from collections import Counter
from fractions import Fraction
import json,re
base=Path(__file__).resolve().parent
def get(name):
    return json.loads((base/'cert'/(name+'.json')).read_text(encoding='utf8'))
def dim(u):
    return sum((2*j+1)*v for j,v in u.items())
def shifted(poly,n):
    return [sum(comb(i,j)*int(w)*n**(i-j) for i,w in enumerate(poly) if i>=j) for j in range(len(poly))]
def one_sign(poly,n,sign=1):
    q=shifted(poly,n)
    assert min(sign*j for j in q)>0
def vcheck():
    for n in range(12,30):
        z=get('stencil_'+str(n))
        assert z['prime']==251 and z['n']==n
        assert z['free']==z['columns_kept']+z['n_delta']-z['rank_three']-z['additional_rows_rank']
        assert z['free']-z['angular_additional']==z['rank_explicit']-z['angular_rank_bound']
        z=get('cap_mid_'+str(n))
        assert z['n']==n and z['p']==251
        assert z['work']+z['delta']-z['T3']-z['T4']==z['free']==12
    assert get('orbit_10_3_j3')['determinant']==[44100,-17220,2521,-164,4]
    one_sign(get('orbit_8_5_j5')['determinant'],10)
    one_sign(get('angle2')['den'],12)
    z=get('cap_ang')
    assert [len(t)-1 for t in z['minors']]==[34,38,44,45,69]
    for i,d in enumerate(z['minors']):one_sign(d,12,1 if i else -1)
    U,V=z['ratio']
    one_sign(U,12);one_sign(V,12);one_sign([5*v-u for u,v in zip(U,V)],12)
    assert Fraction(65,46)**7>5
    one_sign(get('cap_tail')['det'],12)
    for k,b,c in zip(range(3,7),[1,3,5,8],[0,0,1,8]):
        z=get('top_zero_'+str(k))
        assert z['b']==b and z['J_values']==list(range(11,12+b)) and z['low_j2']==c
    assert get('local')['one'][-1]==[1,1,0]
    print('OK: stencil and cap ranks n=12..29, polynomial signs, top contact bounds.')
    for f,r in [('4_0',3),('4_2',5),('5_1',5),('5_2',3),('6_0',3),('6_1',2),('6_2',6),('7_1',5)]:
        z=get('small_'+f);assert z['dim_Z1']==r
    for f,r in [('6_0',3),('7_1',5)]:
        z=get('literal_'+f)
        assert z['W_plus_Z1']==z['W']==z['Z1']==r
    for f in ['9_1','10_0','10_2']:
        z=get('upper_'+f);assert z['rank_paired_on_T_kernel_Q']+1==z['dim_A']
    for f in ['south_4_0_2','south_5_1_3','south_5_2_3','sub_6_0_4_1_3','sub_6_1_3_1_3','sub_6_2_3_1_3']:
        z=get(f)
        assert z['rT_Q_checked'] and z.get('trial',z.get('duo'))==z['target']
    for n,L,cut,k in [(4,0,4,2),(4,2,6,3),(5,1,6,2),(6,0,5,3),(6,2,5,2),(7,1,5,3),(7,3,4,2),(8,0,5,5),(8,2,3,3),(8,4,3,3),(9,3,4,4),(9,5,4,4),(10,4,5,5),(11,5,7,7)]:
        z=get(f'caps_{n}_{L}_{cut}_6')
        assert min(int(t) for t,row in z['ranks_Q'].items() if row[-1]==z['target'])==k
    A=get('caps_10_6_5_6')['ranks_Q']['5']
    assert A[0]-A[1]==227-23
    for n,k,num in ((10,5,227),(11,6,267)):
        z=get(f'top_small_{n}_{k}')
        assert z['boundary']==[[23,23],[24,24],[24,25]]
        assert z['nlow']+11==num
    assert z['ranks'][-1][-2:]==[12,12] and z['G']==24
    print('OK: exceptional single/cutoff ranks and n=4..6 double constructions.')
    expected=[(3,3,3,3),(11,11,11,11),(28,28,28,28),(45,54,59,60),(66,89,89,100),(91,132,133,144),(120,183,186,189),(153,233,248,248),(190,298,316,319),(231,371,393,399),(276,452,478,488),(325,541,558,586)]
    print('n N C K2 Z1 Z graded1 residual')
    for n,counts in enumerate(expected,1):
        if n<3:
            C=Counter(dict(enumerate(get('first_sizes')['ordinary'][str(n)][1])))
        else:
            C=Counter(range(n,-1,-2))+Counter(range(n-2,-1,-2))+Counter(range(1,n+1))
            assert dim(C)==comb(2*n+2,2)
        A=C+Counter(range(2,n-1))+Counter(range(1,n-2))
        W=A+Counter(range(n-4,-1,-2))
        E=Counter({4:[0,2],5:[1,1,2],6:[0,0,0,1,2],7:[1]}.get(n,[]))
        Z=W+E
        B=A+(Counter([n-4]) if 4<=n<=7 else Counter())
        if n<=3:Z1=W
        elif n==4:Z1=W+Counter([2])
        elif n<=8:Z1=W
        else:Z1=A+Counter([n-4,n-6] if n<12 else [n-4])
        assert tuple(map(dim,[C,B,Z1,Z]))==counts
        if n>=8:assert dim(Z)==(9*n*n-11*n+8)//2
        if n>=12:assert dim(Z1)==4*n*n-n-6 and dim(Z-Z1)==comb(n-4,2)
        print(n,2*n,*counts,dim(Z1-C),dim(Z-Z1))
    for path in base.glob('*.md'):
        s=path.read_text(encoding='utf8')
        assert '\ufffd' not in s and s.count('\\[')==s.count('\\]') and s.count('\\(')==s.count('\\)'),path
        for link in re.findall(r'\]\(([^)]+\.md)\)',s):
            if not (':' in link or '#' in link):assert (base/link).is_file(),link
    print('OK: weighted character sums, displayed equations, local Markdown links.')
if __name__=='__main__':vcheck()
