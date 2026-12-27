"""Modular certificates for the size-independent h=2 and h=3 projection proof.

All calculations are deterministic. The C++20 executable is built in a
private temporary folder and never reads any input data. This program
also recomputes selected values directly from permutation sums.
"""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import os, shutil, subprocess
from charge_checks import row_reduce, p
from ideal_checks import derivative_table, parity
if not __debug__: raise RuntimeError('Run with assertions enabled.')
root=Path(__file__).resolve().parent


def rotation_span(b,h):
    V=[(a,r) for a in range(b) for r in range(3)]
    basis=defaultdict(list)
    for I in combinations(V,h): basis[sum(a-r for a,r in I)].append(I)
    W=defaultdict(dict)
    initial=0
    for d in reversed(sorted(basis)):
        for I in basis[d]:
            if min(a-r for a,r in I)>=1:
                row_reduce(W[d],{I:1})
                initial+=1
        # Apply the spin generator that lowers the displacement of a row by one.
        for u in W[d].values():
            x=defaultdict(int)
            for I,z in u.items():
                for j,(a,r) in enumerate(I):
                    for c,v in [(a,(a-1,r)),(r-2,(a,r+1))]:
                        if c and v not in I:
                            J=I[:j]+I[j+1:]
                            x[tuple(sorted(J+(v,)))]+=z*c*(-1)**(j+sum(w<v for w in J))
            row_reduce(W[d-1],x)
    sizes=[len(W[d]) for d in sorted(basis)]
    assert sizes==[len(basis[d]) for d in sorted(basis)]
    assert initial==comb(3*b-6,h) and sum(sizes)==comb(3*b,h)
    print('rotation span b,h,initial,full',b,h,initial,sum(sizes),sizes,flush=True)


def compare_reference(lines):
    z=(3,5,9,12,18,23)
    T=derivative_table(z)
    pools={'north':[(-2,2),(-1,1),(-1,2)]+list(product(range(2),range(3))),
           'bulk':list(product(range(3),range(3))),
           'physical':[(a-r,r) for a in range(3) for r in range(3)]}
    seen=set()
    for line in lines:
        if not line.startswith('reference '): continue
        _,name,*data=line.split()
        seen.add(name)
        assert len(data)==9
        for sample in data:
            mask,y=map(int,sample.split('='))
            J=[t for t in range(9) if (mask>>t)&1]
            assert len(J)==6
            # Direct determinant using the analytic Taylor weights of the individual rows.
            def weights(row):
                d,r=row
                if name!='physical': return [(d+r,r,1)]
                F=10
                c=[prod(j+d+u for u in range(1,r+1)) *
                   prod(F-j-d+u for u in range(1,3-r)) for j in (0,1,2)]
                values=[c[0],c[1]-c[0],(c[2]-2*c[1]+c[0])//2]
                return [(d+l,l,x) for l,x in enumerate(values) if x]
            factors=[weights(pools[name][i]) for i in J]
            total=0
            for sequence in permutations(range(6)):
                sign=parity(sequence)
                for word in product(*(factors[j] for j in sequence)):
                    total+=sign*T[tuple(r for _,r,v in word)]*prod(v*u**a for u,(a,r,v) in zip(z,word))
            assert total%p==y,(name,mask,total%p,y)
    assert seen==set(pools)
    print('27 rank-evaluator entries also checked by direct permutation sums',flush=True)


def build(folder):
    src='block_ranks.cpp'
    shutil.copyfile(root/src,folder/src)
    name='finite-rank.exe' if os.name=='nt' else 'finite-rank'
    exe=folder/name
    comp=shutil.which('g++') or shutil.which('clang++')
    if comp:
        subprocess.run([comp,'-std=c++20','-O2',src,'-o',name],cwd=folder,check=True)
    elif os.name=='nt':
        cl=['cl','/std:c++20','/nologo','/EHsc','/O2',src,'/Fe:'+name]
        if shutil.which('cl'):
            subprocess.run(cl,cwd=folder,check=True)
        else:
            vs=Path(os.environ['ProgramFiles(x86)'])/'Microsoft Visual Studio'/'Installer'/'vswhere.exe'
            path=subprocess.check_output([str(vs),'-latest','-products','*','-requires',
                 'Microsoft.VisualStudio.Component.VC.Tools.x86.x64','-property','installationPath',
                 '-utf8']).decode('utf-8-sig').strip()
            bat=Path(path)/'VC'/'Auxiliary'/'Build'/'vcvars64.bat'
            if not bat.is_file(): raise FileNotFoundError('Visual Studio C++ build tools missing')
            (folder/'compile.cmd').write_text('@echo off\ncall "'+str(bat)+'" >nul\nif errorlevel 1 exit /b 1\n'+' '.join(cl)+'\n',encoding='mbcs')
            subprocess.run(['cmd.exe','/d','/c','compile.cmd'],cwd=folder,check=True)
    else:
        raise FileNotFoundError('A C++20 compiler is required')
    return exe


def run():
    rotation_span(5,2)
    rotation_span(6,3)
    with TemporaryDirectory(prefix='verify-block-',dir=root,ignore_cleanup_errors=True) as d:
        folder=Path(d).resolve()
        assert folder.parent==root
        exe=build(folder)
        out=[]
        with subprocess.Popen([str(exe)],cwd=folder,stdout=subprocess.PIPE,text=True) as process:
            for line in process.stdout:
                print(line.rstrip(),flush=True)
                out.append(line)
            assert process.wait()==0
        assert out[-1].strip()=='All fixed block certificates passed.'
        compare_reference(out)


if __name__=='__main__': run()
