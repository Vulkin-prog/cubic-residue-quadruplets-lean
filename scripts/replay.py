#!/usr/bin/env python3
"""Independent exact replay using only the archived data and Python integers."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path
import sys
import zipfile


@lru_cache(None)
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def rat(a):
    return Fraction(a['numerator'],a['denominator'])


def field(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p


def check(c):
    p,a,b=c['p'],c['a'],c['b']
    n,r=c['group_order'],c['point_order']
    assert prime(p) and p>3 and (4*a**3+27*b*b)%p
    x,y=Q=tuple(c['point'])
    assert (x**3+a*x+b-y*y)%p==0
    factors=c['factorization']
    assert prod(l**e for l,e in factors)==r
    assert all(prime(l) and e>0 for l,e in factors)
    assert r>2*isqrt(4*p) and n%r==0 and abs(n-p-1)<=isqrt(4*p)
    assert c['trace']==p+1-n

    def add(X,Y):
        if X is None:
            return Y
        if Y is None:
            return X
        x,y=X
        u,v=Y
        if x==u and (y+v)%p==0:
            return None
        if x==u:
            assert y==v
            slope=(3*x*x+a)*pow(2*y,-1,p)%p
        else:
            slope=(y-v)*pow(x-u,-1,p)%p
        t=(slope*slope-x-u)%p
        return (t,(slope*(x-t)-y)%p)

    def mul(k):
        x=None
        for bit in bin(k)[2:]:
            x=add(x,x)
            if bit=='1':
                x=add(x,Q)
        return x

    assert mul(r) is None
    assert all(mul(r//l) is not None for l,e in factors)
    if 'parameter' in c:
        u=field(rat(c['parameter']),p)
        assert not (6*u+15+a)%p and not (u*u+14*u+22-b)%p
    return c['trace']


def count(p):
    w=[pow(x,(p-1)//3,p) for x in range(1,p)]
    return sum(a==b==c==d for a,b,c,d in zip(w,w[1:],w[2:],w[3:]))


def test_row(r):
    p=r['p']
    a,b,c=r['E_traces']
    u,v,w=r['CM_traces']
    h2=pow(2,(p-1)//3,p)==1
    h3=pow(3,(p-1)//3,p)==1
    assert h3==r['cube3']
    assert (u==v==w if h3 else u+v+w==0)
    n=27*r['A4']-p+26+18*h2+18*(h2 and h3)
    assert n==r['corrected_numerator']==-2*(u+v+a+b)-(2 if h3 else -1)*c


def short_rows(f):
    curves=[(-99,414),(-21,37),(-2835,58158),(0,-27),(0,-243),(0,-2187)]
    ps=[p for p in range(7,3000,6) if prime(p)]
    assert len(ps)==207 and ps==[r['p'] for r in f['small_cases']]
    for p,r in zip(ps,f['small_cases']):
        L=[-1]*p
        for i in range(1,p):
            L[i*i%p]=1
        L[0]=0
        traces=[-sum(L[(x**3+a*x+b)%p] for x in range(p)) for a,b in curves]
        assert traces==r['E_traces']+r['CM_traces']
        assert count(p)==r['A4']
        test_row(r)
    return dict(primes=len(ps),traces=len(ps)*6,direct=len(ps))


def packet(row):
    k,p=row['k'],row['p']
    weights=defaultdict(int)
    holes=0
    sites=range(k+1)
    w={x:pow(x,(p-1)//3,p) for x in range(-k,k+1)}
    for support in combinations(sites,4):
        coeff=-1 if 0 in support else 2
        a,i,j,l=support
        for b,c,d in [(i,j,l),(j,i,l),(l,i,j)]:
            A=abs(Fraction(4*(a*b+c*d)-2*(a+b)*(c+d),(a-b)*(c-d)))
            weights[A]+=coeff*(2 if w[a-b]==w[c-d] else -1)
            for r in sites:
                if r not in support:
                    holes+=coeff*(2 if (w[a-r]*w[b-r]-w[c-r]*w[d-r])%p==0 else -1)
    assert len(weights)==row['rational_parameters']
    assert holes==row['holes_numerator']
    C=3*(2*comb(k,4)-comb(k,3))
    assert C==row['pair_coefficient_sum']
    T=0
    for c in row['trace_certificates']:
        assert c['p']==p and weights.pop(rat(c['parameter']))==c['weight']!=0
        T+=c['weight']*check(c)
    assert all(v==0 for v in weights.values())
    assert T==row['elliptic_packet']
    assert Fraction(-(2*C+T+holes),3**k)==rat(row['fourth_sector'])
    return dict(p=p,k=k,traces=len(row['trace_certificates']),holes=holes,packet=T,
                contribution=str(rat(row['fourth_sector'])))


def main(src):
    inputs=json.loads(Path('docs/source.json').read_text())
    sha=sha256(src.read_bytes()).hexdigest()
    assert sha==next(x['sha256'] for x in inputs['files'] if x['filename']==src.name)
    z=zipfile.ZipFile(src)

    def read(name):
        key,=[x for x in z.namelist() if x.endswith('/'+name+'.json')]
        return json.loads(z.read(key))
    rows=read('CERTIFICATS_FINIS')
    small=short_rows(rows)
    big=[]
    first=read('A4_CUBIQUE')['cases']
    cm=read('CERTIFICATS_CM')['cases']
    for r,e,m in zip(rows['large_cases'],first,cm,strict=True):
        p=r['p']
        assert p==e['p']==m['p']
        certs=e['elliptic_certificates']+m['CM_certificates']
        assert all(c['p']==p for c in certs)
        assert [check(c) for c in certs]==r['E_traces']+r['CM_traces']
        assert [rat(c['parameter']) for c in certs[:3]]==[14,1,Fraction(10,3)]
        assert [(c['a'],c['b']) for c in certs[3:]]==[(0,k%p) for k in (-27,-243,-2187)]
        test_row(r)
        if p==1000033:
            assert count(p)==r['A4']
        big.append(dict(p=p,count=r['A4'],certificates=len(certs),direct=p==1000033))
    packets=[packet(row) for row in read('CERTIFICATS_ELLIPTIQUES')['cases']]
    return dict(sha256=sha,small=small,illustrations=big,packets=packets,
                checked_orders=sum(r['traces'] for r in packets)+sum(r['certificates'] for r in big))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    print(json.dumps(main(Path(sys.argv[1])),indent=2))
