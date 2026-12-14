#!/usr/bin/env python3
"""Exhaustive elementary checks of the cubic change of variables, for small primes.
All cubic character calculations use pairs of integer coefficients in Z[ω].
"""
from collections import Counter
import json
from math import isqrt


def run(p):
    # Choose the first nontrivial value of the cubic power label as ω.
    p3=(p-1)//3
    r=next(pow(x,p3,p) for x in range(2,p) if pow(x,p3,p)!=1)
    chi={0:(0,0),1:(1,0),r:(0,1),r*r%p:(-1,-1)}
    C=[chi[pow(x,p3,p)] for x in range(p)]
    sq={x*x%p for x in range(p)}
    L=[(1 if x in sq else -1) if x else 0 for x in range(p)]
    P=[(x**3-3*x)%p for x in range(p)]
    q=[(x+pow(x,p-2,p))%p for x in range(p)]
    ns=[x for x in range(p) if (x*x-4)%p not in sq]
    assert sorted(P[x] for x in ns)==ns
    n=Counter(P)
    fibres=[[1,0] for _ in range(p)]
    for x in range(1,p):
        for j in range(2):
            fibres[q[x]][j]+=C[x][j]
    assert all(fibres[t]==[n[t],0] for t in range(p))
    traces=[]
    for a in range(p):
        if a in (2,p-2):
            traces.append(None)
            continue
        b=[sum(C[x][j]*L[(x*x+a*x+1)%p] for x in range(p)) for j in range(2)]
        e=sum(L[(x**3-(6*a+15)*x+(a*a+14*a+22))%p] for x in range(p))
        quart=sum(L[((u+2)*(P[u]+a))%p] for u in range(p))
        assert b==[e,0] and quart+1==e
        traces.append(-e)
    assert all(traces[a]==traces[-a] for a in range(p))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable Python assertions')
    primes=[q for q in range(7,502,6) if all(q%j for j in range(2,isqrt(q)+1))]
    for q in primes:
        run(q)
    print(json.dumps(dict(primes=primes,parameter_tests=sum(q-2 for q in primes),
                          fibres=sum(primes)),indent=2))
