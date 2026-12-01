#!/usr/bin/env python3
"""Exact, dependency-free companion verifier. Python 3.9+; no network access.

The proofs in PAPER.tex establish the infinite statements. This program checks
their polynomial identities, finite witnesses, and stated finite search ranges;
it is not a formal proof checker for the entire manuscript.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import re
import sys
import tracemalloc


class VerificationError(Exception):
    pass


def need(condition, message):
    if not condition:
        raise VerificationError(message)


def rejects(function):
    try:
        function()
    except VerificationError:
        return
    raise VerificationError("negative test unexpectedly accepted")


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def pmul(a, b):
    if not a or not b:
        return ()
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def pdiv_monic(a, b):
    need(bool(b) and b[-1] == 1, "divisor must be monic")
    a = list(trim(a))
    q = [0] * max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        k, x = len(a)-len(b), a[-1]
        q[k] = x
        for i, y in enumerate(b):
            a[k+i] -= x*y
        a = list(trim(a))
    return trim(q), trim(a)


@lru_cache(None)
def cyclotomic(n):
    need(type(n) is int and n >= 1, "bad cyclotomic order")
    p = (-1,) + (0,)*(n-1) + (1,)
    for d in range(1, n):
        if n % d == 0:
            p, r = pdiv_monic(p, cyclotomic(d))
            need(not r, "cyclotomic division is inexact")
    return p


class CircleField:
    """Q[z]/Phi_n(z), z interpreted as exp(2*pi*i/n).

    Coefficient tuples are canonical exact representatives. No approximate
    trigonometry, algebraic-number ordering, or numerical tolerance is used.
    """
    def __init__(self, n):
        self.n = n
        self.modulus = cyclotomic(n)
        self.degree = len(self.modulus)-1
        self.zero = ()
        self.one = (1,)
        self.roots = [self.reduce((0,)*j+(1,)) for j in range(n)]

    def reduce(self, a):
        return pdiv_monic(a, self.modulus)[1]

    def const(self, a):
        return trim((a,))

    def add(self, a, b):
        c = [0]*max(len(a), len(b))
        for i, x in enumerate(a):
            c[i] += x
        for i, x in enumerate(b):
            c[i] += x
        return trim(c)

    def neg(self, a):
        return tuple(-x for x in a)

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def scale(self, a, t):
        return trim(x*t for x in a)

    def mul(self, a, b):
        return self.reduce(pmul(a, b))

    def conj(self, a):
        out = ()
        for i, x in enumerate(a):
            out = self.add(out, self.scale(self.roots[-i % self.n], x))
        return out

    def distance2(self, a, b):
        u = self.sub(a, b)
        return self.mul(u, self.conj(u))

    def determinant2i(self, a, b, c):
        u, v = self.sub(b, a), self.sub(c, a)
        return self.sub(self.mul(self.conj(u), v), self.mul(self.conj(v), u))

    def total(self, xs):
        out = ()
        for x in xs:
            out = self.add(out, x)
        return out

    def product(self, xs):
        out = self.one
        for x in xs:
            out = self.mul(out, x)
        return out

    def polynomial_product(self, factors):
        p = [self.one]
        for f in factors:
            q = [()] * (len(p)+len(f)-1)
            for i, a in enumerate(p):
                for j, b in enumerate(f):
                    q[i+j] = self.add(q[i+j], self.mul(a, b))
            p = q
        return p


def distance_set(K, points):
    return {K.distance2(a, b) for a, b in combinations(points, 2)}


def general_position(K, points):
    need(len(set(points)) == len(points), "duplicate point")
    need(all(K.determinant2i(a,b,c) for a,b,c in combinations(points,3)),
         "collinear triple")


# Sparse Laurent polynomials in two indeterminates (N,t). Negative powers
# occur only in N after substituting a rational expression for t.
def clean(a):
    return {k: v for k, v in a.items() if v}


def add(a,b):
    c = dict(a)
    for k,v in b.items():
        c[k] = c.get(k,0)+v
    return clean(c)


def scale(a,x):
    return clean({k:v*x for k,v in a.items()})


def sub(a,b):
    return add(a,scale(b,-1))


def mul(a,b):
    c = {}
    for (i,j),v in a.items():
        for (k,l),w in b.items():
            key=(i+k,j+l)
            c[key]=c.get(key,0)+v*w
    return clean(c)


def power(a,n):
    out={(0,0):1}
    for _ in range(n):
        out=mul(out,a)
    return out


def symbolic_identities():
    one, N, t, inv = {(0,0):1}, {(1,0):1}, {(0,1):1}, {(-1,0):1}
    # N*t^2+2*t-(N+2)=(t-1)*(N*t+N+2).
    left=sub(add(mul(N,power(t,2)),scale(t,2)),add(N,scale(one,2)))
    right=mul(sub(t,one),add(add(mul(N,t),N),scale(one,2)))
    need(left==right,"first moment factorization")
    # Even regular polygon: t2 denotes |a|^2, not t itself.
    t2=add(one,scale(inv,4))
    even=sub(mul(N,add(power(add(one,t2),2),scale(t2,2))),
             add(scale(N,6),scale(one,16)))
    need(even==add(scale(one,8),scale(inv,16)),"even residual identity")
    # Odd polygon with one vertex removed, second first-moment root.
    bad_t=scale(add(one,scale(inv,2)),-1)
    u=add(one,power(bad_t,2))
    fourth=add(add(mul(N,power(u,2)),scale(mul(bad_t,u),4)),
               scale(mul(sub(N,one),power(bad_t,2)),2))
    odd=sub(fourth,scale(add(N,one),6))
    target=scale(mul(mul(sub(N,scale(one,2)),power(add(N,one),2)),power(inv,3)),8)
    need(odd==target,"odd residual identity")
    rejects(lambda: need(odd==add(target,one),"tampered polynomial"))
    return 3


def circle_checks():
    rows=[]
    for s in range(2,13):
        N=2*s
        for kind in ("even", "deleted_odd"):
            M=N if kind=="even" else N+1
            K=CircleField(M)
            indices=list(range(M)) if kind=="even" else list(range(1,M))
            C=[K.roots[j] for j in indices]
            D=distance_set(K,C)
            need(len(D)==s,"circle distance count")
            need(K.total(D)==K.const(N+2 if kind=="even" else N+1),"chord first moment")
            need(K.total(K.mul(q,q) for q in D)==K.const(3*N+8 if kind=="even" else 3*(N+1)),
                 "chord second moment")
            centroid=K.total(C)
            need(centroid==K.const(0 if kind=="even" else -1),"centroid")
            # Product F(w), then every coefficient of the rigidity identity.
            F=K.polynomial_product([[K.one,K.sub(q,K.const(2)),K.one]
                                    for q in sorted(D)])
            Q=K.polynomial_product([[K.neg(z),K.one] for z in C])
            A=Q[N-1]
            B=K.sub(K.one,F[N-1])
            for j,z in zip(indices,C):
                b=K.neg(z) if kind=="even" else K.one
                need(b==K.add(A,K.mul(B,z)),"affine extra root")
                need(K.mul(b,Q[0])==K.roots[(N+1)*j % M],"constant coefficient")
                lhs=[K.mul(c,K.roots[(N-i)*j % M]) for i,c in enumerate(F)]
                rhs=K.polynomial_product([[K.neg(w),K.one] for w in C if w!=z]
                                         + [[K.neg(b),K.one]])
                need(lhs==rhs,"full rigidity polynomial identity")
            if kind=="even":
                need((K.one in D)==(M%6==0),"center compatibility")
                U=Fraction(N+4,N)
                residual=N*((1+U)**2+2*U)-2*(3*N+8)
                need(residual==8+Fraction(16,N) and residual>0,"even obstruction")
            else:
                need(K.one not in D,"odd center forbidden")
                bad=Fraction(-(N+2),N)
                first=N*(1+bad*bad)+2*bad
                need(first==2*(N+1),"spurious root passes first moment")
                actual=[K.distance2(K.const(bad),z) for z in C]
                need(K.total(actual)==K.const(2*(N+1)),"direct spurious first moment")
                residual=K.sub(K.total(K.mul(q,q) for q in actual),K.const(6*(N+1)))
                expected=Fraction(8*(N-2)*(N+1)**2,N**3)
                need(residual==K.const(expected) and expected>0,"direct odd obstruction")
                need(any(q not in D for q in actual),"spurious point rejected")
                good=[K.distance2(K.one,z) for z in C]
                need(set(good)==D and all(v==2 for v in Counter(good).values()),
                     "missing vertex extension")
            rows.append({"s":s,"type":kind,"circle_points":N})
    return rows


def is_regular_subset(A,M,q):
    if M%q:
        return False
    step=M//q
    return any(A <= {(a+j*step)%M for j in range(q)} for a in range(step))


def cyclic_exhaustion():
    tested=extremal=0
    for M in range(3,17):
        for mask in range(1<<M):
            k=mask.bit_count() if hasattr(int,"bit_count") else bin(mask).count("1")
            if k<4 or k%2:
                continue
            A={i for i in range(M) if mask>>i&1}
            tested+=1
            labels={min((a-b)%M,(b-a)%M) for a,b in combinations(A,2)}
            if len(labels)==k//2:
                extremal+=1
                need(is_regular_subset(A,M,k) or is_regular_subset(A,M,k+1),
                     "cyclic classification failure")
    return tested,extremal


def witness_checks():
    rows=[]
    for M in range(3,26,2):
        K=CircleField(M)
        P=K.roots+[K.zero]
        general_position(K,P)
        D=distance_set(K,P)
        s=(M+1)//2
        need(len(D)==s and K.one in D,"sharp nonconcyclic witness")
        need(K.one not in distance_set(K,K.roots),"radius is a new length")
        need(K.distance2(K.zero,K.roots[0])==K.one,"normalization")
        rows.append({"n":M+1,"distances":s,"circle_points":M})
    # Mandatory boundary: N=2 is not covered by the rigidity theorem.
    need(not is_regular_subset({0,1},8,2) and not is_regular_subset({0,1},8,3),
         "two-point boundary witness")
    K=CircleField(6)
    rejects(lambda: general_position(K,K.roots+[K.zero]))
    K=CircleField(3)
    rejects(lambda: general_position(K,K.roots+[K.roots[0]]))
    need(len(distance_set(K,K.roots))==1,"equilateral boundary")
    need(len(distance_set(K,[]))==0,"empty boundary")
    need(len(distance_set(K,K.roots[:1]))==0,"singleton boundary")
    need(len(distance_set(K,K.roots[:2]))==1,"two-point boundary")
    return rows


def f4mul(a,b):
    out=0
    while b:
        if b&1:
            out ^= a
        b >>= 1
        a <<= 1
        if a&4:
            a ^= 7  # x^2+x+1
    return out


def field_checks():
    for a,b,c in product(range(4),repeat=3):
        need(f4mul(a,b)==f4mul(b,a),"field commutativity")
        need(f4mul(f4mul(a,b),c)==f4mul(a,f4mul(b,c)),"field associativity")
        need(f4mul(a,b^c)==(f4mul(a,b)^f4mul(a,c)),"field distributivity")
    for a in range(1,4):
        need(sum(f4mul(a,b)==1 for b in range(1,4))==1,"field inverse")


def normalize(v):
    a=next(x for x in v if x)
    inv=next(b for b in range(1,4) if f4mul(a,b)==1)
    return tuple(f4mul(inv,x) for x in v)


def validate_colors(colors,d):
    n=len(colors)
    need(all(len(row)==n for row in colors),"matrix dimensions")
    for a in range(n):
        need(colors[a][a]==-1,"diagonal color")
        need(Counter(colors[a][b] for b in range(n) if a!=b)==Counter({j:3 for j in range(d)}),
             "distance-class multiplicities")
        for b in range(a):
            need(colors[a][b]==colors[b][a],"matrix symmetry")
            need(sum(colors[a][p]==colors[b][p] for p in range(n) if p not in (a,b))==2,
                 "base has exactly two apices")
    # Rational length numerator d+2+j, common denominator d+1.
    for a,b,c in combinations(range(n),3):
        x,y,z=(d+2+colors[a][b],d+2+colors[a][c],d+2+colors[b][c])
        need(x+y>z and y+z>x and z+x>y,"strict triangle inequality")


def metric_models():
    field_checks()
    rows=[]
    for k in range(1,4):
        V=list(product(range(4),repeat=k))
        slopes=sorted({normalize(v) for v in V if any(v)})
        d=len(slopes)
        ids={s:i for i,s in enumerate(slopes)}
        colors=[[-1 if a==b else ids[normalize(tuple(x^y for x,y in zip(a,b))) ]
                 for b in V] for a in V]
        validate_colors(colors,d)
        n=len(V)
        need(d==(n-1)//3,"slope count")
        edges=Counter(colors[a][b] for a,b in combinations(range(n),2))
        need(set(edges.values())=={3*n//2},"each length multiplicity")
        T=n*d*3
        need(T==n*(n-1),"saturated isosceles count")
        bad=[r[:] for r in colors]
        bad[0][1]=bad[1][0]=-1
        rejects(lambda: validate_colors(bad,d))
        rows.append({"dimension":k,"points":n,"distances":d,"apices_per_base":2,
                     "edges_per_length":3*n//2})
    # det(2I + off-diagonal 1) = 4, hence det Gram = ell^6/2.
    G=[[2 if i==j else 1 for j in range(3)] for i in range(3)]
    det=(G[0][0]*(G[1][1]*G[2][2]-G[1][2]*G[2][1])
         -G[0][1]*(G[1][0]*G[2][2]-G[1][2]*G[2][0])
         +G[0][2]*(G[1][0]*G[2][1]-G[1][1]*G[2][0]))
    need(det==4 and Fraction(det,8)==Fraction(1,2),"rank obstruction")
    return rows


def compositions(m,d):
    if d==1:
        yield (m,)
    else:
        for a in range(m+1):
            for tail in compositions(m-a,d-1):
                yield (a,)+tail


def balancing_checks():
    cases=0
    for m in range(13):
        for d in range(1,6):
            q,r=divmod(m,d)
            formula=d*q*(q-1)//2+r*q
            actual=min(sum(x*(x-1)//2 for x in v) for v in compositions(m,d))
            need(actual==formula,"integer convex balancing")
            cases+=1
    return cases


def check_certificate(actual, supplied):
    # Canonical JSON distinguishes integers from booleans and floating values.
    a=json.dumps(actual,sort_keys=True,separators=(",",":"))
    b=json.dumps(supplied,sort_keys=True,separators=(",",":"))
    need(a==b,"certificate differs from independently computed results")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the recomputed CERTIFICATE.json")
    parser.add_argument("--math-only", action="store_true", help="run without CERTIFICATE.json check")
    args = parser.parse_args()
    tracemalloc.start()
    report = {"symbolic_identities": symbolic_identities()}
    report["circle_cases"] = circle_checks()
    a, b = cyclic_exhaustion()
    report.update(cyclic_subsets=a, extremal_cyclic_subsets=b)
    report["sharp_witnesses"] = witness_checks()
    report["metric_models"] = metric_models()
    report["balancing_cases"] = balancing_checks()
    check_certificate(report, json.loads(json.dumps(report)))
    bad = dict(report, cyclic_subsets=report["cyclic_subsets"] + 1)
    rejects(lambda: check_certificate(report, bad))
    rejects(lambda: check_certificate({"count": 1}, {"count": True}))
    rejects(lambda: check_certificate({"count": 1}, {"count": 1.0}))
    root = Path(__file__).resolve().parent
    certificate = root / "CERTIFICATE.json"
    if args.write:
        certificate.write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    if not args.math_only:
        need(certificate.is_file(), "run --write once to create CERTIFICATE.json")
        check_certificate(report, json.loads(certificate.read_text(encoding="utf-8").replace("\r\n", "\n")))
    _, peak = tracemalloc.get_traced_memory()
    need(peak < 128 * 1024 * 1024, "Python allocation ceiling exceeded")
    print("PASS: exact identities, witnesses, finite searches, and negative tests")
    print("Symbolic identities:", report["symbolic_identities"])
    print("Circle configurations:", len(report["circle_cases"]))
    print("Cyclic subsets inspected:", a)
    print("Extremal cyclic subsets:", b)
    print("Sharp witnesses:", len(report["sharp_witnesses"]))
    print("Metric models:", len(report["metric_models"]))
    print("Balancing cases:", report["balancing_cases"])
    print("Python traced allocation peak: below 128 MiB")
    print("Scope: finite checks support the written proofs; the full conjecture remains open.")


if __name__ == "__main__":
    try:
        main()
    except (VerificationError, OSError, ValueError, KeyError) as exc:
        print("FAIL:", exc, file=sys.stderr)
        sys.exit(1)
