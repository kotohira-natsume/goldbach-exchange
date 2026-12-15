"""Integer examples for the limits of local information. No perfect n is claimed."""
from math import isqrt, prod

def F(p):
    return p*p+p+1

def valuation(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v

for kind, triples in [
    ("C", [(7, 19, 10993), (13, 61, 10993)]),
    ("D", [(7, 19, 163), (13, 61, 379)]),
]:
    primes = {p for triple in triples for p in triple}
    assert all(p % 6 == 1 and p > 1 and all(p % d for d in range(2, isqrt(p)+1)) for p in primes)
    n = prod(p*p for p in primes)
    assert prod(map(F, primes)) != 2*n and n % 3
    for p,q,x in triples:
        col = {y:valuation(F(y), q) for y in primes if F(y) % q == 0}
        assert p < q and 2*q < x and col == {p:1, x:1}
        if kind == "C":
            assert q*q <= x
        print(kind, "q =", q, "incoming contributions", sorted(col.items()))
    if kind == "C":
        assert triples[0][2] == triples[1][2]
    else:
        assert set(triples[0]).isdisjoint(triples[1])
    print("All displayed columns exact. The full support omits 3, n is not perfect.")
