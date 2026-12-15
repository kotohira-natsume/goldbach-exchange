"""Local, deliberately incomplete prime-power rows. No perfect number asserted."""
from fractions import Fraction
from math import prod, isqrt


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def power_sum(a, length, modulus):
    """a^length and 1+...+a^(length-1) modulo modulus in logarithmic time."""
    if not length:
        return 1, 0
    p, s = power_sum(a, length // 2, modulus)
    p, s = p*p % modulus, s*(1+p) % modulus
    if length % 2:
        p, s = p*a % modulus, (s+p) % modulus
    return p, s


def check(y):
    x = 1831
    base = {3: 6, 7: 2, 19: 2, 53: 1, x: 2, y: x*x-1}
    assert all(prime(p) for p in base)
    assert y > x and y % (x*x) == 1
    assert all((p == 53 and p % 4 == 1 and e % 4 == 1) or e % 2 == 0
               for p, e in base.items())
    fixed = {p: sum(p**i for i in range(e+1)) for p, e in base.items() if p != y}
    assert fixed == {3: 1093, 7: 3*19, 19: 3*127, 53: 2*3**3, x: 3*7**2*19*1201}
    assert all(prime(t) for t in (1093, 127, 1201))
    assert power_sum(y, x*x, x**3)[1] == x*x
    columns = {}
    for t in [2, *base]:
        columns[t] = {}
        for p, exponent in base.items():
            v = 0
            while power_sum(p, exponent+1, t**(v+1))[1] == 0:
                v += 1
            if v:
                columns[t][p] = v
    assert columns == {2: {53: 1}, 3: {7: 1, 19: 1, 53: 3, x: 1}, 7: {x: 2},
                       19: {7: 1, x: 1}, 53: {}, x: {y: 2}, y: {}}
    for t in (2, 3, 7, 19, x):
        assert sum(columns[t].values()) == (1 if t == 2 else base[t])
    assert pow(7, 3, 19) == 1 and 7 % 19 != 1
    assert x % 3 == 1 and 7 % 3 == 1 and 19 % 3 == 1
    upper = prod(Fraction(row, p**base[p]) for p,row in fixed.items()) * Fraction(x+1,x)
    assert upper < 2
    print("Y =", y, "matched columns 2,3,7,19,1831; missing inputs 53,Y; abundancy below",upper)
    return upper


if __name__ == "__main__":
    x = 1831
    for k in (6, 24, 120, 1024):
        while not prime(1+k*x*x):
            k += 2
        check(1+k*x*x)
