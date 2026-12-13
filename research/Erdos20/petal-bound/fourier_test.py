"""Exhaustive checks of the local construction on small finite fields.

Q is the radix. Targets have independent labels in {0,...,Q-1}^m.
Testing all of them includes arbitrary injections of smaller alphabets.
No packages outside the standard library are required.
"""
from itertools import product
from math import isqrt


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def field(D):
    """Choose a prime field with an element of exact order D."""
    p = D + 1
    while not prime(p):
        p += D
    for z in range(2, p):
        if pow(z, D, p) == 1 and all(pow(z, j, p) != 1 for j in range(1, D)):
            return p, z
    raise AssertionError("root missing")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def check(Q, m, c):
    D = c * m * (Q - 1)**2 + 1
    p, root = field(D)
    labels = list(product(range(Q), repeat=m))
    v = {y: (1, *y, dot(y, y)) for y in labels}
    phases = [pow(root, j, p) for j in range(D)]
    inv = pow(D, -1, p)
    tests, phase_failures = 0, 0
    for x in labels:
        u = (-dot(x, x), *(2 * a for a in x), -1)
        assert all(dot(u, v[y]) == -dot(tuple(a-b for a,b in zip(x,y)),
                                          tuple(a-b for a,b in zip(x,y)))
                   for y in labels)
        # Each consistent source applies this same index map. Only one
        # of them also contributes the scalar correction.
        fibres = {}
        for t in product(range(D), repeat=m+2):
            r = tuple((a + t[-1]*b) % D for a,b in zip(t,u))
            assert r[-1] == 0
            amplitude = inv * phases[-c*dot(t,v[x]) % D] % p
            targets = {y: phases[dot(t,v[y]) % D] for y in labels}
            fibres.setdefault(r, []).append((amplitude,targets))
        assert len(fibres) == D**(m+1)
        for group in fibres.values():
            assert len(group) == D
            for ys in product(labels,repeat=c):
                total = uncorrected = 0
                for a, target in group:
                    output = 1
                    for y in ys:
                        output = (output * target[y]) % p
                    total += a * output
                    uncorrected += inv * output
                want = int(all(y == x for y in ys))
                assert total % p == want, (Q,m,c,x,ys,total)
                phase_failures += (uncorrected % p != want)
                tests += 1
    assert phase_failures > 0
    print(f"q={Q} m={m} c={c} modulus={D} field={p} root={root} "
          f"coefficients={tests} mismatches=0 without_phase={phase_failures}")
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    count = sum(check(*case) for case in [(2,1,1),(2,1,2),(2,1,3),
                                           (2,2,2),(2,2,3),(3,1,2),(3,1,3),
                                           (2,3,2)])
    print(f"Total checked = {count}")
