"""Reproduce Table 1 and validate the finite bounds. Python >=3.9, standard library, no input files."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, sqrt, gcd
import csv
import sys


def states(b, H):
    # Generate masks directly in increasing numerical order.
    out = [((), 0)]
    for j in range(b * H):
        w = 2 * (j // b) + 1
        out += [(s + (j,), e + w) for s, e in out if e + w <= 2 * H]
    return [s for s, e in out]


def det(a):
    if not a:
        return 1
    return sum((-1)**j * v * det([r[:j]+r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]) if v)


def inverse(a):
    n = len(a)
    m = [list(map(Fraction, row + [int(i == j) for j in range(n)]))
         for i, row in enumerate(a)]
    for k in range(n):
        p = next(i for i in range(k, n) if m[i][k])
        m[k], m[p] = m[p], m[k]
        m[k] = [v/m[k][k] for v in m[k]]
        for i in range(n):
            if i != k and m[i][k]:
                m[i] = [x-m[i][k]*y for x, y in zip(m[i], m[k])]
    assert all(x.denominator == 1 for row in m for x in row)
    z = [list(map(int, row[n:])) for row in m]
    assert all(sum(z[i][k]*a[k][j] for k in range(n)) == (i == j)
               for i, j in product(range(n), repeat=2))
    return z


def rank(rows):
    # Exact sparse fraction-free elimination over Q.
    pivots = {}
    for r in rows:
        while r:
            j = min(r)
            if j not in pivots:
                pivots[j] = r
                break
            p = pivots[j]
            g = gcd(r[j], p[j])
            a, c = p[j]//g, r[j]//g
            r = {k: a*r.get(k, 0)-c*p.get(k, 0) for k in r.keys() | p.keys()}
            r = {k: v for k, v in r.items() if v}
    return len(pivots)


def matmul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def compute(b, H, restrict=None):
    X = states(b, H)[1:]
    d = len(X)
    B = states(b, H)[:d]
    T = states(b, 2*H)

    @lru_cache(None)
    def h(s):
        return sum(2*(i//b)+1 for i in s)  # doubled energy

    @lru_cache(None)
    def field(I, src, dst):
        # Energy fixes the power. The first creator acts last, the first
        # annihilator acts first after crossing the remaining fields.
        if not I:
            return int(src == dst)
        j = I[0]
        z = 0
        for k, i in enumerate(dst):
            if i % b == j % b:
                z += (-1)**k * comb(i//b, j//b) * field(
                    I[1:], src, dst[:k]+dst[k+1:])
        for k, i in enumerate(src):
            if i % b == j % b:
                z += (-1)**(len(I)-1+k+j//b) * comb(i//b+j//b, j//b) * field(
                    I[1:], src[:k]+src[k+1:], dst)
        return z

    def pairing(I, J):
        if len(I) != len(J):
            return 0
        sign = (-1)**(comb(len(I), 2)+sum(i//b for i in I))
        return sign * det([[comb(i//b+j//b, i//b) if i % b == j % b else 0
                            for j in J] for i in I])

    C = [[pairing(I, J) for J in X] for I in X]
    inv = inverse(C)
    # Check both exterior Pascal formulas on the full first wire.
    def minor(I, J, signed=False):
        if len(I) != len(J):
            return 0
        return det([[(comb(i//b, j//b) * (-1 if signed and
                     (i//b-j//b) % 2 else 1)) if i % b == j % b else 0
                     for j in J] for i in I])
    P = [[minor(I,J) for J in X] for I in X]
    Q = [[minor(I,J,True) for J in X] for I in X]
    signs = [(-1)**(comb(len(I),2)+sum(i//b for i in I)) for I in X]
    assert matmul(P,Q) == [[int(i==j) for j in range(d)] for i in range(d)]
    assert [[s*x for x in row] for s,row in zip(signs,matmul(P,list(zip(*P))))] == C
    assert [[s*x for s,x in zip(signs,row)] for row in matmul(list(zip(*Q)),Q)] == inv
    if restrict is not None:
        assert 1 < restrict < d
        d = restrict
        B = B[:d]
    U, V = ([{} for _ in range(d*d)] for _ in range(2))
    # Keep both powers. Test the two constraints separately, including
    # external pairs with unequal energy.
    left, right = {}, {}
    for I, a in product(X, B):
        left[I, a] = {t: v for t in T if (v := field(I, t, a))}
        right[I, a] = {t: v for t in T if (v := field(I, a, t))}

    def entry(I, J, a, z):
        L = (h(I)+h(J))//2 - 1
        total = 0
        for t, w in right[J, z].items():
            if t in left[I, a]:
                delta = h(z)+h(J)-h(t)
                assert delta % 2 == 0
                r = delta//2
                if 0 <= r <= L and h(a)-h(t)-h(I) == 2*(r-L-1):
                    total += (-1)**r * comb(L, r) * left[I, a][t] * w
        return total

    for x, a in enumerate(B):
        for y, z in enumerate(B):
            for j, J in enumerate(X[:d]):
                col, rev = {}, {}
                for i, I in enumerate(X):
                    if len(I) != len(J):
                        continue
                    u = entry(I, J, a, z)
                    # Reverse product. Its multiplier index is computed
                    # independently, since the requested powers differ.
                    L = (h(I)+h(J))//2 - 1
                    v = 0
                    for t, w in right[I, z].items():
                        if t in left[J, a]:
                            delta = h(t)-h(z)+h(J)
                            assert delta % 2 == 0
                            r = delta//2
                            if 0 <= r <= L and h(a)-h(t)-h(J) == -2*r:
                                v -= (-1)**(r+len(I))*comb(L, r)*w*left[J, a][t]
                    assert u+v == C[i][j]*(x == y), (I, J, a, z, u, v)
                    if h(a) != h(z):
                        assert u == v == 0
                    if v:
                        rev[i] = v
                    if u:
                        col[i] = u
                for i, row in enumerate(inv[:d]):
                    u = sum(row[k]*w for k, w in col.items())
                    v = sum(row[k]*w for k, w in rev.items())
                    assert u+v == int(i == j and x == y)
                    if u:
                        U[i*d+x][j*d+y] = u
                    if v:
                        V[i*d+y][j*d+x] = v
    A, D = [sum(v*v for row in M for v in row.values()) for M in (U, V)]
    ru, rv = rank(U), rank(V)
    bound = 8*H**3*len(T)
    assert max(ru, rv) <= bound
    # Compare (sqrt(A)+sqrt(D))^2 with (d*K_bound)^2 using integers.
    cap = 2*d*d*2**(34*H)*(len(X)+1)*len(T)
    diff = cap*cap-A-D
    assert diff >= 0 and diff**2 >= 4*A*D
    field.cache_clear()
    h.cache_clear()
    return d, ru, rv, A, D, (sqrt(A)+sqrt(D))/d, d*d, bound


def first_useful(b, limit=1200):
    # Coefficient of x^j counts states of doubled energy j.
    from itertools import accumulate
    counts = [1]+[0]*(4*limit)
    for w in range(1,4*limit+1,2):
        for _ in range(b):
            for i in range(4*limit,w-1,-1):
                counts[i] += counts[i-w]
    cum = list(accumulate(counts))
    for H in range(1,limit+1):
        d = cum[2*H]-1
        if 8*H**3*cum[4*H] < d*d:
            return H,d,8*H**3*cum[4*H]
    raise ValueError("increase limit")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so the identity checks are active.')
    sys.stdout.reconfigure(newline='')
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['species','H','d','rank_U','rank_V','norm_U_squared',
                     'norm_V_squared','K','d_squared','rank_bound'])
    for b,H in [(1,6),(2,1),(2,2),(2,3),(3,1),(3,2),(4,2)]:
        writer.writerow([b,H,*compute(b,H)])
        sys.stdout.flush()
    print('Restricted d=5:', compute(2,2,5), file=sys.stderr)
    for b in range(1,5):
        print('First strict rank bound (b,H,d,bound):',b,*first_useful(b),file=sys.stderr)
