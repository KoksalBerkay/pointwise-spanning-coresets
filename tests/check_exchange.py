#!/usr/bin/env python3
"""Exact-rational regression exchange checks. These tests are not Lean proofs."""

from fractions import Fraction as F
from random import Random


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def gram(rows):
    n = len(rows)
    d = len(rows[0])
    return [[sum((p[i] * p[j] for p in rows), F(0)) / n
             for j in range(d)] for i in range(d)]


def det(a):
    a = [row[:] for row in a]
    v = F(1)
    for i in range(len(a)):
        k = next((k for k in range(i, len(a)) if a[k][i]), None)
        if k is None:
            return F(0)
        if k != i:
            a[i], a[k] = a[k], a[i]
            v = -v
        p = a[i][i]
        v *= p
        for j in range(i+1, len(a)):
            q = a[j][i] / p
            for k in range(i+1, len(a)):
                a[j][k] -= q * a[i][k]
    return v


def solve(a, b):
    a = [r[:] + [x] for r, x in zip(a, b)]
    n = len(a)
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        p = a[i][i]
        a[i] = [x / p for x in a[i]]
        for j in range(n):
            if j != i:
                q = a[j][i]
                a[j] = [x - q*y for x, y in zip(a[j], a[i])]
    return [row[-1] for row in a]


def augmented_numerator(x, y):
    return sum((det(gram([u + [v[k]] for u, v in zip(x, y)]))
                for k in range(len(y[0]))), F(0))


def check(seed=20261218, trials=160):
    rng = Random(seed)
    swaps = 0
    singular = 0
    for _ in range(trials):
        r = rng.randrange(1, 5)
        s = r + rng.randrange(1, 5)
        # Force design rank, while retaining opportunities for a singular swap.
        x = [[F(int(i == j)) for j in range(r)] if i < r
             else [F(rng.randrange(-2, 3)) for _ in range(r)]
             for i in range(s)]
        y = [[F(rng.randrange(-2, 3), 4) for _ in range(2)]
             for _ in range(s)]
        p = [F(rng.randrange(-2, 3)) for _ in range(r)]
        t = [F(rng.randrange(-2, 3), 4) for _ in range(2)]
        if rng.randrange(4) == 0:
            p = [F(0)] * r
        M = gram(x)
        delta = det(M)
        assert delta > 0
        coef = [solve(M, [sum((u[j] * v[k] for u, v in zip(x, y)), F(0)) / s
                          for j in range(r)]) for k in range(2)]

        def err(u, v):
            return [z - dot(u, c) for z, c in zip(v, coef)]

        u = [err(a, b) for a, b in zip(x, y)]
        w = err(p, t)
        Q = sum((dot(a, a) for a in u), F(0)) / s
        assert Q * delta == augmented_numerator(x, y)
        Lp = dot(p, solve(M, p))
        Dw = dot(w, w)
        b = F(1, s)
        h = s - r + 1
        exchange_sum = F(0)
        for j in range(s):
            Lj = dot(x[j], solve(M, x[j]))
            g = dot(x[j], solve(M, p))
            old = dot(u[j], u[j])
            nx, ny = x[:], y[:]
            nx[j], ny[j] = p, t
            K = det(gram(nx)) / delta
            if K == 0:
                singular += 1
            lhs = augmented_numerator(nx, ny) / delta - K * Q
            assert (K - 1) / b == Lp - Lj - b * Lp * Lj + b * g*g
            assert lhs / b == (1 - b*Lj)*Dw - (1 + b*Lp)*old + 2*b*g*dot(w, u[j])
            exchange_sum += ((Q / h) * (K - 1) + lhs) / b
            swaps += 1
        assert exchange_sum == (s-r)*Dw - s*Q*(1 + F(r, h))
    assert singular > 0
    print(f"{trials} independent designs; {swaps} exact exchanges ({singular} singular).")


if __name__ == '__main__':
    check()
