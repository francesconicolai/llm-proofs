"""Exact rational verification for Cousin, Deleplace, and Misko (2022) / Joint Rates."""

from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

ZERO = Q(0)
F = Q(4, 100)

EDGES = [
    (3, 4), (3, 5), (1, 5), (2, 7),
    (1, 4), (2, 6),
    (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7),
]
MID = [22, 22, 22, 22, 2, 2, 12, 12, 12, 12, 12, 12]
REPAIRED = [21, 21, 21, 21, 3, 3, 13, 13, 13, 13, 13, 13]

# Exact cut certificates from Section 11 (weights in bp).
CERTIFICATES = {
    "Repair": [
        ({3}, Q(1)), ({5}, Q(4)), ({2, 3}, Q(3)), ({3, 7}, Q(4)), ({5, 7}, Q(5, 2)),
        ({2, 3, 6}, Q(4)), ({2, 5, 6}, Q(5, 2)), ({3, 5, 7}, Q(5, 2)),
        ({2, 3, 5, 6}, Q(5, 2)), ({2, 3, 5, 6, 7}, Q(4)), ({2, 3, 4, 5, 6, 7}, Q(3)),
    ],
    "Omit 34": [
        ({3, 7}, Q(1)), ({5, 7}, Q(9)), ({2, 5, 6}, Q(10)), ({2, 5, 7}, Q(1)),
        ({4, 5, 7}, Q(1)), ({2, 4, 6, 7}, Q(1)), ({3, 5, 6, 7}, Q(1)),
    ],
    "Omit 35": [
        ({3}, Q(1)), ({3, 5, 7}, Q(10)), ({2, 3, 5, 6}, Q(10)), ({2, 3, 6, 7}, Q(1)),
        ({2, 5, 6, 7}, Q(1)), ({3, 4, 6, 7}, Q(1)), ({3, 4, 5, 6, 7}, Q(1)),
    ],
    "Omit 15": [
        ({5}, Q(1)), ({2, 3}, Q(1)), ({3, 7}, Q(9)), ({5, 7}, Q(1)), ({2, 3, 6}, Q(9)),
        ({2, 5, 6}, Q(1)), ({3, 5, 6}, Q(1)), ({3, 5, 7}, Q(1)),
        ({2, 3, 5, 6, 7}, Q(1)), ({2, 3, 4, 5, 6, 7}, Q(2)),
    ],
    "Omit 27": [
        ({2}, Q(1)), ({3}, Q(10)), ({5}, Q(10)), ({7}, Q(1)), ({2, 4}, Q(1)),
        ({2, 5, 6}, Q(1)), ({3, 5, 7}, Q(1)), ({4, 5, 7}, Q(1)), ({2, 3, 5, 6, 7}, Q(9)),
    ],
    "Omit 14": [
        ({5}, Q(2)), ({3, 7}, Q(9)), ({4, 7}, Q(1)), ({5, 7}, Q(1)), ({4, 5, 7}, Q(8)),
        ({3, 4, 5, 7}, Q(1)), ({3, 5, 6, 7}, Q(2)), ({2, 4, 5, 6, 7}, Q(2)),
        ({2, 3, 4, 5, 6, 7}, Q(6)),
    ],
    "Omit 26": [
        ({3}, Q(9)), ({2, 5}, Q(9)), ({3, 6}, Q(1)), ({5, 7}, Q(1)), ({2, 3, 7}, Q(2)),
        ({2, 3, 5, 6}, Q(1)), ({3, 4, 5, 7}, Q(1)), ({3, 5, 6, 7}, Q(9)),
        ({3, 4, 5, 6, 7}, Q(1)),
    ],
    "Omit 36": [
        ({3}, Q(4)), ({5}, Q(2)), ({2, 3}, Q(2)), ({3, 7}, Q(2)), ({2, 3, 6}, Q(2)),
        ({2, 5, 6}, Q(7)), ({3, 5, 7}, Q(8)), ({2, 3, 5, 6}, Q(1)),
        ({2, 5, 6, 7}, Q(1)), ({2, 3, 5, 6, 7}, Q(1)), ({2, 4, 5, 6, 7}, Q(2)),
    ],
    "Omit 37": [
        ({3}, Q(11)), ({5}, Q(2)), ({7}, Q(2)), ({2, 6}, Q(1)), ({5, 7}, Q(8)),
        ({2, 3, 6}, Q(1)), ({2, 3, 5, 6}, Q(8)), ({3, 5, 6, 7}, Q(2)),
        ({2, 3, 4, 5, 6, 7}, Q(2)),
    ],
    "Omit 46": [
        ({3}, Q(2)), ({2, 5}, Q(2)), ({2, 6}, Q(1)), ({3, 7}, Q(2)), ({5, 7}, Q(1)),
        ({2, 3, 6}, Q(6)), ({2, 5, 6}, Q(7)), ({4, 5, 7}, Q(2)),
        ({2, 3, 5, 6}, Q(1)), ({2, 3, 5, 6, 7}, Q(9)),
    ],
    "Omit 47": [
        ({2, 6}, Q(1)), ({3, 7}, Q(11)), ({5, 7}, Q(8)), ({2, 5, 7}, Q(2)),
        ({2, 3, 4, 6}, Q(1)), ({2, 3, 4, 5, 6}, Q(1)), ({2, 3, 5, 6, 7}, Q(11)),
    ],
    "Omit 56": [
        ({5}, Q(9)), ({7}, Q(1)), ({5, 6}, Q(1)), ({2, 3, 6}, Q(9)),
        ({2, 3, 7}, Q(1)), ({3, 5, 7}, Q(10)), ({4, 5, 7}, Q(2)),
    ],
    "Omit 57": [
        ({5}, Q(11)), ({2, 3}, Q(1)), ({3, 7}, Q(10)), ({4, 7}, Q(1)), ({2, 6, 7}, Q(1)),
        ({2, 3, 5, 6}, Q(9)), ({3, 5, 6, 7}, Q(1)), ({2, 3, 4, 5, 6, 7}, Q(1)),
    ],
}


def verify_two_payer() -> None:
    f = [(Q(35, 1000), Q(1, 2)), (Q(45, 1000), Q(1, 2))]
    g = [(Q(0), Q(29, 30)), (Q(6, 5), Q(1, 30))]
    call = lambda law, k: sum(w * max(ZERO, x - k) for x, w in law)
    assert call(f, ZERO) == F and call(g, ZERO) == F
    x = call(f, F) / (1 + F) ** 2
    z = call(f, 1 + F) / (1 + F) ** 2 + call(g, 1 + F) / (1 + F) ** 3
    assert z > x
    print(f"[OK] Same-expiry counterexample: X(4%)=${float(x*1e8):,.2f}, Z(104%)=${float(z*1e8):,.2f}, gap=${float((z-x)*1e8):,.2f}")


def verify_three_smiles() -> None:
    rng = Random(21642)
    count = 0
    for trial in range(30):
        u = sorted(Q(rng.randint(36, 64), 100) for _ in range(4))
        v = sorted(Q(rng.randint(70, 136), 100) for _ in range(4))
        if trial == 0:
            u = [Q(2, 5), Q(2, 5), Q(1, 2), Q(3, 5)]
            v = [Q(4, 5), Q(19, 20), Q(19, 20), Q(13, 10)]
        state = [(Q(1, 2) * (1 - i), i / (1 - i), (j - i) / (1 - i)) for i, j in zip(u, v)]
        front = lambda k: sum(m * max(ZERO, 1 - (1 + k) * p) for m, p, r in state)
        long_ = lambda k: sum(m * max(ZERO, 1 - k * p - (1 + k) * r) for m, p, r in state)
        for k in [-Q(99, 100), -Q(1, 2), -Q(1, 20), ZERO, F, Q(1, 4), Q(1), Q(20)]:
            a = [(2 + k) * i for i in u]
            b = [(1 + k) * j for j in v]
            grid = sorted(set(a + b))
            h = [ZERO] + [t * (long_((1 + k) / t - 1) - front((2 + k) / t - 2)) for t in grid]
            variation = sum(max(ZERO, y - x) for x, y in zip(h, h[1:]))
            minimum = min(sum(max(ZERO, x - y) for x, y in zip(a, order)) / 2 for order in permutations(b))
            boundary = sum(m * p * max(ZERO, 1 - (1 + k) * r / p) for m, p, r in state)
            assert variation == minimum == boundary
            count += 1
    print(f"[OK] {count} exact three-smile positive-variation checks (24 permutations each)")


def verify_cuts_and_certificates() -> None:
    for bits in product((0, 1), repeat=5):
        a, b = sum(bits[:3]), sum(bits[3:])
        within = a * (3 - a) + b * (2 - b)
        across = a * (2 - b) + b * (3 - a)
        assert across - within == (a - b) * (a - b - 1) >= 0

    assert sum(MID[:4]) - sum(MID[4:]) == 12

    for name, cuts in CERTIFICATES.items():
        W_bp = sum(w for _, w in cuts)
        W = W_bp / Q(10000)
        assert W <= Q(6, 1000), f"{name}: W={float(W)} > 0.006"
        # Check strictly positive rates b_i > b_{i+1} > 0 in every cut state (both signs)
        for S, w in cuts:
            assert w > 0
            for sign in (-1, 1):
                b = []
                s_prev = ZERO
                for i in range(1, 8):
                    rhs = Q(1) + sign * 2 * W * (1 if i in S else 0)
                    bi = (rhs - F * s_prev) / (1 + F)
                    b.append(bi)
                    s_prev += bi
                assert all(bi > 0 for bi in b)
                assert all(b[i] > b[i + 1] for i in range(6))
        # Check exact quote reproduction
        targets = REPAIRED if name == "Repair" else MID
        omitted = None if name == "Repair" else tuple(int(c) for c in name.split()[1])
        for (i, j), tgt in zip(EDGES, targets):
            if (i, j) == omitted:
                continue
            val = sum(w for S, w in cuts if (i in S) != (j in S))
            assert val == tgt, f"{name} edge {(i, j)}: got {val}, expected {tgt}"
    print("[OK] 32 five-point cuts + all 13 exact positive-rate cut certificates verified")


if __name__ == "__main__":
    verify_two_payer()
    verify_three_smiles()
    verify_cuts_and_certificates()
