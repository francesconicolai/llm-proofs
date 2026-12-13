"""Exact rational verification of the Bernstein certificate and j=1, z=6 cutoff."""

from fractions import Fraction
import math
import sympy as sp


def bernstein_coeffs(poly_expr: sp.Expr, x: sp.Symbol, lo: Fraction, hi: Fraction) -> list[Fraction]:
    t = sp.Symbol("t")
    shifted = sp.Poly(sp.expand(poly_expr.subs(x, sp.Rational(lo.numerator, lo.denominator) + sp.Rational((hi - lo).numerator, (hi - lo).denominator) * t)), t)
    deg = shifted.degree()
    p = [Fraction(shifted.nth(k).p, shifted.nth(k).q) for k in range(deg + 1)]
    B = []
    for i in range(deg + 1):
        val = Fraction(0)
        for k in range(i + 1):
            val += p[k] * Fraction(math.comb(i, k), math.comb(deg, k))
        B.append(val)
    return B


def verify_minorant() -> None:
    x = sp.Symbol("x")
    u = sp.Rational(11, 7) * x
    v = sp.Rational(44, 21) * x
    S6 = 1 - u**2 / 6 + u**4 / 120 - u**6 / 5040
    C6_u = 1 - u**2 / 2 + u**4 / 24 - u**6 / 720
    C6_v = 1 - v**2 / 2 + v**4 / 24 - v**6 / 720

    P_num = sp.expand(S6**2 * (1 + C6_v * C6_u**2) - 2 * (1 - x))
    assert P_num.subs(x, 0) == 0
    P = sp.cancel(P_num / x)
    Q = sp.expand(S6**2 * (1 + C6_v) - 2 * (1 - x))

    checks = [
        ("P", P, Fraction(0), Fraction(1, 2), Fraction(25, 1000)),
        ("P", P, Fraction(1, 2), Fraction(3, 4), Fraction(11, 1000)),
        ("Q", Q, Fraction(3, 4), Fraction(1), Fraction(110, 1000)),
    ]
    total = 0
    for name, expr, lo, hi, bound in checks:
        B = bernstein_coeffs(expr, x, lo, hi)
        total += len(B)
        min_val = min(B)
        min_idx = B.index(min_val)
        assert min_val > bound, f"{name} on [{lo}, {hi}]: min {float(min_val)} <= {float(bound)}"
        print(f"[OK] {name} on [{lo}, {hi}]: deg={len(B)-1}, argmin={min_idx}, min={float(min_val):.6f} > {bound}")
    assert total == 79
    print(f"[OK] All {total} rational Bernstein inequalities certified")


def verify_j1_z6() -> None:
    phi = sp.Symbol("phi")
    # Moment recursion (6) for j = 1, z = 6:
    b = [0]
    for t_idx in range(1, 7):
        b_prev1 = b[t_idx - 1]
        b_prev2 = b[t_idx - 2] if t_idx >= 2 else 0
        b.append(sp.expand(t_idx + phi * (b_prev1 - b_prev2)))

    a0, a1, a2 = sp.symbols("a0 a1 a2")
    eqs = [
        sp.Eq(a0, b[6] + phi * (a1 - a2)),
        sp.Eq(a1, b[5] + phi * (a0 - a1)),
        sp.Eq(a2, b[4] + phi * (a1 - a0)),
    ]
    sol = sp.solve(eqs, [a0, a1, a2])
    a = sp.cancel(sol[a0])
    c = sp.cancel(sol[a2])
    assert sp.expand(a - (6 + 2 * phi + 2 * phi**2)) == 0
    assert sp.expand(c - (4 - phi**3 + phi**4)) == 0
    G_at_1 = sp.cancel((phi / 36) * (a**2 / c - c)).subs(phi, 1)
    assert G_at_1 == sp.Rational(7, 12)
    print(f"[OK] j=1, z=6: a={a}, c={c}, cutoff G(1)={G_at_1} * sigma^2")


if __name__ == "__main__":
    verify_minorant()
    verify_j1_z6()
