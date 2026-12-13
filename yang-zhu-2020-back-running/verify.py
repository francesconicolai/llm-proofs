"""Symbolic verification of the uniqueness proof for Yang and Zhu (2020)."""

import sympy as sp


def main() -> None:
    k, I, J, t = sp.symbols("k I J t", positive=True)
    a = (I - 1) / I
    L = 1 + k
    D = 1 + a * k
    q = 1 / D
    s = 1 - q
    r = k / (k + 2 * t * (1 + k))
    y = J * r
    w = (y - s) / (2 + y - s)
    B = 2 * q + y * (1 + r)
    F = k * L * (1 - k) ** 2 * B / (2 * (k + w) ** 2)

    # 1. Verify F(k) matches the pure-strategy eta_I(k) from Proposition 2.
    f1 = k + 1
    f2 = 1 - k
    f3 = (
        (I - 1) * J * k**2
        + I * J * k
        + 2 * (I - 1) * k**2 * t
        + (I - 1) * k**2
        + (6 * I - 2) * k * t
        + 2 * I * k
        + 4 * I * t
    )
    f4 = (
        (I - 1) * J * k**3 * t
        + (I - 1) * J * k**3
        + (2 * I - 1) * J * k**2 * t
        + I * J * k**2
        + I * J * k * t
        + 4 * I * k**2 * t**2
        + 4 * I * k**2 * t
        + I * k**2
        + 8 * I * k * t**2
        + 4 * I * k * t
        + 4 * I * t**2
    )
    g1 = (I - 1) * k + I
    g2 = k
    g3 = 2 * k * t + k + 2 * t
    g4 = (
        (I - 1) * J * k**2
        + (2 * I - 1) * J * k
        + I * J
        + 2 * (I - 1) * k**2 * t
        + (I - 1) * k**2
        + 4 * I * k * t
        + (I + 1) * k
        + 2 * (I + 1) * t
    )
    # 1. Verify F(k) matches the pure-strategy eta_I(k) from Proposition 2 factor by factor.
    # Since F = k * (1+k) * (1-k)^2 * B / (2 * (k + w)^2), check B and (k + w) directly:
    n_B, d_B = sp.fraction(sp.together(B))
    assert sp.expand(n_B - 2 * f4) == 0
    assert sp.expand(d_B - g1 * g3**2) == 0
    n_kw, d_kw = sp.fraction(sp.together(k + w))
    assert sp.expand(n_kw - k * g4) == 0
    assert sp.expand(d_kw - f3) == 0
    print("[OK] F(k) == eta_I(k) from Proposition 2")

    # 2. Verify SOC equivalence: L/(1-k) - q - y > 0 matches Proposition 1 eq (28)-(29).
    delta_28 = ((I - 1) * k + 3 * I - 1) * (k + 1) / (2 * J * ((I - 1) * k + I))
    num_29 = (k + 1) / (2 * k) + ((I - 1) / (2 * I)) * (k + 1) / (((I - 1) / I) * k + 2)
    den_29 = 2 * (t / k + 1 + t) - J / (((I - 1) / I) * k + 2) + (J - 1)
    delta_29 = num_29 / den_29
    soc_quad = (
        (I - 1) * (J + 1 + 2 * t) * k**2
        + (J + 3 * I - 1 + (8 * I - 4) * t) * k
        - (I * J - (6 * I - 2) * t)
    )
    num_soc, _ = sp.fraction(sp.together(L / (1 - k) - q - y))
    assert sp.expand(num_soc + k * soc_quad) == 0 or sp.expand(num_soc - k * soc_quad) == 0
    num_mix, _ = sp.fraction(sp.cancel(delta_28 - delta_29))
    assert sp.expand(num_mix - (k + 1) * ((I - 1) * k + 2 * I) * soc_quad) == 0 or sp.expand(
        num_mix + (k + 1) * ((I - 1) * k + 2 * I) * soc_quad
    ) == 0
    print("[OK] w(k) = k matches Proposition 1 (28)-(29) and SOC quadratic")

    # 3. Verify boundary match: at w = k, F(k_*) == eta_mixed(k_*).
    F_boundary = (1 + k) * (1 - k) ** 2 / (4 * k) * (q + J * r * (1 + r) / 2)
    eta_mixed = (1 - k) * (1 + k) ** 2 / (4 * k) - delta_28**2 * J * t
    J_soc = sp.solve(sp.Eq(soc_quad, 0), J)[0]
    nM, _ = sp.fraction(sp.together((F_boundary - eta_mixed).subs(J, J_soc)))
    assert sp.expand(nM) == 0
    print("[OK] F(k_*) == eta_c from Proposition 1 (30)")

    # 4. Verify Lemma algebraic identities.
    w_s, s_s = sp.symbols("w_s s_s")
    y_sub = s_s + 2 * w_s / (1 - w_s)
    mid_exact = (1 - w_s) ** 2 * (L * s_s * (1 - s_s) - y_sub * (1 - y_sub))
    mid_H = (
        k * s_s * (1 - s_s) * (1 - w_s) ** 2
        - 2 * w_s * (1 - 2 * s_s) * (1 - w_s)
        + 4 * w_s**2
    )
    assert sp.cancel(mid_exact - mid_H) == 0

    A_expr = -k * (1 + 3 * k) / (1 - k) + sp.Rational(27, 16) * k
    H_w = A_expr * (k + w_s) - L * (k - w_s) + mid_H

    w0 = -s_s / (2 - s_s)
    assert sp.cancel(H_w.subs(w_s, w0) - (A_expr * (k + w0) - L * k + L * s_s * (2 - 3 * s_s) / (2 - s_s) ** 2)) == 0

    P_k = 99 * k**4 + 179 * k**3 + 45 * k**2 - 83 * k + 16
    assert sp.cancel(H_w.subs({w_s: k, s_s: k / L}) + k * P_k / (8 * (1 - k) * L**2)) == 0
    assert (
        sp.expand(
            11 * P_k
            - (
                (10 * k - 3) ** 2 * (9 * k**2 + 25 * k + 19)
                + 189 * k**4
                + 9 * k**3
                + 14 * k**2
                + 2 * k
                + 5
            )
        )
        == 0
    )
    print("[OK] All Lemma identities verified")


if __name__ == "__main__":
    main()
