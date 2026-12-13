"""Exact symbolic verification for Iyer, Soberman, and Villas-Boas (2005)."""

import sympy as sp


def main() -> None:
    # 1. Counterexample to Proposition 7
    pi_dev = sp.Rational(49, 100) * sp.Rational(88, 100) - sp.Rational(8, 100)
    pi_max = sp.Rational(10, 100) + sp.Rational(32, 100) - sp.Rational(9, 100)
    assert pi_dev == sp.Rational(3512, 10000) and pi_max == sp.Rational(33, 100)
    assert pi_dev > pi_max
    print(f"[OK] Proposition 7 counterexample: {float(pi_dev):.4f} > {float(pi_max):.4f}")

    # 2. Symmetric targeted equilibrium
    q = sp.Rational(13, 44)
    V_T = sp.Rational(1, 100) + sp.Rational(32, 100) * q
    assert V_T == sp.Rational(14, 100) - sp.Rational(12, 100) * q == sp.Rational(23, 220)
    z_T = V_T / sp.Rational(56, 100)
    assert z_T == sp.Rational(115, 616)
    H_T_sym = (V_T - (sp.Rational(10, 100) * sp.Rational(1, 2) - sp.Rational(1, 100))
               + sp.Rational(8, 100) - sp.Rational(32, 100) * sp.Rational(1, 2) * q) / (sp.Rational(80, 100) * sp.Rational(1, 2))
    assert H_T_sym == sp.Rational(107, 440)
    print(f"[OK] Symmetric targeting: V_T={V_T} ({float(V_T):.5f}), q={q}, Pr(a_H=1)={H_T_sym}")

    # 3. Symmetric uniform equilibrium & profit reversal
    q_U = sp.Rational(5, 14)
    V_U = sp.Rational(32, 100) * q_U
    assert V_U == sp.Rational(5, 17) * (sp.Rational(8, 100) + sp.Rational(48, 100) * (1 - q_U)) == sp.Rational(4, 35)
    assert V_T < V_U
    print(f"[OK] Profit reversal: V_T={float(V_T):.5f} < V_U={float(V_U):.5f} ({100*(float(V_T/V_U)-1):.2f}%)")

    # 4. Asymmetric one-adopter equilibrium
    z = (471 + sp.sqrt(113601)) / 2640
    assert sp.simplify(7920 * z**2 - 2826 * z + 123) == 0
    y = 18 * z - 5
    t = sp.Rational(88, 100) * z - sp.Rational(8, 100)
    u = sp.Rational(90, 100) * z - sp.Rational(10, 100)
    q_asym = sp.simplify((t - sp.Rational(1, 100)) / sp.Rational(32, 100))
    assert sp.simplify(q_asym - (t + sp.Rational(9, 100) - sp.Rational(10, 100) * y) / (sp.Rational(80, 100) * y)) == 0
    assert sp.Rational(5, 17) < z < sp.Rational(1, 2) < y < 1
    assert sp.simplify(sp.Rational(32, 100) * y * q_asym - sp.Rational(8, 100)) > 0
    atom_T = sp.simplify((u - sp.Rational(8, 100)) / sp.Rational(48, 100))
    assert atom_T > 0
    print(f"[OK] Asymmetric equilibrium: z={float(z):.5f}, y={float(y):.5f}, t={float(t):.5f}, u={float(u):.5f}, atom={float(atom_T):.5f}")

    # 5. Anti-coordination adoption game
    a_gain = t - V_U
    b_loss = u - V_T
    assert a_gain > 0 and b_loss > 0
    x_mix = a_gain / (a_gain + b_loss)
    print(f"[OK] Anti-coordination: gain={float(a_gain):.5f}, loss={float(b_loss):.5f}, x_mix={float(x_mix):.5f}")

    # 6. Welfare comparison
    def welfare(H1, J1, H2, J2, c1, c2, pi1, pi2):
        Q = sp.Rational(16, 100) + sp.Rational(2, 100) * (H1 + H2) + sp.Rational(80, 100) - sp.Rational(32, 100) * (1 - J1) * (1 - J2)
        W = Q - c1 - c2
        CS = W - pi1 - pi2
        return Q, c1 + c2, pi1 + pi2, CS, W

    H_U_sym = sp.Rational(9, 14)
    w0 = welfare(H_U_sym, H_U_sym, H_U_sym, H_U_sym, sp.Rational(10, 100) * H_U_sym, sp.Rational(10, 100) * H_U_sym, V_U, V_U)
    H_T_one = (u + sp.Rational(10, 100) - sp.Rational(10, 100) * sp.Rational(1, 2)) / (sp.Rational(80, 100) * sp.Rational(1, 2))
    H_U_one = 1 - q_asym
    w1 = welfare(H_T_one, 1, H_U_one, H_U_one, sp.Rational(1, 100) * H_T_one + sp.Rational(8, 100), sp.Rational(10, 100) * H_U_one, t, u)
    J_T_sym = sp.Rational(31, 44)
    w2 = welfare(H_T_sym, J_T_sym, H_T_sym, J_T_sym, sp.Rational(1, 100) * H_T_sym + sp.Rational(8, 100) * J_T_sym, sp.Rational(1, 100) * H_T_sym + sp.Rational(8, 100) * J_T_sym, V_T, V_T)
    assert w2[3] > w0[3] > w1[3]  # Consumer surplus: two > zero > one
    assert w1[4] > w2[4] > w0[4]  # Total welfare: one > two > zero
    print(f"[OK] Consumer surplus: two={float(w2[3]):.5f} > zero={float(w0[3]):.5f} > one={float(w1[3]):.5f}")
    print(f"[OK] Total welfare:    one={float(w1[4]):.5f} > two={float(w2[4]):.5f} > zero={float(w0[4]):.5f}")


if __name__ == "__main__":
    main()
