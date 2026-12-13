"""Verification script for Malamud and Rostek (2017) decentralized exchange note."""

from fractions import Fraction as Q
from itertools import combinations
from math import sqrt
import numpy as np
from scipy.optimize import brentq


def lifted_matrices(e_list, slopes):
    blocks = [e @ s @ e.T for e, s in zip(e_list, slopes)]
    return blocks, sum(blocks)


def impacts(e_list, slopes):
    blocks, total = lifted_matrices(e_list, slopes)
    return [e.T @ np.linalg.inv(total - x) @ e for e, x in zip(e_list, blocks)]


def verify_solution(e_list, slopes, risks, tol=1e-9):
    blocks, total = lifted_matrices(e_list, slopes)
    residuals = []
    for s, a, x, lam in zip(slopes, risks, blocks, impacts(e_list, slopes)):
        assert np.linalg.eigvalsh(s)[0] > 0
        assert np.linalg.eigvalsh(total - 2 * x)[0] >= -tol
        residuals.append(np.linalg.norm(np.linalg.inv(s) - a - lam, 2))
    largest = max(residuals)
    assert largest < tol, largest
    return largest


def set_partitions(elements):
    if not elements:
        yield []
        return
    first = elements[0]
    for rest in set_partitions(elements[1:]):
        for i in range(len(rest)):
            yield rest[:i] + [rest[i] + (first,)] + rest[i + 1:]
        yield [(first,)] + rest


def network_test(n_venues, trader_sets):
    def h(B):
        Bset = set(B)
        return sum(max(0, len(t & Bset) - 1) for t in trader_sets)

    passes = True
    for r in range(2, n_venues + 1):
        for B in combinations(range(n_venues), r):
            if h(B) >= 2 * (r - 1):
                passes = False

    best_score = -10**9
    best_part = None
    for part in set_partitions(list(range(n_venues))):
        norm_part = sorted(tuple(sorted(b)) for b in part)
        score = sum(h(b) - 2 * (len(b) - 1) for b in norm_part)
        if score > best_score or (score == best_score and len(norm_part) < len(best_part)):
            best_score = score
            best_part = norm_part
    return passes, best_part


def check_networks():
    assert network_test(2, [{0}, {0}, {1}, {1}, {0, 1}])[0] is True
    assert network_test(2, [{0}, {1}, {0, 1}, {0, 1}]) == (False, [(0, 1)])
    assert network_test(3, [{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}])[0] is True
    assert network_test(4, [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]) == (False, [(0, 1, 2, 3)])
    assert network_test(4, [{0}, {0}, {1}, {1}, {2}, {2}, {3}, {3}, {0, 1, 2, 3}])[0] is True
    print("[OK] Network existence tests and coarsest partitions verified")


def exact_examples():
    # Exact rational verification of the 3-venue triangle equilibrium
    T = [[Q(5), Q(-1), Q(-1)], [Q(-1), Q(5), Q(-1)], [Q(-1), Q(-1), Q(5)]]
    P = [[Q(2, 9), Q(1, 18), Q(1, 18)], [Q(1, 18), Q(2, 9), Q(1, 18)], [Q(1, 18), Q(1, 18), Q(2, 9)]]
    for i in range(3):
        for j in range(3):
            assert sum(T[i][k] * P[k][j] for k in range(3)) == (Q(1) if i == j else Q(0))
    lam_local = P[0][0] / (1 - P[0][0])
    assert lam_local == Q(2, 7) and lam_local + Q(5, 7) == Q(1)
    # Dealer AB residual depth R_AB = T - E_AB S_dealer E_AB^T
    R_AB = [[Q(3), Q(0), Q(-1)], [Q(0), Q(3), Q(-1)], [Q(-1), Q(-1), Q(5)]]
    R_AB_inv = [
        [Q(14, 39), Q(1, 39), Q(3, 39)],
        [Q(1, 39), Q(14, 39), Q(3, 39)],
        [Q(3, 39), Q(3, 39), Q(9, 39)],
    ]
    for i in range(3):
        for j in range(3):
            assert sum(R_AB[i][k] * R_AB_inv[k][j] for k in range(3)) == (Q(1) if i == j else Q(0))
    # Check Lambda_dealer + (4/13)*11^T = S_dealer^{-1} = (1/3)*[[2,1],[1,2]]
    for i in range(2):
        for j in range(2):
            expected = Q(2, 3) if i == j else Q(1, 3)
            assert R_AB_inv[i][j] + Q(4, 13) == expected
    # Price gap p_A - p_B = -(5/7)*(P[0][0] - P[1][0]) = -5/42
    assert -Q(5, 7) * (P[0][0] - P[1][0]) == -Q(5, 42)
    print("[OK] Exact rational 3-venue triangle equilibrium and price gap (-5/42) verified")


def symmetric_example(eps):
    def dealer_slope(risk, ell):
        return 2 / (risk * (sqrt(1 + 4 / (risk * ell)) + 1))

    def residual(ell):
        b = dealer_slope(2 + eps, ell)
        s = dealer_slope(eps, ell)
        h = 0.5 / (2 * b + ell) + 0.5 / (2 * s + ell)
        return 1 / ell - 1 - eps - h / (1 - ell * h)

    ell = brentq(residual, 1e-8, 1.0, xtol=1e-15)
    b = dealer_slope(2 + eps, ell)
    s = dealer_slope(eps, ell)
    common = np.ones((2, 2)) / 2
    dealer = b * common + s * (np.eye(2) - common)
    embed = [np.eye(2)[:, [0]], np.eye(2)[:, [1]], np.eye(2), np.eye(2)]
    slopes = [np.array([[ell]])] * 2 + [dealer] * 2
    risks = [np.array([[1 + eps]])] * 2 + [np.ones((2, 2)) + eps * np.eye(2)] * 2
    err = verify_solution(embed, slopes, risks, tol=2e-7)
    return ell, b, s, 1 / (s + ell), err


def iterate(e_list, risks, endowments):
    a = max(np.linalg.eigvalsh(x)[-1] for x in risks)
    slopes = [np.eye(len(x)) / (2 * a) for x in risks]
    for iteration in range(80000):
        lam = impacts(e_list, slopes)
        proposed = [np.linalg.inv(r + y) for r, y in zip(risks, lam)]
        proposed = [(s + s.T) / 2 for s in proposed]
        change = max(
            np.max(np.abs(s - t)) / max(1.0, np.max(np.abs(s)))
            for s, t in zip(proposed, slopes)
        )
        slopes = proposed
        if change < 1e-11:
            break
    else:
        raise ArithmeticError("Slope iteration did not converge.")
    err = verify_solution(e_list, slopes, risks)
    _, total = lifted_matrices(e_list, slopes)
    g = [-r @ q for r, q in zip(risks, endowments)]
    p = np.linalg.solve(total, sum(e @ s @ v for e, s, v in zip(e_list, slopes, g)))
    trades = [s @ (v - e.T @ p) for s, v, e in zip(slopes, g, e_list)]
    assert np.linalg.norm(sum(e @ q for e, q in zip(e_list, trades))) < 1e-8
    return p, trades, impacts(e_list, slopes), err, iteration + 1


def two_asset_example():
    access = [(0, 1, 2), (0, 1), (0, 2), (1,), (2,)]
    e_list = [np.eye(3)[:, j] for j in access]
    assert network_test(2, [set(j) & {0, 1} for j in access])[1] == [(0, 1)]
    aggregate = np.array([[1.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
    sigma = np.array([[1.0, 0.65], [0.65, 1.4]])
    alphas = [1.2, 0.8, 1.1, 1.6, 0.9]
    endowments = [
        np.array(x, dtype=float)
        for x in [[1, -0.3, 0.4], [-0.2, 0.9], [0.6, -1.1], [2], [0.5]]
    ]
    reduced_e, local_maps = [], []
    for e in e_list:
        q = aggregate @ e
        u = np.eye(2)[:, np.any(q != 0, axis=1)]
        reduced_e.append(u)
        local_maps.append(u.T @ q)
    reduced_risks = [a * (e.T @ sigma @ e) for e, a in zip(reduced_e, alphas)]
    reduced_endow = [c @ q for c, q in zip(local_maps, endowments)]
    p0, q0, l0, _, _ = iterate(reduced_e, reduced_risks, reduced_endow)
    for scheme in ("isotropic", "heterogeneous"):
        last = np.full(3, np.inf)
        for eps in (1e-2, 1e-4, 1e-6):
            risks = []
            for i, (c, r, a) in enumerate(zip(local_maps, reduced_risks, alphas)):
                h = a * np.eye(c.shape[1])
                if scheme == "heterogeneous":
                    h = (0.5 + 0.2 * i) * np.eye(c.shape[1]) + 0.15 * np.ones_like(h)
                risks.append(c.T @ r @ c + eps * h)
            p, q, lam, residual, steps = iterate(e_list, risks, endowments)
            errors = np.array([
                np.max(np.abs(p - aggregate.T @ p0)),
                max(np.max(np.abs(c @ x - y)) for c, x, y in zip(local_maps, q, q0)),
                max(np.max(np.abs(x - c.T @ y @ c)) for c, x, y in zip(local_maps, lam, l0)),
            ])
            assert np.all(errors < last)
            last = errors
        assert max(last) < 0.005
    print("[OK] Two-asset correlated-payoffs limit verified (isotropic & heterogeneous)")


def main():
    check_networks()
    exact_examples()
    for eps in (1e-2, 1e-4, 1e-6, 1e-8):
        ell, b, s, impact, err = symmetric_example(eps)
        print(f"[OK] eps={eps:.0e}: ell={ell:.6f}, spread_s={s:.3f}, impact={impact:.6f}, res={err:.2e}")
    assert abs(s * sqrt(eps) - sqrt(2 / 3)) < 1e-4
    two_asset_example()
    print("All checks passed.")


if __name__ == "__main__":
    main()
