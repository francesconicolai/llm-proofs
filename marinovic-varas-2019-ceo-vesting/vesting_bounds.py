"""Reproduce the cost bounds in 'When CEO pay can respond after retirement'.

Python 3.9+ with the standard library. Run python vesting_bounds.py.
These are analytic bounds evaluated in floating point, not simulated estimates.
The five model inputs follow Marinovic and Varas (JF 2019), Figure 1.
The slope caps, promise and parameters for the inequalities are choices here.
"""
from math import exp, expm1, erfc, floor, fsum, isclose, log1p, pi, sqrt

R, GAMMA, SIGMA, KAPPA, TAU = 0.1, 1.0, 2.0, 0.3, 5.0
THETA = R + KAPPA
A = R + KAPPA
BETA_STAR = R * GAMMA / (1 + R * GAMMA * SIGMA**2)
Z = BETA_STAR / THETA
# Cap, number of dates, truncation parameter q, excess cutoff d
CASES = [(2, 2, .78, 2.0), (5, 3, .997, 1.72), (10, 10, .9995, 2.2),
         (20, 15, .99999, 2.76), (50, 30, .99999, 4.02),
         (100, 50, .99999, 5.37)]


def integral(rate, length):
    """Integral of exp(-rate*t) over [0,length]."""
    return -expm1(-rate * length) / rate if rate else length


H = integral(A, TAU)
D = integral(R + 2 * KAPPA, TAU)
DET = SIGMA**2 * Z**2 / (2 * D * R * GAMMA)


def upper(b):
    """Bound from a mixture of deterministic marginal utility processes."""
    # Smaller root of sigma^2 x (bH - x) = D, when it exists.
    mass = b * H
    assert mass > Z and Z / D <= b
    disc = mass**2 - 4 * D / SIGMA**2
    candidates = [0., Z]
    if disc >= 0:
        candidates.append(min(Z, 2 * D / SIGMA**2 / (mass + sqrt(disc))))
    def evaluate(x):
        w = (Z - x) / (mass - x)
        assert 0 <= w < 1 and isclose((1 - w)*x + w*mass, Z)
        cost = (SIGMA**2 * x**2 / (2 * D) - log1p(-w)) / (R * GAMMA)
        return cost, x, w
    return min(map(evaluate, candidates))


def allocation(n):
    """Allocate promise weights to dates, preserving support and total mass."""
    dt = TAU / n
    discounts = [exp(-R * (i + 1) * dt) for i in range(n)] + [0.]
    weights = [discounts[i] - discounts[i+1] for i in range(n)]
    mass = H / fsum(weights)
    initial = [exp(-A*j*dt)*integral(A, dt) for j in range(n)]
    left = initial.copy()
    rows = []
    for i, w in enumerate(weights):
        available = fsum(left[:i+1])
        assert available + 1.e-13 >= w*mass
        row = [mass * x / available for x in left[:i+1]]
        assert isclose(fsum(row), mass)
        for j, x in enumerate(row):
            left[j] -= w*x
        sd = sqrt(fsum(x*x for x in row)*integral(2*A, dt)) / (SIGMA*integral(A, dt))
        rows.append((w, sd))
    assert max(map(abs, left)) < 1.e-12
    return mass, rows


def survival(x):
    return 0.5 * erfc(x / sqrt(2))


def lower(b, n, q, d):
    """Lower bound from convex duality and one-sided normal tail moments."""
    assert .25 < q < 1 and d > 0
    mass, rows = allocation(n)
    lam = q / (b*mass + d)
    c = (-log1p(-.25) - .25) / .25**2
    terms = []
    for w, sd in rows:
        u = d / sd
        tail = sd * exp(-u*u/2) / sqrt(2*pi) - d * survival(u)
        log_bound = -c*(lam*sd)**2 + log1p(-q)*survival(.25/(lam*sd))
        terms.append(w * (log_bound - lam*tail))
    return max(0., (lam*Z + fsum(terms)) / (R*GAMMA))


def results():
    for b, n, q, d in CASES:
        lo = lower(b, n, q, d)
        hi, x, w = upper(b)
        first_order = Z / (R*GAMMA*b*H)
        assert 0 < lo <= hi <= DET + 1.e-12
        yield b, lo, hi, first_order, 100*(1-hi/DET), x, w


if __name__ == "__main__":
    print(f"z = {Z:.10f}, H = {H:.10f}, D = {D:.10f}, deterministic cost = {DET:.10f}")
    print(" cap      lower      upper   leading term   saving >=     base z   mix weight")
    for b, lo, hi, first, saving, x, w in results():
        print(f"{b:4}  {lo:9.7f}  {hi:9.7f}    {first:9.7f}     "
              f"{floor(100*saving)/100:6.2f}%  {x:9.7f}    {w:9.7f}")
