"""Run from any directory with Python 3.10+. Pass --lean for a fresh Lean check."""
import argparse
import csv
import re
import subprocess
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def inventory():
    src = (ROOT / 'Verify.lean').read_text(encoding='utf-8-sig')
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b', src)
    parts = re.split(r'^/-! ## (\w+) -/$', src, flags=re.M)
    sections = {tag: set(re.findall(r'^theorem (\w+)', body, re.M))
                for tag, body in zip(parts[1::2], parts[2::2])}
    names = re.findall(r'^theorem (\w+)', src, re.M)
    assert len(names) == len(set(names)) == 303
    assert Counter(re.findall(r'^#print axioms Cong\.(\w+)$', src, re.M)) == Counter(names)
    with (ROOT / 'claims.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = list(csv.DictReader(f))
    assert len({r['id'] for r in rows}) == len(rows)
    assert Counter(r['status'] for r in rows) == dict(audit=80, scope=4, boundary=2, extension=7)
    refs = {tag: set() for tag in sections}
    for row in rows:
        assert row['remaining'] and row['source'] and row['claim']
        assert row['lean'] or row['status'] in ('scope', 'boundary')
        for group in row['lean'].split(';'):
            if group.strip():
                tag, *ns = group.split()
                assert ns and set(ns) <= sections[tag], row
                refs[tag].update(ns)
    assert refs == sections
    assert set.union(*refs.values()) == set(names)
    locations = ' '.join(row['source'] for row in rows if row['status'] != 'extension')
    def coverage(pattern, start, stop):
        points = {i for x, y in re.findall(pattern, locations)
                  for i in range(int(x), int(y or x)+1)}
        assert points == set(range(start, stop+1))
    coverage(r'\((\d+)\)(?:–\((\d+)\))?', 1, 11)
    coverage(r'\(A(\d+)\)(?:–\(A(\d+)\))?', 1, 27)
    coverage(r'(17\d\d)(?:–(17\d\d))?', 1754, 1797)
    assert set(re.findall(r'(?:Theorem|Lemma|Proposition|Corollary) (\d\.\d)', locations)) == {
        f'{s}.{j}' for s, n in [(2, 8), (3, 4)] for j in range(1, n+1)}
    print(f'Index: {len(rows)} rows, 12 numbered results, 38 equation labels, {len(names)} theorem references.')
    return names


def check_lean(names):
    cmd = ['lake', 'env', 'lean', '-DwarningAsError=true', 'Verify.lean']
    run = subprocess.run(cmd, cwd=ROOT, encoding='utf8', stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if run.returncode:
        print(run.stdout)
        run.check_returncode()
    pattern = r"^'Cong\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
    deps = re.findall(pattern, run.stdout, re.M)
    assert Counter(n for n, _ in deps) == Counter(names), run.stdout
    for n, dep in deps:
        assert not dep or set(dep.split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, (n, dep)
    print(f'Lean: {len(names)} theorems checked, warnings fatal, foundational dependencies only.')


if not __debug__:
    raise RuntimeError('Run without -O so that all checks execute.')


# Coefficients (low degree first) of the three quality quantiles.
a = [Q(1, 2), Q(1, 2)]
b = [Q(1, 4)] * 3
c = [Q(1, 2)] + [Q(0)] * 4 + [Q(1, 2)]


def moment(poly, n, k):
    # Integrate quantile times order-statistic density. Rank one is lowest.
    return sum(coef*n*comb(n-1, k-1)*comb(n-k, j)*Q((-1)**j, i+k+j)
               for i, coef in enumerate(poly) for j in range(n-k+1))


def stats(poly, n):
    return [moment(poly, n, k) for k in range(1, n+1)]


def gap(poly, n):
    values = stats(poly, n)
    return values[-1]-values[-2]


def check_examples():
    assert stats(a, 2) == [Q(2, 3), Q(5, 6)]
    assert stats(a, 3) == [Q(5, 8), Q(3, 4), Q(7, 8)]
    assert stats(b, 3) == [Q(27, 80), Q(9, 20), Q(47, 80)]
    assert stats(c, 2) == [Q(11, 21), Q(9, 14)]
    assert stats(c, 3)[1:] == [Q(31, 56), Q(11, 16)]
    cases = [(2, Q(3, 4), 8, Q(1, 5), Q(1, 4)), (2, Q(3, 4), 8, 0, Q(1, 4)),
             (3, Q(4, 5), 12, 0, Q(5, 12))]
    for n, d, T, alarm, bound in cases:
        arrival = Q(4, 5)
        M = ((stats(a, n)[-1]+stats(a, 1)[0])/2-Q(1, 4))/n
        N = gap(a, n)/n
        delta = d*arrival*(1-d**T)*(M-N)/(1-d+alarm*d*(1-d**T))
        profile = (1-Q(1, 2*n))*Q(5, 8)-Q(1, 100)
        assert bound < delta < profile
        print(f'{n} sellers, false alarm {alarm}, IC loss {float(delta):.8f}, '
              f'realized gain >= {float(profile):.8f}')
    assert Q(1, 4)/(Q(1, 4)+Q(2, 5)*Q(3, 16)) == Q(10, 13)
    assert Q(3, 8)/(Q(3, 8)+Q(2, 5)*Q(5, 24)) == Q(9, 11)
    assert Q(10, 13) < Q(4, 5) < Q(9, 11)

    Q1, Q2, Q3 = stats(b, 3)

    def rent(e):
        return ((1-2*e)*Q1+e*(Q2+Q3)-Q(9, 40)-Q3+Q2)/3

    assert rent(Q(1, 20)) == Q(-11, 4800)
    assert rent(Q(2, 29)) == 0
    assert gap(c, 2) == Q(5, 42) < gap(c, 3) == Q(15, 112)
    assert Q(3, 4)/(Q(3, 4)+Q(4, 5)*Q(13, 336)) < Q(99, 100)
    # Independent enumeration of all delivery/error outcomes.
    for p, r in product([Q(1, 2), Q(19, 20), Q(2, 5)], [Q(0), Q(1, 2), Q(1), Q(3, 4)]):
        pmf = {0:1-r, 1:p*r, -1:(1-p)*r}
        m = sum(x*t for x, t in pmf.items())
        assert sum(t*(x-m)**2 for x, t in pmf.items()) == 4*p*(1-p)*r*r+r*(1-r)


def check_cutoff():
    # log(2) = 2 atanh(1/3). Bound the omitted positive tail geometrically.
    n = 20
    partial = sum(Q(2, (2*j+1) * 3**(2*j+1)) for j in range(n))
    remainder = Q(2, (2*n+1) * 3**(2*n+1)) * Q(9, 8)
    h = Q(3, 8)
    for log_two in (partial, partial + remainder):
        loss = Q(153, 256) - Q(27, 32) * log_two
        g = (Q(5, 12) - loss) / 2
        assert g == Q(27, 64)*log_two - Q(139, 1536)
        d = h / (h + Q(2, 5)*g)
        assert Q('0.82278221184') < d < Q('0.82278221185')
        assert Q('1.62498') < h / (Q(2, 5)*(g+h)) < Q('1.625')
    # Independently approximate the loss on the ordered simplex by midpoint rectangles.
    width = (0.75 - 0.375) / 20000
    xs = (0.375 + (k+0.5)*width for k in range(20000))
    approx = sum(4*(1-0.375/x)*(0.75-x)**2*width for x in xs)
    assert abs(approx - float(loss)) < 1e-9
    print('Certified cutoff: 0.82278221184 < D_B* < 0.82278221185')


def check_quotas():
    # Ordered profiles and a separate exhaustive simplex check for two and three sellers.
    count = 0
    for n in range(2, 8):
        h0 = Q(n-1, n)
        candidates = []
        if n <= 3:
            candidates = [tuple(Q(i, 12) for i in f)
                          for f in product(range(13), repeat=n) if sum(f) == 12]
        for profile in combinations_with_replacement([Q(i, 6) for i in range(1, 7)], n):
            prev = None
            for j in range(5):
                h = h0 + (1-h0)*Q(j, 4)
                f = [max(0, 1-h/x) for x in profile[:-1]]
                f.append(1-sum(f))
                assert min(f) >= 0 and f[-1] >= Q(1, n)
                assert max((1-z)*x for x, z in zip(profile, f)) <= h
                total = sum(x*z for x, z in zip(profile, f))
                ratio = (total-profile[-1]+profile[-2])/h
                assert ratio > 0 and (prev is None or ratio < prev)
                prev = ratio
                for alt in candidates:
                    if all((1-z)*x <= h for x, z in zip(profile, alt)):
                        assert sum(x*z for x, z in zip(profile, alt)) <= total
                count += 1
    print(f'Quotas: {count} profile/cap checks for n = 2,...,7.')


def check_implementation():
    lam, u = Q(4, 5), Q(3, 4)
    j2, j3 = gap(a, 2), gap(a, 3)
    amin = stats(a, 3)[0] - Q(1, 4)
    assert 3*u/(3*u+lam*(amin-j3)) == Q(45, 49)
    d = 3*u/(3*u+lam*(j2-j3))
    assert d == Q(135, 137)
    assert gap(c, 3)-Q(1, 200) > gap(c, 2)
    # Match welfare and buyer surplus simultaneously across phase weights.
    for rho in [Q(j, 10) for j in range(11)]:
        W = (1-rho)*Q(13, 24) + rho*Q(7, 12)
        C = rho*Q(5, 12)
        assert d*lam*(W-C-j3) >= 3*u*(1-d)
        low, mid, high = [x-Q(1, 4) for x in stats(a, 3)]
        middle = Q(1, 20)
        best = (W-low-middle*(mid-low))/(high-low)
        worst = 1-middle-best
        assert min(worst, middle, best) > 0
        assert worst*(low-C)+middle*(mid-C)+best*(high-C) == W-C
    # Verify that the winner and runner-up both offer B at the price floor equilibrium.
    for r, q in combinations_with_replacement([Q(j, 10) for j in range(5, 11)], 2):
        for floor in (0, Q(1, 8), Q(1, 4)):
            cost = Q(1, 4)
            B = min(q-cost, r-floor)
            price = max(cost, q-r+floor)
            assert q-price == B and floor <= r-B <= cost
            assert price-cost == max(0, q-r-cost+floor)
    print('Implementation: both target coordinates, uniform bound and price floors passed.')


def check_contracts():
    for psi in [Q(k, 20) for k in range(11, 21)]:
        for mu, ell in product([0, Q(1, 4)], [0, Q(1, 4), Q(1, 2)]):
            if not mu+2*ell:
                continue
            if psi > (mu+ell)/(mu+2*ell):
                y = mu+1 if psi == 1 else (mu+(2*psi-1)*ell/(1-psi))/2
                s = (y+(1-psi)*ell)/psi
                fraud = (1-psi)*s-psi*ell
                assert psi*s-(1-psi)*ell == y > mu and fraud < 0
                assert (1-psi)*(s-fraud)-psi*ell == psi*fraud < 0
            else:
                assert (1-psi)*mu >= (2*psi-1)*ell
    # In the uniform auction the cash bid is 1/4 + rank/3.
    for u, v in product([Q(k, 32) for k in range(33)], repeat=2):
        q = (1+u)/2
        bid = Q(1, 4)+v/3
        assert q*(1-(1-bid))+(1-q)*bid == bid
        profit = (q-Q(1, 4)-bid)*v**2
        assert profit <= u**3/6 and (profit == u**3/6) == (u == v)
    assert moment([Q(1, 4), Q(1, 3)], 3, 3) == stats(a, 3)[1]-Q(1, 4)
    assert 3*moment([0, 0, 0, Q(1, 6)], 1, 1) == gap(a, 3)
    print('Contracts: separation, cash imitation and both auction moments passed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true', help='Compile and check all axiom reports')
    args = parser.parse_args()
    names = inventory()
    check_examples()
    check_cutoff()
    check_quotas()
    check_implementation()
    check_contracts()
    if args.lean:
        check_lean(names)
    print('PASS')
