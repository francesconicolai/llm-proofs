# Joint Consistency of Interest-Rate Derivatives and Impossibility of Local Arbitrage Certification

This folder contains a disproof of Proposition 1 of Cousin, Deleplace, and Misko (2022, *Risks* 10, 232), a proof of the three-smile positive-variation theorem (extended to negative rates), a finite decision-tree characterization of joint consistency for bond-linear interest-rate derivatives, an explicit 12-quote minimal ATM swaption obstruction, and an impossibility theorem showing that no fixed subpanel size suffices to certify absence of arbitrage.

## 1. Disproof of Proposition 1 of Cousin, Deleplace, and Misko (2022)

Cousin, Deleplace, and Misko (2022, Proposition 1) claim that nonnegative premiums, strike monotonicity/convexity, and the triangle inequality $Z(K) \le X(K) + Y(K)$ across tenor splits are both necessary and sufficient for an arbitrage-free swaption cube. Sufficiency is false under physical single-curve conventions.

Consider two payer swaptions expiring at year 1: $X(k)$ on years 1-2 and $Z(k)$ on years 1-3, with year-1 discount bonds $p = P(1, 2) > 0$ and $q = P(1, 3) > 0$. For any $k \ge 0$,

$$
\big[1 - (1 + k)p - (2 + k)q\big]^+ \le \big[1 - (1 + k)p\big]^+,
$$

which implies $Z(1 + k) \le X(k)$ even if rates can be negative.

With a flat $F = 4\%$ curve ($D_j = 1.04^{-j}$), assign the year 1-2 rate equal mass on $3.5\%$ and $4.5\%$, assign the year 2-3 rate mass $29/30$ at $0\%$ and $1/30$ at $120\%$ (both means equal $4\%$), and define $Z(K) = X(K) + Y(K)$. Every published condition holds with equality, yet on $\$100\text{m}$ notional:

| Instrument | Premium on $\$100\text{m}$ |
| :-- | --: |
| 1Y into 1Y payer, strike 4% ($X(0.04)$) | $\$231{,}139.05$ |
| 1Y into 2Y payer, strike 104% ($Z(1.04)$) | $\$474{,}131.39$ |
| **Violation of $Z(1.04) \le X(0.04)$** | **$\$242{,}992.34$** |

---

## 2. Three-Smile Characterization (Theorem 1)

On three consecutive annual dates with arbitrary $D_1, D_2, D_3 > 0$, define for $k > -1$

$$
H_k(t) = t\left[Z\!\left(\frac{1 + k}{t} - 1\right) - X\!\left(\frac{2 + k}{t} - 2\right)\right], \qquad H_k(0) = 0.
$$

Subject to marginal validity of the three smiles, a common arbitrage-free model (allowing negative rates) exists if and only if

$$
Y(k) \ge \mathrm{Var}^+(H_k) \qquad \forall k > -1,
$$

where $\mathrm{Var}^+$ is the positive variation over finite increasing partitions starting at $0$. Under the date-1 portfolio measure ($N = D_1 + D_2$, $U = p/(1 + p)$, $V = (p + q)/(1 + p)$), the common increasing-quantile coupling minimizes $\mathbb{E}[((2 + k)U - (1 + k)V)^+]$ simultaneously for every strike $k$, and Strassen's theorem constructs the date-2 transition kernel from $W_* = V/U - 1$ to $W = P(2, 3)$.

---

## 3. Exact Finite Decision-Tree Test (Theorem 2)

For any finite collection of bond-linear rights (physical European and Bermudan swaptions, bond options, simple in-advance caplets, aggregate caps/floors, forward-starting swaptions) on dates $0 = t_0 < t_1 < \dots < t_n$, branch at each date on the exercise/continue patterns of all exercisable rights. Let $m_h \ge 0$ be the time-zero state price of history $h$ at date $i$, and $M_h(j) = \sum_{g \succeq h,\ \mathrm{date}(g) = j} m_g$.

A common arbitrage-free pricing model exists if and only if there exist masses $m_h \ge 0$ satisfying:

1. **Initial curve:** $\sum_{h \text{ at } i} m_h = D_i$ for all $i$.
2. **Strictly positive one-step discounts:** $m_h > 0 \iff M_h(i + 1) > 0$ for all $i < n$.
3. **Optimal exercise:** At every exercise/continue node, $G_h^r = \sum_{j \ge i} c_{ij}^r M_h(j)$ satisfies $G_h^r \ge B_h^r$ on exercise branches and $G_h^r \le B_h^r$ on continue branches, where $B_h^r = \sum_{g \text{ child of } h} V_g^r$.
4. **Quoted intervals:** $b_a \le \sum_r w_{ar} V_{\mathrm{root}}^r \le a_a$ for each quote $a$.

Linear programming duality eliminates the latent state prices, and Theorem 3 extends the test to infinitely many strikes on a finite calendar via vanishing wing caplets.

---

## 4. A Minimal 12-Quote ATM Obstruction

For swaps with additive marks $S_{ij} + S_{jk} = S_{ik}$ at a common strike, let $q_{ij} = (C_{ij} + P_{ij})/2$ ($= C_{ij}$ at the money). Combining the five-point pentagonal cut inequality at date 3 (for groups $A = \{3, 4, 5\}$ and $B = \{6, 7\}$, where every threshold cut has excess $(a - b)(a - b - 1) \ge 0$) with conditional Jensen transport across expiries ($|q_{rj} - q_{ri}| \le d_{ij}^r \le d_{ij}^t \le q_{ij}$) yields the necessary no-arbitrage inequality

$$
q_{34} + q_{35} + q_{15} + q_{27} \le q_{14} + q_{26} + \sum_{i=3}^{5}\sum_{j=6}^{7} q_{ij}.
$$

On a flat $4\%$ annual curve ($D_i = 1.04^{-i}$), quote the 12 ATM payer premiums in basis points of notional:

| Quoted pairs | Count | Premium each (bp) | Subtotal (bp) |
| :-- | --: | --: | --: |
| $34,\ 35,\ 15,\ 27$ | 4 | 22 | 88 |
| $14,\ 26$ | 2 | 2 | 4 |
| $36,\ 37,\ 46,\ 47,\ 56,\ 57$ | 6 | 12 | 72 |

The inequality demands $88 \le 76$, a 12 bp contradiction ($\$120{,}000$ on $\$100\text{m}$ per pair), so no arbitrage-free model exists even with negative rates. Yet **every 11-quote subset** admits a strictly positive-rate model (verified explicitly via cut constructions in [`verify.py`](verify.py)), and the minimum uniform adjustment restoring joint feasibility is exactly $1\text{ bp}$ (prices $21, 3, 13\text{ bp}$).

---

## 5. Impossibility of Local Arbitrage Certification (Theorem 4)

**Theorem 4.** For every integer $L \ge 1$, there exists a finite calendar, a flat positive discount curve, and strictly positive ATM payer premiums such that:

- Every subpanel of at most $L$ quotes admits a common arbitrage-free model with strictly positive rates.
- The entire panel admits no common arbitrage-free model, even allowing negative rates.

*Proof sketch.* Take $m = 2L$, create $2m + 1$ later dates partitioned into groups of sizes $m + 1$ and $m$, and prepend $2m + 1$ anchor dates (one copy of each label). Set unscaled distances $p_{ij} = \epsilon$ (same label), $1 + \epsilon$ (distinct labels, same group), and $1 - 1/m + \epsilon$ (different groups), with $0 < \epsilon < \frac{1}{m(m + 1)}$. Any $L$ quotes touch at most $2L = m$ labels and are realized by a random balanced cut plus $\epsilon/2$ singletons (scaled down to preserve strictly positive rates). On the full panel, transporting within-group distances via the anchor dates gives within-group sum $\ge m^2$, whereas the $(m + 1, m)$ hypermetric inequality bounds it by the across-group sum

$$
m(m + 1)\left(1 - \frac{1}{m} + \epsilon\right) = m^2 - 1 + m(m + 1)\epsilon < m^2,
$$

a contradiction. $\square$

---

## Files

- [`Joint_Rates.tex`](Joint_Rates.tex): Complete 13-page LaTeX research note with all proofs, multi-curve extension, nonlinear convex-hull recursion (Theorem 5), and exact cut certificates.
- [`Swaption_Triangles.tex`](Swaption_Triangles.tex): Companion LaTeX note with the ATM and cross-strike counterexamples, whole-cube extensions, and QuantLib bilinear-interpolation experiment.
- [`verify.py`](verify.py): Standard-library exact-rational Python verification of the same-expiry counterexample, 240 three-smile permutation tests, 32 five-point cuts, and all 13 cut certificates (1 bp repair + all 12 eleven-quote deletions, including strict positivity of rates $b_i > b_{i+1} > 0$).
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of same-expiry payer dominance, the Proposition 1 counterexample, the general $(m + 1, m)$ hypermetric cut inequality, the 12-quote contradiction and 1 bp repair bound, Theorem 4's impossibility inequality for all $m \ge 1$, and all 13 exact cut certificates (zero `sorry`, Lean 4 core only).
