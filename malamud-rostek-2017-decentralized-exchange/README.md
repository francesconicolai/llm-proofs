# When Two Dealers Are Too Many: Finite Demand and Limiting Prices in Decentralized Exchange

This folder contains a counterexample to Theorem 1(iii) of Semyon Malamud and Marzena Rostek (2017), "Decentralized Exchange," *American Economic Review* 107(11), 3320-3362, an exact combinatorial existence and uniqueness criterion for regular linear equilibria, a characterization of the limiting market when demand slopes diverge, and an exact three-venue triangle equilibrium with persistent price differences.

## 1. Two-Line Counterexample to Theorem 1(iii)

Consider two venues $A$ and $B$ listing the same risky asset, one local trader on each venue ($D = \mathrm{diag}(d_A, d_B) \succ 0$), and two dealers trading on both venues ($S_1, S_2 \succ 0$). Each venue has three participants, satisfying all participation assumptions in Malamud and Rostek (2017).

With $a_i > 0$ denoting dealer $i$'s risk aversion times payoff variance, equations (12) and (15) of Malamud and Rostek (2017) give

$$
S_i^{-1} = a_i \mathbf{1}\mathbf{1}^\top + (S_j + D)^{-1}, \qquad \{i, j\} = \{1, 2\}.
$$

For the zero-risk spread portfolio $u = (1, -1)^\top$, we have $\mathbf{1}^\top u = 0$. Since $D \succ 0$, adding the locals' depth strictly lowers inverse depth on $u$:

$$
u^\top S_1^{-1} u = u^\top (S_2 + D)^{-1} u < u^\top S_2^{-1} u = u^\top (S_1 + D)^{-1} u < u^\top S_1^{-1} u,
$$

a contradiction for *every* positive vector of risk aversions and every positive payoff variance.

Under the perturbed covariance $A_i + \varepsilon I$ ($\varepsilon \downarrow 0$) with unit risk aversions and variance, the local slope converges to $\ell_\varepsilon \to \frac{2}{3}$ while the dealer spread slope diverges as $s_\varepsilon \sim \sqrt{2 / (3\varepsilon)}$, so the Moore-Penrose pseudoinverse fails to pass to the limit (leaving a residual of $3/2$ on the spread direction).

---

## 2. Exact Existence, Uniqueness, and Limiting Market

For each underlying asset $k$ and venue subset $B$ with $|B| \ge 2$, let $N_{ik}$ be the venues where trader $i$ accesses asset $k$ and define

$$
h_k(B) = \sum_i \big(|N_{ik} \cap B| - 1\big)_+.
$$

- **Theorem 1 (Combinatorial existence and uniqueness).** A regular solution ($S_i \succ 0$) to the price-impact system exists if and only if, for every asset $k$ and every venue subset $B$ with $|B| \ge 2$,

$$
h_k(B) < 2(|B| - 1).
$$

  Whenever it exists, the regular solution is globally unique, and simultaneous slope iteration converges to it from any positive definite starting tuple.
- **Theorem 2 (General subspace criterion).** For arbitrary $A_i \succeq 0$ with $K_i = E_i \ker A_i$, a regular solution exists if and only if $f(W) \equiv \sum_i \dim(W \cap K_i) - 2\dim W < 0$ for every nonzero subspace $W \subseteq \mathbb{R}^m$.
- **Proposition 1 (Pseudoinverse convention).** A positive semidefinite solution under Moore-Penrose inverses exists if and only if combining copies with identical participant sets passes Theorem 1.
- **Theorem 3 (Limiting prices as $\varepsilon \downarrow 0$).** For each asset $k$, there is a unique coarsest partition $\mathcal{B}_k$ maximizing

$$
\sum_{B \in \mathcal{B}_k} \big[h_k(B) - 2(|B| - 1)\big].
$$

  Combining each block into a single venue yields a market that passes Theorem 1, and its unique regular solution gives the limiting price impacts, prices, and block totals as $\varepsilon \downarrow 0$ independently of the positive definite perturbation $H_i$.

| Dealer network (one asset) | $h_k(B)$ for all venues | $2(\|B\| - 1)$ | Regular solution |
| :-- | :-: | :-: | :-: |
| Two venues, one dealer | 1 | 2 | Yes |
| Two venues, two dealers | 2 | 2 | No |
| Triangle, one dealer per pair | 3 | 4 | Yes |
| Four venues, one dealer per pair (6 dealers) | 6 | 6 | No |
| Four venues, one all-venue dealer + two locals each | 3 | 6 | Yes |

---

## 3. Exact Three-Venue Triangle with Persistent Price Differences

With three venues $A, B, C$, one dealer per edge ($\alpha_{\mathrm{dealer}} = 4/13$), and one local per venue ($\alpha_{\mathrm{local}} = 5/7$), the exact regular equilibrium is

$$
S_{\mathrm{local}} = 1, \qquad S_{\mathrm{dealer}} = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}, \qquad T = 6I - \mathbf{1}\mathbf{1}^\top, \qquad P = T^{-1} = \frac{1}{6}I + \frac{1}{18}\mathbf{1}\mathbf{1}^\top,
$$

with $\Lambda_{\mathrm{local}} = \frac{2}{7}$ and $\Lambda_{\mathrm{dealer}} = \frac{1}{39}\begin{pmatrix} 14 & 1 \\ 1 & 14 \end{pmatrix}$. Giving local $A$ one unit of endowment yields persistent price dispersion

$$
p_A - p_B = p_A - p_C = -\frac{5}{42}, \qquad p_B = p_C.
$$

---

## Files

- [`Decentralized_Exchange.tex`](Decentralized_Exchange.tex): Complete 12-page LaTeX research note with all proofs, subspace arguments, pseudoinverse classification, and limiting-market theorem.
- [`verify.py`](verify.py): Python verification of the network subset tests, exact rational three-venue triangle solution, perturbed four-trader convergence table, and two-asset correlated-payoffs limit.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the $2 \times 2$ counterexample to Theorem 1(iii), the exact three-venue triangle equilibrium and price gap $-5/42$, the limiting scalar slope $2/3$ and residual $3/2$, and the network existence counts (zero `sorry`, Lean 4 core only).
