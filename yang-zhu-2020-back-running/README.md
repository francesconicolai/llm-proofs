# Global Uniqueness in Yang and Zhu (2020)

This note resolves an open question in Liyan Yang and Haoxiang Zhu (2020), "Back-Running: Seeking and Hiding Fundamental Information in Order Flows," *Review of Financial Studies* 33(4), 1484-1533.

After Proposition 5 (p. 1507), Yang and Zhu note that they were unable to prove analytically that a linear pure-strategy equilibrium and a linear mixed-strategy equilibrium do not coexist, or that the equilibrium is unique outside limiting parameter cases. The proof below establishes global uniqueness and non-coexistence within symmetric linear equilibria for all admissible parameters ($I \ge 1$ fundamental investors, $J \ge 1$ back-runners, $\theta = \sigma_\varepsilon^2 / \sigma_u^2 \ge 0$, $\eta = \sigma_U^2 / \sigma_u^2 > 0$).

For $I = 1$, back-runner symmetry is forced by their period-2 first-order conditions, so uniqueness holds across all linear equilibria. For $I > 1$, the result applies within symmetric linear equilibria.

## Main Result

Let $a = 1 - \frac{1}{I} \in [0, 1)$.

- If $J \le 2\theta(2 + a)$, there is a unique symmetric linear pure-strategy equilibrium and no linear mixed-strategy equilibrium for every $\eta > 0$.
- If $J > 2\theta(2 + a)$, let $k_* \in (0, 1)$ be the unique positive root of
  $$
  J(1 + ak)(1 - k) = (2 + a + ak)\big[k + 2\theta(1 + k)\big],
  $$
  set $r_* = \frac{k_*}{k_* + 2\theta(1 + k_*)}$, and define
  $$
  \eta_c = \frac{(1 + k_*)(1 - k_*)^2}{4k_*}\left[\frac{1}{1 + ak_*} + \frac{J r_*(1 + r_*)}{2}\right].
  $$
  Then the unique symmetric linear equilibrium is strictly pure for $\eta < \eta_c$, mixed ($\sigma_z > 0$) for $\eta > \eta_c$, and deterministic with period-1 indifference ($\sigma_z = 0$, weak SOC binding) at $\eta = \eta_c$.

When $I = 1$ ($a = 0$), this simplifies to $k_* = \frac{J - 4\theta}{J + 2 + 4\theta}$ and $\eta_c = \left(\frac{J + 1}{J + 2 + 4\theta}\right)^2\left(\frac{2(1 + 4\theta)}{J - 4\theta} - \frac{4\theta}{J}\right)$, matching the boundary of Proposition 3 (eq. 58).

## Proof

### 1. Reduction to one equation and the SOC bound

Define $k \equiv \frac{\beta_1^2 \Sigma_0}{\sigma_u^2}$ in a pure-strategy equilibrium (and $S \equiv \frac{\beta_1^2 \Sigma_0 + I\sigma_z^2}{\sigma_u^2}$ in a mixed-strategy equilibrium). Introduce $L = 1 + k$, $D = 1 + ak$, and
$$
q = \frac{1}{1 + ak}, \qquad s = 1 - q = \frac{ak}{1 + ak}, \qquad r = \frac{k}{k + 2\theta(1 + k)}, \qquad y = Jr, \qquad w = \frac{y - s}{2 + y - s}.
$$

In a symmetric pure-strategy equilibrium (Proposition 2), the period-1 expected profit is quadratic in $x_{1,i}$ with coefficients $-A x_{1,i}^2 + B_0 f_i x_{1,i}$, where $A = \lambda_1 - \lambda_2 C_I^2$ and $B_0 = 1 - C_I$. The FOC is $\beta_1 = \frac{1 - C_I}{2(\lambda_1 - \lambda_2 C_I^2)}$. Since $\lambda_2 > 0$ and the period-1 SOC $A > 0$ force $\lambda_1 > 0$ and $\beta_1 > 0$, substituting the FOC into the SOC reduces $A > 0$ to $C_I < 1$.

Because $\lambda_2$ factors out of $\beta_2$, $\delta$, and $\beta_x$ in equations (42)-(44), eliminating $\lambda_2$ via the FOC and period-2 pricing equation (40) forces $k \in (0, 1)$ and reduces the entire pure-strategy system to
$$
\eta = F(k) \equiv \frac{k(1 + k)(1 - k)^2 B}{2(k + w)^2}, \qquad B \equiv 2q + y(1 + r),
$$
while the SOC $C_I < 1$ reduces to
$$
w(k) < k \iff q + y < \frac{L}{1 - k} \iff J(1 + ak)(1 - k) < (2 + a + ak)\big[k + 2\theta(1 + k)\big].
$$

In a symmetric mixed-strategy equilibrium (Proposition 1), equating equations (28) and (29) reduces to $w(S) = S$, which has a positive root $S = k_* \in (0, 1)$ if and only if $J > 2\theta(2 + a)$. Equation (30) then yields $\sigma_z^2 > 0$ if and only if $\eta > F(k_*) = \eta_c$.

### 2. Monotonicity on the admissible domain

**Lemma.** For fixed $I \ge 1$, $J \ge 1$, and $\theta \ge 0$, $F'(k) < 0$ at every $k \in (0, 1)$ satisfying $w(k) \le k$.

*Proof.* Write $\dot{g} = k L g'(k)$. Since $a \in [0, 1)$, we have $q \ge \frac{1}{L}$ and $0 \le s \le \frac{k}{L} < \frac{1}{2}$. Direct differentiation gives
$$
\dot{q} = -Ls(1 - s), \qquad \dot{r} = r(1 - r), \qquad 2\dot{w} = (1 - w)^2\big[-Ls(1 - s) + y(1 - r)\big].
$$
Logarithmic differentiation of $F$ gives
$$
\frac{\dot{F}}{F} = -\frac{k(1 + 3k)}{1 - k} + \frac{-L(k - w) + (1 - w)^2\big[Ls(1 - s) - y(1 - r)\big]}{k + w} + \frac{\dot{B}}{B}.
$$

First bound $\dot{B}/B$. Since $\dot{B} = 2\dot{q} + y(1 - r)(1 + 2r)$, $\dot{q} \le 0$, and $(1 - r)(1 + 2r) \le \frac{9}{8}$,
$$
\frac{\dot{B}}{B} \le \frac{9}{8}\frac{y}{2q + y} \le \frac{9}{8}\frac{k(3 + k)}{2 + k + k^2} \le \frac{27k}{16},
$$
where the middle step uses $q + y \le \frac{L}{1 - k}$ (from $w \le k$) and $q \ge \frac{1}{L}$.

Next, since $J \ge 1$, we have $r \le y$, so $-y(1 - r) \le -y(1 - y)$. Substituting $y = s + \frac{2w}{1 - w}$ into the numerator of the middle term yields $(k + w)\frac{\dot{F}}{F} \le H(w)$, where
$$
H(w) = A(k + w) - L(k - w) + ks(1 - s)(1 - w)^2 - 2w(1 - 2s)(1 - w) + 4w^2, \qquad A = -\frac{k(1 + 3k)}{1 - k} + \frac{27k}{16}.
$$
The coefficient of $w^2$ in $H(w)$ is $6 - 4s + ks(1 - s) > 4 > 0$ (since $s < \frac{1}{2}$), so $H$ is strictly convex in $w$. It therefore suffices to check both endpoints of $w_0 \le w \le k$, where $w_0 = -\frac{s}{2 - s}$ corresponds to $y = 0$.

- *Lower endpoint ($w = w_0$):* Since $A = \frac{11k}{16} - \frac{4k^2}{1 - k} \le \frac{11k}{16}$, $0 < k + w_0 \le k$, $\frac{2 - 3s}{(2 - s)^2} \le \frac{1}{2}$, and $Ls \le k$,
  $$
  H(w_0) = A(k + w_0) - Lk + Ls\frac{2 - 3s}{(2 - s)^2} \le \frac{11k^2}{16} - (1 + k)k + \frac{k}{2} = -\frac{k(5k + 8)}{16} < 0.
  $$
- *Upper endpoint ($w = k$):* Since $s < \frac{1}{2}$, both $s(1 - s)$ and $-2k(1 - 2s)(1 - k)$ increase with $s$. Evaluating at $s = \frac{k}{L}$ gives
  $$
  H(k) \le -\frac{k P(k)}{8(1 - k)L^2}, \qquad P(k) = 99k^4 + 179k^3 + 45k^2 - 83k + 16.
  $$
  The identity
  $$
  11 P(k) = (10k - 3)^2(9k^2 + 25k + 19) + 189k^4 + 9k^3 + 14k^2 + 2k + 5 > 0
  $$
  shows $H(k) < 0$.

Since $k + w > 0$ and $H(w) < 0$ on $[w_0, k]$, we have $F'(k) < 0$. $\square$

### 3. Global uniqueness and non-coexistence

Since $F(1) = 0$ and $F'(k) < 0$ on the admissible interval:

- If $J \le 2\theta(2 + a)$ (so $\theta > 0$ and $w(k) < k$ for all $k \in (0, 1)$), $\lim_{k \to 0^+} F(k) = +\infty$, so $F$ maps $(0, 1)$ bijectively onto $(0, +\infty)$. There is a unique pure-strategy equilibrium and no mixed-strategy equilibrium.
- If $J > 2\theta(2 + a)$, the admissible pure-strategy interval is $(k_*, 1)$, which $F$ maps bijectively onto $(0, \eta_c)$. Thus a unique pure-strategy equilibrium exists if and only if $\eta < \eta_c$, and a unique mixed-strategy equilibrium exists if and only if $\eta > \eta_c$.

## Files

- [`note.tex`](note.tex): Standalone LaTeX version of this note.
- [`verify.py`](verify.py): SymPy script verifying the reduction to $F(k)$, the SOC equivalence $w(k) < k$, the boundary match $F(k_*) = \eta_c$, and the algebraic identities in the Lemma.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the core algebraic inequalities in the Lemma (zero `sorry`, Lean 4 core only).
