# Stochastic Vesting in Marinovic and Varas (2019)

**When CEO pay can respond after retirement**

This folder resolves an open problem in Ivan Marinovic and Felipe Varas (2019), "CEO Horizon, Optimal Pay Duration, and the Escalation of Short-Termism," *Journal of Finance* 74(4), 2011-2053 (Section V.A, p. 2024, footnote 4), also noted as open in Feng (2021, p. 38).

Marinovic and Varas fix a deterministic vesting schedule after retirement, yielding a quadratic incentive cost, and conjecture that the cost remains convex under stochastic vesting. This note solves the stochastic post-retirement problem at every finite sensitivity cap $b > 0$ and derives the sharp large-cap limit.

## 1. Reformulation via Normalized Marginal Utility

Reset the clock at retirement, with clawback length $0 < \tau < \infty$, discount rate $r > 0$, absolute risk aversion $\gamma > 0$, cash-flow volatility $\sigma > 0$, manipulation decay rate $\kappa \ge 0$, and cap $|\beta_t| \le b$. Set
$$
A = r + \kappa, \qquad H_u = \int_0^u e^{-At}\,dt, \qquad H = H_\tau, \qquad D = \int_0^\tau e^{-(r + 2\kappa)t}\,dt.
$$
The monetary cost of delivering retirement incentive promise $z$ is $K_b(z) = J_b(z) / (r\gamma)$, where
$$
J_b(z) = \inf_{\beta, v} \frac{\sigma^2}{2}\mathbb{E}\int_0^\tau e^{-rt}\beta_t^2\,dt, \qquad dz_t = \big[A z_t + \beta_t(\sigma v_t - 1)\big]\,dt + v_t\,dB_t, \qquad z_0 = z,\ z_\tau = 0.
$$

Changing variables to normalized marginal utility $Y_t = W_t / W_0$ and $U_t = Y_t \beta_t$ gives
$$
Y_t = 1 - \sigma\int_0^t U_s\,dB_s, \qquad |U_t| \le b Y_t, \qquad d\mathbb{Q} = Y_\tau\,d\mathbb{P}.
$$
Under $\mathbb{Q}$, $B_t + \sigma\int_0^t \beta_s ds$ is Brownian, so the promise becomes **linear** in $(Y, U)$:
$$
z_t = \mathbb{E}_t^{\mathbb{Q}}\int_t^\tau e^{-A(s - t)}\beta_s\,ds, \qquad z = \mathbb{E}\int_0^\tau e^{-At} U_t\,dt = \mathbb{E}[Y_\tau G], \qquad G = -\sigma^{-1}\int_0^\tau e^{-At}\,dB_t.
$$
With the probability measure $\nu_\tau(dt) = r e^{-rt} dt + e^{-r\tau}\delta_\tau(dt)$ on $[0, \tau]$, Ito's formula for $-\log Y_t$ gives the convex entropy objective
$$
J(Y) = \int_{[0, \tau]} \mathbb{E}[-\log Y_t]\,\nu_\tau(dt) = \frac{\sigma^2}{2}\mathbb{E}\int_0^\tau e^{-rt}\beta_t^2\,dt.
$$

## 2. Main Results

**Theorem 1 (Existence, uniqueness, and strong convexity).** For fixed $b, \tau > 0$, every feasible promise $z \in [-bH, bH]$ has a unique minimizing slope up to $dt d\mathbb{P}$-null sets. The cost $J_b$ is even and strongly convex (for any two feasible densities $Y^1, Y^2$ with promises $z_1, z_2$, mixing weight $a \in (0, 1)$, and $M = \max(Y_\tau^1, Y_\tau^2)$, the midpoint gap is at least $\frac{e^{-r\tau}a(1 - a)}{2C}(z_1 - z_2)^2$ by the curvature of $-\log$ and Cauchy-Schwarz). For $z \ge 0$, the minimizing slope is nonnegative and is recovered by a one-dimensional dyadic backward recursion.

**Theorem 2 (Implementation and strict improvement).** At the optimal continuation for $z \ge 0$, the promise exposure satisfies $v_t \le 0$ almost everywhere (since $z_t = Z_{\tau - t}(p e^{-\kappa t} Y_t)$ is a nondecreasing Lipschitz function of $Y_t$, giving $\mathbb{E}\int v_t^2 dt \le L \mathbb{E}\int (-\sigma v_t Y_t \beta_t) dt$). For any off-path manipulation stock difference $M_t = m_0' e^{-\kappa t}$, the shifted process $R_t = Y_t e^{\theta z_t M_t}$ has drift
$$
D_t = r\theta z_t M_t + \theta^2 M_t^2\left(\frac{1}{2}v_t^2 - \frac{v_t}{\sigma}\right) \ge r\theta z_t M_t,
$$
so replacing deterministic vesting with the optimal stochastic continuation preserves all pre-retirement incentive constraints. Moreover, for every interior promise $0 < z < bH$, perturbing the optimal deterministic slope $d_t = \min(b, k e^{-\kappa t})$ to the density mixture $\frac{1}{2}(Y^{d + \epsilon h} + Y^{d - \epsilon h})$ delivers the same promise $z$ at a strictly lower cost of $-\frac{1}{2}\epsilon^2\sigma^4\int\left(\int_0^t d_s h_s ds\right)^2 \nu_\tau(dt) + O(\epsilon^4) < 0$.

**Theorem 3 (Sharp large-cap limit).** For fixed $z > 0$ and $\tau > 0$,
$$
\lim_{b \to \infty} b\,r\gamma K_b(z) = \frac{z}{H} = \frac{z(r + \kappa)}{1 - e^{-(r + \kappa)\tau}}, \qquad \lim_{b \to \infty} b\,r\gamma (V_* - V_b) = e^{-rT}\frac{z_*}{H},
$$
where $V_*$ is the no-manipulation benchmark value. The upper bound is attained by mixing the zero and capped densities ($Y_t = 1 - w + w E_t^b$ with $w = z / (bH)$, costing at most $-\log(1 - w) \sim z / (bH)$). The matching lower bound follows from a stopping-time argument on $f(y) = y - 1 - \log y \ge 0$ at $K = b^{1/8}$.

*Caveat:* The limiting cost vanishes because the model allows arbitrarily negative pay (no limited-liability floor).

## 3. Numerical Bounds (Figure 1 Parameters)

For $r = 0.1, \gamma = 1, \sigma = 2, \kappa = 0.3, \theta = 0.4, \tau = 5$, and $z = z_* \approx 0.17857143$, deterministic vesting costs $K_{\text{det}}(z) \approx 0.46033$. Analytical upper and lower bounds from [`vesting_bounds.py`](vesting_bounds.py):

| Cap $b$ | Lower bound | Upper bound | Leading term $z / (r\gamma b H)$ | Minimum saving |
| --: | --: | --: | --: | --: |
| 2 | 0.14435 | 0.32739 | 0.41304 | 28% |
| 5 | 0.10791 | 0.15173 | 0.16522 | 67% |
| 10 | 0.06531 | 0.07925 | 0.08261 | 82% |
| 20 | 0.03570 | 0.04047 | 0.04130 | 91% |
| 50 | 0.01526 | 0.01639 | 0.01652 | 96% |
| 100 | 0.00785 | 0.00823 | 0.00826 | 98% |

## Files

- [`note.tex`](note.tex): Complete 9-page LaTeX research note.
- [`vesting_bounds.py`](vesting_bounds.py): Standard-library Python script reproducing the analytical lower and upper cost bounds.
- [`validate.py`](validate.py): High-precision (`mpmath` + `scipy`) independent check of the bounds.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the core algebraic inequalities (drift bound, mixture feasibility, and quadratic optimality).
