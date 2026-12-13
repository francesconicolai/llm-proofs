# When Does a Momentum Equilibrium Exist?

**A divisibility condition in the Hong and Stein (1999) model**

Suppose a momentum trader holds a position for one period. When fundamental news takes five periods to diffuse, a stationary equilibrium exists for any finite positive risk tolerance. At six periods, equilibrium disappears above a finite cutoff. At seven periods, it exists again for every finite risk tolerance.

Hong and Stein (1999, pp. 2152-2153 and 2171-2172) establish existence for sufficiently small risk tolerance, and Footnote 18 reports numerical difficulties when both risk tolerance and the diffusion length are large. This note characterizes the holding horizons $j \ge 1$ and equal diffusion lengths $z \ge 3$ for which their baseline model admits a stationary equilibrium at *every* finite positive risk tolerance.

> **Answer.** Under the strict root test of Appendix A, a stationary equilibrium exists for every finite positive risk tolerance if and only if
> $$2(j + 2) \nmid z.$$
> If $z$ is a multiple of $2(j + 2)$, the set of admissible positive risk tolerances is bounded.

### The smallest exception

Using unit dividend shock variance ($\sigma^2 = 1$), the paper's normalization of newswatcher demand, and aggregate risk tolerance $\gamma = 1$ in the final columns:

| $j$ | $z$ | Admissible $\gamma$ | Roots at $\gamma = 1$ | Momentum slope $\phi$ |
| :-: | :-: | :-: | :-: | :-- |
| 1 | 5 | $(0, \infty)$ | 1 | $0.8174054110$ |
| 1 | 6 | $(0, 7/12)$ | 0 | No strict equilibrium |
| 1 | 7 | $(0, \infty)$ | 1 | $0.8325292267$ |

The critical price cycle lasts $2(j + 2)$ periods. Equal diffusion over an integer number of cycles removes that frequency from the news process. Ordinarily that frequency makes trend following unprofitable as feedback approaches instability.

---

## 1. Model and Equilibrium Equation

Write $R_t = P_t - P_{t-1}$. In Hong and Stein's steady state, the momentum order is $\phi R_{t-1}$ up to a constant, and a cohort entering at $t$ exits at $t + j$. Differencing their equation (5) and relabeling innovations by the date when diffusion begins gives
$$R_t = \frac{\sigma}{z}\sum_{k=0}^{z-1}\epsilon_{t-k} + \phi(R_{t-1} - R_{t-j-1}), \qquad \epsilon_t \ \text{iid}\ N(0, 1). \tag{1}$$
Here $\sigma^2 > 0$ is the variance of the dividend innovation, newswatcher price impact is normalized to $1$, and the supply constant drops out. For integer $j \ge 1$, set
$$n = j + 2, \qquad M_\ell(w) = \sum_{k=0}^{\ell-1} w^k, \qquad A_\phi(w) = 1 - \phi w + \phi w^{n-1}.$$
A *strict* solution requires all roots of $A_\phi$ to lie outside the closed unit disk, as in Appendix A, equation (A9). Normalize $r_t = z R_t / \sigma$; its transfer function from $\epsilon$ is $M_z / A_\phi$.

### Forecasting signal and payoff

In normalized units the forecasting signal and holding-period payoff are
$$X = r_{t-1}, \qquad Y = \sum_{k=1}^{j} r_{t+k}.$$
Define
$$a_k = \operatorname{Cov}(r_t, r_{t-k}), \qquad a = a_0, \qquad c = \sum_{k=2}^{j+1} a_k, \qquad v = j a + 2\sum_{k=1}^{j-1}(j - k)a_k.$$
Then $c = \operatorname{Cov}(X, Y)$, $v = \operatorname{Var}(Y)$, and $D = av - c^2 > 0$ (the last shock $\epsilon_{t+j}$ has unit loading in $Y$ and is independent of $X$). By Gaussian regression, the conditional variance in original units is $(\sigma^2 / z^2) D / a$. CARA demand in equation (7) of Hong and Stein (1999) gives
$$\phi D = g c, \qquad g = \frac{\gamma z^2}{\sigma^2}. \tag{2}$$

For $z = 1, 2$, $c(0) = 0$ and zero trading solves (2) at every $\gamma$. For $z \ge 3$, $c(0) = \sum_{k=2}^{j+1} (z - k)_+ > 0$. The rest of this note takes $z \ge 3$.

---

## 2. Main Existence Theorem

Let $\theta = \pi / n$, $\beta = 1 / (2\cos\theta)$, and $\zeta = e^{i\theta}$. Define
$$G(\phi) = \frac{\sigma^2}{z^2}\frac{\phi D(\phi)}{c(\phi)} \qquad \text{when } c(\phi) > 0.$$

**Theorem.** Under (1), (2), and the strict root test, every equilibrium has $0 < \phi < \beta$.
- If $2n \nmid z$, a solution exists for every $0 < \gamma < \infty$.
- If $2n \mid z$, then $c$ stays strictly positive and $G$ extends continuously to $[0, \beta]$ with $G(0) = 0$. Define
  $$\Gamma_{j,z} = \max\big\{G(u) \mid u = \beta \text{ or } 0 < u < \beta,\ G'(u) = 0\big\}. \tag{3}$$
  This maximum is finite and strictly positive over a finite set. A strict solution exists for every $0 < \gamma < \Gamma_{j,z}$ and none exists for $\gamma > \Gamma_{j,z}$. At $\gamma = \Gamma_{j,z}$, a strict solution exists if and only if an interior critical point attains the maximum.

### Proof of the stability interval

Put $B(w) = w - w^{n-1}$. A unit root requires $B(e^{it})$ to be real and nonzero. Since
$$B(e^{it}) = -2i e^{int/2}\sin\!\left(\frac{(n - 2)t}{2}\right),$$
necessarily $w^n = -1$, and then $B(w) = 2\cos t$. The first crossing as $\phi$ increases from $0$ occurs at $\beta = 1 / (2\cos\theta)$, through $\zeta, \bar{\zeta}$.

No later crossing restores stability. At every crossing,
$$\operatorname{Re}\frac{w B'(w)}{B(w)} = \operatorname{Re}\!\left(1 - \frac{(n - 2)w^{n-2}}{1 - w^{n-2}}\right) = \frac{n}{2}.$$
All such roots are simple. Differentiating $\phi B(w) = 1$ along either real ray gives
$$\frac{d\log|w|}{d\log|\phi|} = -\operatorname{Re}\frac{B(w)}{w B'(w)} < 0,$$
so all crossings move inward. Stability holds near $0$ because $|\phi B(w)| < 1$ on the unit disk for $|\phi| < 1/2$. The full stability interval is $(-q_*, \beta)$, with $q_* = 1/2$ for odd $n$ and $q_* = \beta$ for even $n$. Section 4 excludes nonpositive equilibria.

### Proof when $2n \nmid z$

The spectral representation of the autocovariances gives
$$c(\phi) = \int_{-\pi}^{\pi} K(t)\left|\frac{M_z(e^{it})}{A_\phi(e^{it})}\right|^2 \frac{dt}{2\pi}, \qquad K(t) = \sum_{k=2}^{n-1}\cos(kt).$$
Pairing $k$ with $n - k$ in $\sum_{k=1}^{n-1}\cos(k\theta)$ gives $0$, so dropping $k = 1$ leaves $K(\pm\theta) = -\cos\theta < 0$. Because $\zeta$ has order $2n$, $2n \nmid z$ is equivalent to $M_z(\zeta) \neq 0$. As $\phi \uparrow \beta$, $|A_\phi(e^{it})| \le C(\beta - \phi + |t - \theta|)$ near $\theta$ (and likewise at $-\theta$), while the integrand remains bounded away from $\pm\theta$. Hence $c(\phi) \to -\infty$. The continuous residual $\phi D(\phi) - g c(\phi)$ is negative at $\phi = 0$ and positive at the first zero of $c$, proving existence for every $\gamma > 0$.

---

## 3. The Divisible Case ($2n \mid z$)

Suppose $z = 2nm$ for a positive integer $m$. On $|w| = 1$, the identity
$$A_\phi(w) + w^n \overline{A_\phi(w)} = 1 + w^n$$
implies $|1 + w^n| \le 2|A_\phi(w)|$. Since $M_z(w) = (1 + w^n) M_n(w) M_m(w^{2n})$,
$$\left|\frac{M_z(w)}{A_\phi(w)}\right|^2 \le 4\left|M_n(w) M_m(w^{2n})\right|^2, \qquad a \le 2z. \tag{4}$$
Dominated convergence gives the limit of every covariance at $\beta$, computed by canceling the two common roots. The reduced filter retains unit impact, so $D(\beta) > 0$.

Sections 5 and 6 establish the uniform lower bound
$$c(\phi) \ge \frac{jz}{100}, \qquad 0 \le \phi \le \beta. \tag{5}$$
Since $v \le j^2 a$, this implies $\Gamma_{j,z} \le 400\beta j \sigma^2 / z$. Section 4 shows that $G$ is rational and nonconstant, so its interior critical points form a finite set, completing the proof of (3).

### Closed-form cutoff for $j = 1, z = 6$

From the moment recursion (6) below,
$$a = v = 6 + 2\phi + 2\phi^2, \qquad c = 4 - \phi^3 + \phi^4, \qquad G(\phi) = \frac{\sigma^2 \phi}{36}\left(\frac{a^2}{c} - c\right).$$
Here $\beta = 1$. Putting $r = a / c$, we have $1 < r < 3$ on $[0, 1]$ (since $a \in [6, 10]$ and $c \ge 4 - 27/256$), $a' \ge 2$, and $c' \le 1$, so
$$\left(\frac{a^2}{c} - c\right)' = 2r a' - (r^2 + 1)c' \ge 4r - r^2 - 1 > 0.$$
Since $a(1) = 10$ and $c(1) = 4$, a strict equilibrium exists (and is unique) if and only if
$$0 < \gamma < \frac{7}{12}\sigma^2.$$

---

## 4. Moment Recursion and Exclusion of $\phi \le 0$

Let $h_i$ be the causal impulse coefficients of $1 / A_\phi$, set $b_t = 0$ for $t \le 0$, and define $b_t = \sum_{i=0}^{t-1}(t - i)h_i$ for $t > 0$. Then
$$b_t = t + \phi(b_{t-1} - b_{t-j-1}), \qquad t > 0.$$
With $u_t = M_z(L)\epsilon_t$, counting overlaps gives $\operatorname{Cov}(u_t, r_{t-k}) = b_{z-k}$ for $k \ge 0$. Taking covariances in (1) yields the linear system
$$a_k = b_{z-k} + \phi\big(a_{|k-1|} - a_{j+1-k}\big), \qquad 0 \le k \le j + 1. \tag{6}$$
For a homogeneous solution, the symmetric Toeplitz matrix $T = (a_{|i-k|})_{i,k=0}^{j}$ satisfies $T = F T F^\top$, where $F$ has first row $(\phi, 0, \dots, 0, -\phi)$ and unit subdiagonal. Stability gives $F^k \to 0$, so $T = 0$ and $a_{j+1} = 0$. The system is nonsingular on the stability interval, and all moments are rational functions of $\phi$.

### Ruling out contrarian equilibria ($\phi \le 0$)

Summing (6) from $k = 2$ to $j + 1$ gives
$$c = \sum_{k=2}^{j+1} b_{z-k} + \phi(a_j - a_0).$$
For $\phi = -q \le 0$, the last term is nonnegative. For $0 < t < n$, the first $t$ coefficients of $1/A_\phi$ are $(-q)^i$ with $q < 1$, so $b_t > 0$. For $t \ge n$, choose $Z = 2n\lceil t / (2n)\rceil$ and let $s_k$ be the impulse coefficients of $M_Z / A_\phi$. Since (4) holds at negative stable slopes as well, Cauchy-Schwarz yields
$$b_t = t - q\sum_{k=t-j-1}^{t-2} s_k \ge t - q\sqrt{2Zj}.$$
Here $Z \le 2t$ and $4q^2 j < n$ (from $q < 1/2$ for odd $n$, and from $q < \beta$ plus $n\sin^2(\pi/n) \le 2$ for even $n$). Hence $b_t > 0$, so $c > 0$ for $z \ge 3$ and (2) rules out $\phi \le 0$.

---

## 5. Uniform Covariance Bound ($c(\phi) \ge jz / 100$)

Take $z = 2nm$ and $0 \le \phi < \beta$, and write
$$H(t) = |M_n(e^{it})|^2, \qquad T(t) = \frac{|1 + e^{int}|^2}{|A_\phi(e^{it})|^2}.$$
By (4), $0 \le T \le 4$. For $0 \le t \le \pi / n$,
$$|A_\phi(e^{it})|^2 = 1 + 4\phi\sin\!\left(\frac{jt}{2}\right)\!\left(\phi\sin\!\left(\frac{jt}{2}\right) - \sin\!\left(\frac{nt}{2}\right)\right) \le 1,$$
so $T(t) \ge 4\cos^2(nt / 2)$ on $[0, \pi / n]$.

For $0 \le t \le \pi / (2n)$, put $t_\ell = t + \ell\pi / n$ ($\ell = 0, \dots, 2n - 1$) and
$$S(t) = \sum_{\ell=0}^{2n-1} K(t_\ell) T(t_\ell) H(t_\ell).$$
All terms share $|M_m(e^{2int})|^2$, and $\sum_\ell H(t_\ell) = 2n^2$. Since $K \ge -j$, the baseline lower bound is $S \ge -8jn^2$. We improve the two angles closest to $0$, with absolute angles $t$ and $\pi/n - t$ modulo $2\pi$.

For either angle write $y = \pi x / n$ with $x \in [0, 1]$. Since $s \mapsto \cos(\pi x\sqrt{s})$ is convex and decreasing on $[0, 1]$ and
$$\frac{4}{9} - \frac{1}{n - 2}\sum_{k=2}^{n-1}\frac{k^2}{n^2} = \frac{(n - 3)(2n + 3)}{18n^2} \ge 0,$$
Jensen's inequality gives $K(y) / j \ge \cos(2\pi x / 3) \equiv d(x)$. Also $H(y) \ge n^2 \operatorname{sinc}^2(\pi x / 2)$. Relative to $-4j H(y)$, the improvement is at least $4j n^2 f(x)$, where
$$f(x) = \operatorname{sinc}^2\!\left(\frac{\pi x}{2}\right)\!\left[1 + \min(d(x), 0) + \cos^2\!\left(\frac{\pi x}{2}\right)\max(d(x), 0)\right].$$
Section 6 certifies $f(x) \ge 2(1 - x) + x / 100$. Summing the improvements at $x$ and $1 - x$ gives $S(t) \ge 4j n^2 / 100$, so by evenness,
$$c = \int_{-\pi/(2n)}^{\pi/(2n)} S(t)\left|M_m(e^{2int})\right|^2 \frac{dt}{2\pi} \ge \frac{4j n^2}{100}\frac{m}{2n} = \frac{jz}{100}.$$
Continuity extends the bound to $\phi = \beta$. $\square$

---

## 6. Rational Bernstein Certificate

Set $u = 11x / 7$, $v = 44x / 21$, and define the degree-6 Taylor polynomials
$$S_6(u) = 1 - \frac{u^2}{6} + \frac{u^4}{120} - \frac{u^6}{5040}, \qquad C_6(u) = 1 - \frac{u^2}{2} + \frac{u^4}{24} - \frac{u^6}{720}.$$
Using $\pi < 22/7$, monotonicity of $\cos$ and $\operatorname{sinc}$ on $[0, \pi]$, and the alternating Taylor remainder, $\operatorname{sinc}(\pi x / 2) \ge S_6(u) > 0$, $\cos(\pi x / 2) \ge C_6(u)$, and $d(x) \ge C_6(v)$. Thus $f(x) - 2(1 - x)$ is bounded below by $x P(x)$ on $[0, 3/4]$ and by $Q(x)$ on $[3/4, 1]$, where
$$P(x) = \frac{S_6(u)^2\big(1 + C_6(v)C_6(u)^2\big) - 2(1 - x)}{x}, \qquad Q(x) = S_6(u)^2\big(1 + C_6(v)\big) - 2(1 - x).$$

Writing $p\big(l + (h - l)t\big) = \sum_{k=0}^{D} p_k t^k$, its Bernstein coefficients $B_i = \sum_{k=0}^{i} p_k \binom{i}{k} / \binom{D}{k}$ ($i = 0, \dots, D$) satisfy the following exact rational lower bounds (verified by [`verify.py`](verify.py)):

| $p$ | $[l, h]$ | Degree $D$ | Index of minimum | Certified lower bound |
| :-: | :-: | :-: | :-: | :-: |
| $P$ | $[0, 1/2]$ | 29 | 29 | $> 25/1000$ |
| $P$ | $[1/2, 3/4]$ | 29 | 6 | $> 11/1000$ |
| $Q$ | $[3/4, 1]$ | 18 | 3 | $> 110/1000$ |

Hence $P > 1/100$ on $[0, 3/4]$ and $Q > x/100$ on $[3/4, 1]$, completing the proof of (5). $\square$

---

## 7. Benchmark Calibration (Table AII)

Isolating all real roots of the reduced numerators $N_c$ and $N_{G'}$ in $(0, \beta)$ at the baseline $\gamma = 1/3$, $\sigma = 1/2$:

| $j$ | $z$ | Degrees $(N_c, N_{G'})$ | Zero of $c$ | Zero of $G'$ | $\phi$ at baseline |
| --: | --: | :-: | :-: | :-: | --: |
| 6 | 12 | 14, 46 | 0.52024115 | 0.53174619 | 0.44548643 |
| 12 | 12 | 16, 54 | 0.46085886 | 0.48724427 | 0.26053216 |
| 18 | 12 | 20, 70 | 0.45480909 | 0.48066369 | 0.20151943 |
| 12 | 27 | 31, 99 | 0.51262940 | 0.51275436 | 0.51035467 |
| 12 | 28 | 26, 78 | None | None | None |
| 12 | 29 | 33, 105 | 0.51262969 | 0.51275486 | 0.51057348 |

In every row with a zero of $c$, that zero precedes the unique zero of $G'$, proving global uniqueness for every finite $\gamma > 0$. For $j = 12, z = 28$, $G(\beta) \approx 0.4194330990\,\sigma^2$ ($\approx 0.10485827$ at $\sigma^2 = 1/4$). For $j = z = 12$, $\phi = 0.2605321575$ and $\operatorname{sd}(R_t) = 0.2027593395$, matching $0.2605$ and $0.2028$ in Table AII of Hong and Stein (1999).

---

## 8. Boundary Convention and Resonant Cycles

- **Fundamental shocks alone (pole cancellation):** When $2n \mid z$, canceling the critical pair in $M_z / A_\beta$ yields a causal stationary filter at $\phi = \beta$ with $\gamma = G(\beta)$. Under this convention, the admissible interval is $(0, \Gamma_{j,z}]$ (for $j = 1, z = 6$, $(1 + w + \dots + w^5) / (1 - w + w^2) = 1 + 2w + 2w^2 + w^3$ gives $a = 10, c = 4$, including $\gamma = 7\sigma^2 / 12$).
- **Adding an independent random cycle:** Adding $Z_t = U\cos(t\theta) + V\sin(t\theta)$ with $U, V \ \text{iid}\ N(0, s)$ independent of news satisfies $A_\beta(L) Z_t = 0$. With $d = \cos\theta$ and $h = |M_j(\zeta)|^2 = \cot^2(\theta/2)$, equation (2) becomes
  $$\beta\big[(a_* + s)(v_* + hs) - (c_* - ds)^2\big] = g(c_* - ds), \tag{7}$$
  which has a unique solution $s \in [0, c_*/d)$ for every $\gamma \ge G(\beta)$.

---

## 9. Robustness to Timing Perturbations

Replace $M_z$ in (1) by $W_\eta = M_z + \eta H$ with $H$ real, $H(1) = 0$, and $H(\zeta) \neq 0$, taking $2n \mid z$ and $\gamma > \Gamma_{j,z}$. For every sufficiently small $\eta \neq 0$, a strict equilibrium exists, and along any sequence of positive strict solutions $\phi_\eta$,
$$1 - \frac{\phi_\eta}{\beta} \sim \frac{2|H(\zeta)|^2}{n s}\eta^2, \tag{8}$$
where $s > 0$ solves (7). Near $\theta$, $A_\phi(e^{i(\theta + t)}) = e - iQt + O(t^2 + e|t|)$ with $e = 1 - \phi / \beta$ and $\operatorname{Re} Q = n / 2$; rescaling $t = eu$ shows the resonant peak contributes lag covariance $s\cos(k\theta)$ with $s = (2/n)|H(\zeta)|^2 \lim(\eta^2 / e)$, pinned down uniquely by (7).

---

## Files

- [`note.tex`](note.tex): Standalone LaTeX version of this note.
- [`verify.py`](verify.py): Exact rational verification of the 79 Bernstein inequalities in Section 6 and the $j = 1, z = 6$ closed-form cutoff.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the Jensen sum-of-squares induction, the $j = 1, z = 6$ moments and cutoff, and all 79 exact rational Bernstein inequalities in Section 6 (zero `sorry`, Lean 4 core only).
