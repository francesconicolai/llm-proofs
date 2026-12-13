# Existence of Momentum Equilibrium in Hong and Stein (1999)

This folder contains a proof characterizing stationary equilibrium existence for arbitrary parameters in Harrison Hong and Jeremy Stein (1999), "A Unified Theory of Underreaction, Momentum Trading, and Overreaction in Asset Markets," *Journal of Finance* 54(6), 2143-2184.

## Main Result

Let $j \ge 1$ be the momentum traders' holding horizon, $z \ge 3$ be the number of equal information-diffusion periods, and $\gamma > 0$ be aggregate risk tolerance (with dividend shock variance $\sigma^2 > 0$). Under the strict root test of Appendix A (all roots of $A_\phi(w) = 1 - \phi w + \phi w^{j+1}$ outside the closed unit disk):

- A stationary equilibrium exists for **every** finite $\gamma > 0$ if and only if
  $$2(j + 2) \nmid z.$$
- Whenever $2(j + 2) \mid z$, there is a finite upper bound $\Gamma_{j,z} > 0$ such that a strict equilibrium exists for every $0 < \gamma < \Gamma_{j,z}$ and none exists for $\gamma > \Gamma_{j,z}$.
- For the smallest exception ($j = 1, z = 6$), the exact strict existence condition is
  $$0 < \gamma < \frac{7}{12}\sigma^2.$$

## Proof Sketch

1. **Exact positive stability boundary.** Writing $n = j + 2$, the first unit-circle root of $A_\phi(w) = 1 - \phi w + \phi w^{n-1}$ as $\phi$ increases from $0$ occurs at
   $$\phi_{\max} = \beta = \frac{1}{2\cos(\pi / n)}, \qquad \theta = \frac{\pi}{n}.$$
   All crossings of the unit circle move inward, so the positive stability interval is $(0, \beta)$ (and contrarian equilibria $\phi \le 0$ are excluded by positivity of the impulse-sum recursion $b_t > 0$).
2. **Non-divisible case ($2n \nmid z$).** The spectral loading of the momentum forecasting covariance $c(\phi) = \operatorname{Cov}(r_{t-1}, \sum_{k=1}^j r_{t+k})$ at frequency $\theta = \pi / n$ is
   $$K(\theta) = \sum_{k=2}^{n-1} \cos(k\theta) = -\cos\theta < 0.$$
   When $2n \nmid z$, the news filter $M_z(e^{i\theta}) = \sum_{k=0}^{z-1} e^{ik\theta}$ is nonzero at $\theta$, so $c(\phi) \to -\infty$ as $\phi \uparrow \beta$. Since $c(0) > 0$, the equilibrium residual $\phi D(\phi) - (\gamma z^2 / \sigma^2) c(\phi)$ changes sign on $(0, \beta)$ for every $\gamma > 0$.
3. **Divisible case ($2n \mid z$).** When $z = 2nm$, $M_z(e^{\pm i\theta}) = 0$ cancels the critical poles at $\phi = \beta$, keeping variances uniformly bounded ($a \le 2z$). Grouping frequencies $t_\ell = t + \ell\pi/n$ that share $|M_m(e^{2int})|^2$ and certifying a single scalar inequality $f(x) \ge 2(1 - x) + x/100$ via exact rational Bernstein bounds yields the uniform lower bound
   $$c(\phi) \ge \frac{jz}{100} \qquad \text{for all } \phi \in [0, \beta].$$
   Hence $G(\phi) = \frac{\sigma^2}{z^2}\frac{\phi D(\phi)}{c(\phi)}$ extends continuously to $[0, \beta]$ and attains a finite maximum $\Gamma_{j,z}$.
4. **Robustness and boundary convention.** Allowing pole cancellation at $\phi = \beta$ admits the endpoint $\gamma = G(\beta)$ (and adding an independent resonant Gaussian cycle $Z_t$ at frequency $\theta$ restores existence for all $\gamma > 0$). Any small perturbation $M_z + \eta H$ with $H(e^{i\theta}) \neq 0$ restores strict existence with $1 - \phi_\eta / \beta \sim \frac{2|H(e^{i\theta})|^2}{ns}\eta^2$.

## Files

- [`note.tex`](note.tex): Complete 10-page LaTeX research note with full proofs, benchmark calibration checks (Table AII), boundary analysis, and perturbation asymptotics.
- [`verify.py`](verify.py): Rational-arithmetic verification of the 79 Bernstein certificate inequalities in Section 6 and the closed-form $j = 1, z = 6$ cutoff $\gamma < \frac{7}{12}\sigma^2$.
