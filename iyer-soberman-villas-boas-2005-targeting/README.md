# When Ad Targeting Reduces Profits and Only One Seller Adopts

**A correction to Proposition 7 and an asymmetric adoption extension of Iyer, Soberman, and Villas-Boas (2005)**

This folder corrects Proposition 7 of Ganesh Iyer, David Soberman, and J. Miguel Villas-Boas (2005), "The Targeting of Advertising," *Marketing Science* 24(3), 461-476, and solves the asymmetric adoption game combining their Section 3.4 investment model with their Section 3.5 partial consumer awareness model.

## 1. The Error in Proposition 7

Two symmetric firms $A$ and $B$ produce at zero marginal cost for a unit mass of consumers with reservation price $r = 1$. Each firm has loyal mass $h$, and the remaining $s = 1 - 2h$ are comparison shoppers. Prior to advertising, a fraction $\delta_h$ of loyals know their preferred firm and a fraction $\delta_s$ of shoppers know both firms. Advertising costs $A$ per unit mass reached. Firms choose prices without observing the rival's advertising decision, and prices can depend on a firm's own advertising decision.

Proposition 7 (p. 471, proof on p. 475) claims that firms always advertise to loyal consumers whenever $\delta_h < 1 - A/r$. That condition checks profitability at $p = r$, where incremental profit is $h[(1 - \delta_h)r - A] > 0$. At an arbitrary price $p$, however, the incremental profit from advertising to loyals is

$$
\Delta \pi_H(p) = h\big[(1 - \delta_h)p - A\big],
$$

which is positive if and only if $p > p_H \equiv \frac{A}{1 - \delta_h}$.

### Counterexample

Take $r = 1$, $A = 0.10$, $h = 0.10$, $s = 0.80$, $\delta_h = 0.80$, and $\delta_s = 0.60$. Here $\delta_h = 0.80 < 0.90 = 1 - A/r$, so Proposition 7 predicts 100% loyal advertising.

1. Since $p_H = \frac{0.10}{0.20} = 0.50$, any firm that always advertises to loyals can never charge below $0.50$.
2. A rival deviating to $p = 0.49$ and advertising only to shoppers wins all $0.80$ shoppers plus its $0.08$ informed loyals, earning

$$
\pi^{\mathrm{dev}} = 0.49 \times 0.88 - 0.08 = 0.3512.
$$

3. At the top of any symmetric equilibrium support (at most $p = 1$, winning no informed shoppers), profit cannot exceed

$$
\pi^{\max} = 0.10 + 0.32 - 0.09 = 0.33 < 0.3512.
$$

This contradiction disproves Proposition 7.

---

## 2. Corrected Symmetric Equilibrium and Profit Reversal

With $p_S = \frac{0.08}{0.32} = 0.25 < 0.50 = p_H$, the unique symmetric equilibrium under targeted advertising has three price regions: no advertising on $[z, 0.25)$, shopper-only advertising on $(0.25, 0.50)$, and both campaigns on $(0.50, 1]$.

Let $q = \mathrm{Pr}(\text{no shopper ad})$ and $V_T$ be equilibrium profit. Indifference at $p = 1$ and $p = 0.25$ gives

$$
V_T = 0.01 + 0.32 q = 0.25\big[0.08 + 0.48(1 - q)\big] = 0.14 - 0.12 q,
$$

yielding

$$
q = \frac{13}{44}, \qquad 1 - q = \frac{31}{44} \approx 70.45\%, \qquad V_T = \frac{23}{220} \approx 0.10455.
$$

Writing $T(p) = \mathrm{Pr}(P > p)$ and $B(p) = \max\{0.08p, 0.10p - 0.01\}$, the equilibrium tail is

$$
T(p) = \frac{V_T - 0.08p}{0.48p} \quad (z \le p \le 0.25), \qquad T(p) = \frac{V_T - B(p) + 0.08 - 0.32pq}{0.80p} \quad (0.25 \le p \le 1),
$$

with minimum price $z = \frac{V_T}{0.56} = \frac{115}{616} \approx 0.18669$ and loyal advertising probability $\mathrm{Pr}(a_H = 1) = T(0.50) = \frac{107}{440} \approx 24.32\%$. Firms advertise nearly three times as often to shoppers as to loyals.

Under **uniform advertising**, a campaign costs $0.10$ and reaches at most $0.34$ uninformed buyers, so $p_U = \frac{5}{17}$. Indifference at $p = 1$ and $p = \frac{5}{17}$ gives

$$
V_U = 0.32 q_U = \frac{5}{17}\big[0.08 + 0.48(1 - q_U)\big] \implies q_U = \frac{5}{14}, \qquad V_U = \frac{4}{35} \approx 0.11429.
$$

Universal targeting lowers advertising expenditure per firm ($0.05880$ vs. $0.06429$), yet **reduces equilibrium profit by $8.52\%$** ($V_T / V_U - 1 = \frac{23/220}{4/35} - 1 = -\frac{15}{176} \approx -8.52\%$): the $0.01$ cost saving at $p = 1$ is outweighed by the $0.32(q_U - q) = 0.01974$ loss from more aggressive rival shopper advertising.

---

## 3. Asymmetric Adoption: When Only One Seller Targets

Suppose firm $T$ has targeting capability and firm $U$ has uniform advertising (publicly observed before pricing and campaigns). Both firms randomize on $[z, 1]$. Firm $T$ always advertises to shoppers (and to loyals above $0.50$), placing an atom at $p = 1$. Firm $U$ advertises on $[z, y)$ and stays silent on $(y, 1]$ with probability $q = \mathrm{Pr}(P_U > y)$, where $5/17 < z < 1/2 < y < 1$.

Indifference at $z$ and $1$ gives

$$
t = 0.88z - 0.08 = 0.01 + 0.32q, \qquad u = 0.90z - 0.10.
$$

Matching $S_T(p)$ at $y$ and imposing $S_U(y) = q$ yields $y = 18z - 5$, $q = \frac{t + 0.09 - 0.10y}{0.80y}$, and the quadratic

$$
7920 z^2 - 2826 z + 123 = 0 \implies z = \frac{471 + \sqrt{113601}}{2640} \approx 0.30608, \qquad y \approx 0.50941.
$$

Equilibrium profits are $t \approx 0.18935$ for the targeting firm and $u \approx 0.17547$ for the uniform firm, with $q \approx 0.56047$ and atom $S_T(1^-) = \frac{u - 0.08}{0.48} \approx 0.19890$.

### Endogenous technology adoption (anti-coordination)

With free, publicly observable adoption and symmetric continuations when capabilities match, the first-stage payoff matrix is:

| Row \ Column | Uniform ($U$) | Targeting ($T$) |
| :-- | :-: | :-: |
| **Uniform ($U$)** | $(0.11429, 0.11429)$ | $(0.17547, 0.18935)$ |
| **Targeting ($T$)** | $(0.18935, 0.17547)$ | $(0.10455, 0.10455)$ |

Since $t > V_U$ ($+0.07506$) and $u > V_T$ ($+0.07093$), the adoption game is an **anti-coordination game**: in both pure-strategy equilibria, exactly one firm adopts, while the symmetric mixed equilibrium has each firm adopting with probability $x = \frac{t - V_U}{(t - V_U) + (u - V_T)} \approx 51.42\%$.

---

## 4. Consumer Surplus and Total Welfare

With $Q = 0.16 + 0.02(H_1 + H_2) + 0.80 - 0.32(1 - J_1)(1 - J_2)$, $W = Q - C_{\mathrm{ads}}$, and $CS = W - \pi_1 - \pi_2$:

| Configuration | Sales $Q$ | Ad costs | Joint profit | Consumer surplus | Total welfare |
| :-- | --: | --: | --: | --: | --: |
| Neither adopts | 0.94490 | 0.12857 | 0.22857 | 0.58776 | 0.81633 |
| One adopts | 0.98006 | 0.12959 | 0.36482 | 0.48565 | 0.85047 |
| Both adopt | 0.94179 | 0.11759 | 0.20909 | 0.61511 | 0.82420 |
| Mixed adoption | 0.96165 | 0.12618 | 0.29149 | 0.54398 | 0.83547 |

Universal targeting raises consumer surplus by $4.65\%$, whereas endogenous asymmetric adoption lowers consumer surplus by $17.37\%$ (and mixed adoption lowers it by $7.45\%$), even though one adopter maximizes total welfare.

---

## Files

- [`adoption.tex`](adoption.tex): Complete standalone LaTeX note for the one-adopter subgame, uniqueness proof, adoption game, and welfare comparison.
- [`verify.py`](verify.py): Exact SymPy verification of the Proposition 7 counterexample, symmetric equilibria, asymmetric one-adopter equilibrium, deviations, uniqueness quadratics, and welfare table.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the Proposition 7 counterexample, symmetric equilibria, profit reversal, asymmetric quadratic bounds, anti-coordination inequalities, and welfare rankings (zero `sorry`, Lean 4 core only).
