# When does informed trade disappear?
## Two results on Grossman and Stiglitz (1980)

**A nearly perfect price can coexist with either large or negligible trades.** What separates the cases is whether the common signal takes discrete or continuously distributed values. If it announces one of two outcomes, a sufficiently accurate price identifies the outcome and almost reveals the supply shock too. If the signal has a density, a small change in its value can explain the same price movement. Traders who see only the price still have to guess the supply shock.

**Conjecture 7.** Grossman and Stiglitz (GS) conjecture thin trading near either extreme of informed participation. Their Theorem 6(b) asserts that trade vanishes as private information becomes perfect. Ou-Yang and Wu (2017) corrected this limit for Gaussian signals. In their result the informed group absorbs the entire unexpected supply, even as its population share tends to zero.

### Theorem A  /  What survives outside the Gaussian case

Take the competitive model on page 2. Let residual payoff risk shrink to zero at fixed positive information cost. Write X for per capita supply, T for the informed group's signed net trade and A for the event that the common signal comes from its absolutely continuous component. Allow the remaining probability to lie on countably many points. Along every equilibrium in the stated class,

$$
\lambda\to 0,\qquad P\to\Theta,\qquad T\xrightarrow{L^2}\mathbf{1}_{A}(X-\mathbb{E}X).
$$

If the continuous weight is p, the variance of net trade tends to p times supply variance. Expected absolute net trade tends to p times the mean absolute supply innovation. The result also covers non-Gaussian supply. It concerns trade between the two groups after netting out endowments.

| Signal distribution | Limit of T | Limit of Var(T) / Var(X) |
| --- | --- | --- |
| Binary or countable | Zero | 0 |
| Atom plus density | Supply surprise on A, zero otherwise | p |
| Density only | Supply surprise | 1 |

**Conjecture 1.** GS define informativeness by Blackwell's criterion. In the same model, a higher informed share helps predict the signal in mean square. Yet a smooth, strictly log-concave supply distribution makes a particular decision strictly worse. Page 7 gives an explicit example and the distributional condition for the stronger ordering.

**Research status.** The Gaussian correction and the statistical comparisons have precedents. The strongest candidate contribution is the equilibrium classification above, especially the entry rates on pages 5, 6 and 9. I found no matching finance theorem in the sources checked. Priority remains unverified.

---

# Prices and portfolio choice
## The equilibrium class used in both results

A unit mass of competitive investors can buy the same signal Θ for c > 0 before trading. Utility is −exp(−aW), with a > 0. The safe gross return is one. Normalize initial wealth to zero and model X as outside net supply, unobserved by investors. Wealth before information costs is q(V − P) for position q. Positions are unrestricted. The risky payoff is

$$
V=b\Theta+\sigma Z,\qquad Z\sim N(0,1),\qquad b=b(\sigma)>0,\qquad b(\sigma)\to1.
$$

Θ, X and Z are independent. Θ is nonconstant and has finite exponential moments of every order. Supply has a bounded, positive, continuous, strictly log-concave density g on the real line and a finite exponential moment of |X| near zero. Take b continuous, with b = 1 as the baseline. To hold payoff variance fixed one may use b = √(1 − σ²/Var(Θ)) for small σ. Fixing variance need not fix the full payoff law.

### The price statistic

For informed share 0 < λ ≤ 1 the informed position is I = (bΘ − P)/(aσ²). Let U be the uninformed position. Market clearing, λI + (1 − λ)U = X, implies that the following statistic is observable from the price.

$$
\delta=\frac{a\sigma^2}{b\lambda},\qquad Y=\Theta-\delta X,\qquad P=b\{Y+(1-\lambda)\delta U\}.
$$

Seek a price conveying exactly Y. Differentiating the uninformed investor's conditional exponential loss and imposing clearing give

$$
U=\frac{\mathbb{E}[X\exp(-ab\delta UX)\mid Y]}{\mathbb{E}[\exp(-ab\delta UX)\mid Y]},\qquad T=\lambda(I-X)=(1-\lambda)(X-U).
$$

The right side decreases in U, with derivative −abδ times a tilted variance. At zero it equals m = E[X | Y], so the unique root lies between 0 and m. All tilts exist since X = (Θ − y)/δ given Y = y and the likelihood is bounded. Strict convexity suffices for optimality.

### Why investors can recover Y

Put H = y + δU. Then H = M(y,U), the mean of t under the prior for Θ weighted by g((t − y)/δ) exp(−abUt). For fixed U this mean rises strictly with y by the increasing likelihood ratio from strict log concavity. For fixed y it falls with U. Substituting U = (H − y)/δ shows that H increases strictly in y. Hence P/b = λy + (1 − λ)H is invertible. This constructs an equilibrium. We allow all entry solutions within this price class.

**Why the price restriction is mild for bounded signals.** Suppose trading clears at every state, price is continuous in supply and all posterior beliefs stay in the bounded signal range. For λ > 0, clearing recovers Y from price. The first-order condition gives P/b = λY + (1 − λ)H, where H is the tilted signal mean given price, hence bounded. For each fixed signal, price as a function of Y is continuous, injective and onto the real line. Its inverse is the same for every signal, since U depends only on price. Thus price conveys exactly Y. We make no claim of uniqueness among arbitrary discontinuous prices.

---

# Why equilibrium selects a precise price
## Endogenous information acquisition

Write Lᵢ and Lᵤ for the ex ante exponential losses before the information fee. Integrate out the normal residual. Each loss is positive and at most one because zero investment is feasible.

$$
L_I=\mathbb{E}\exp\left[-\frac{(b\Theta-P)^2}{2\sigma^2}\right],\qquad L_U=\mathbb{E}\exp\left[-aU(b\Theta-P)+\frac{a^2\sigma^2 U^2}{2}\right].
$$

Entry requires Lᵢ / Lᵤ = ρ = exp(−ac) at an interior share. At zero entry the ratio must be at least ρ, and at full entry at most ρ. We use the no-information price at λ = 0, where U = X and P = bM∞(X) − aσ²X. Here M∞(x) is the prior mean tilted by exp(−abxΘ). This price is strictly decreasing in supply.

### Step 1  /  Continuity and existence

At positive finite δ, the tilted mean and the unique root on page 2 are continuous in the parameters and y. This follows by dominated convergence on compact parameter sets and bracketing the root. For δ → ∞, evaluate at y = Θ − δX. In the posterior integral g((t − y)/δ) tends to g(X) > 0. For any fixed trial holding the tilted mean converges to the tilted prior mean. The line y + δU = Θ + δ(U − X) brackets the root at X ± ε for every ε > 0. Thus U → X and H → M∞(X), also when b varies toward one.

For fixed σ, these limits give continuity through λ = 0 since P = bH − aσ²U. Conditional optimized losses given Y converge by the same posterior integrals and lie in [0,1]. The informed loss is bounded pointwise. Hence their ex ante ratio is continuous on [0,1].

As σ → 0 at λ = 0, P tends to a strictly decreasing function of the continuously distributed X, independent of Θ. The chance of equality with Θ is zero. Thus Lᵢ tends to zero and Lᵤ has positive lower limit by Fatou's lemma applied to its positive integrand. At λ = 1, P = bΘ − aσ²X, so Lᵢ tends to one. Since Lᵢ ≤ Lᵤ ≤ 1, an interior crossing exists for every sufficiently small σ. Neither corner qualifies.

### Step 2  /  All crossings select the same limiting regime

If δ has a positive finite subsequential limit, P tends to H(Y) at that limit because λ tends to zero. Conditional on Θ, the limiting H is strictly monotone in X, so again Lᵢ tends to zero while Lᵤ stays bounded away from zero. If δ tends to infinity, Step 1 gives the same contradiction. Hence δ → 0. Because |U| ≤ |m|, the holdings U are uniformly bounded in every finite moment. The identity bΘ − P = bδ[X − (1 − λ)U] now gives P → Θ in mean square. The uninformed loss tends to one by convergence in probability of its integrand to one and the upper bound on its expectation. If λ stayed above a positive constant along a subsequence, δ/σ would vanish and Lᵢ would tend to one as well. This contradicts ρ < 1 and proves λ → 0.

---

# What the price leaves uncertain
## Proof of Theorem A

### Step 3  /  The risk adjustment vanishes

For any prior allowed on page 2, U − m → 0 in mean square as δ → 0. To see this, fix K and work on |m| ≤ K, so |U| ≤ K. In the tilted mean on page 2, the denominator is at least exp(−abδK²) by Jensen's inequality. Subtract m inside the numerator and use |exp(t) − 1| ≤ |t| exp(|t|). This gives

$$
|U-m|\le ab\delta K e^{ab\delta K^2}\,\mathbb{E}[(|X|+K)|X|e^{ab\delta K|X|}\mid Y].
$$

The conditional expectation has bounded first moment for fixed K and small δ. The complement has uniformly small probability as K grows, by conditional Jensen. Convergence in probability upgrades to mean square since |U − m| ≤ |m| and E[m⁴] ≤ E[X⁴]. Thus

$$
T=X-\mathbb{E}[X\mid Y]+o_{L^2}(1),\qquad \mathrm{Var}(T)=\frac{\mathbb{E}\,\mathrm{Var}(\Theta\mid Y)}{\delta^2}+o(1).
$$

The variance identity uses Θ = Y + δX. This is the step that connects a portfolio choice problem to a statistical estimation problem.

### Step 4  /  Separating the continuous and discrete draws

Let μ = E[X] and write W = μ + (X − μ)1{Θ is an atom}. We show that m → W in mean square. First, E[X − W | Y] tends to zero. If f denotes the continuous part's density, integrating to p, its conditional projection has first absolute moment bounded by

$$
\int |x-\mu|g(x)\int |f(y+\delta x)-f(y)|\,dy\,dx\ \longrightarrow\ 0.
$$

Indeed, multiply the conditional mean by the density of Y and integrate its absolute value. Subtracting f(y) inside the integral over x costs zero. Translation continuity in L¹ and the bound 2p on the inner integral give the limit. Conditional Jensen bounds fourth moments and gives convergence in L².

Second, W can be estimated from Y with vanishing squared error. Retain finitely many atoms t. On |Y − t| ≤ Kδ estimate W by (t − Y)/δ and use μ elsewhere. For fixed K these windows eventually separate. At a retained atom the estimate eventually equals X when |X| ≤ K, and μ otherwise. For any other fixed value of Θ it eventually equals μ almost surely. Dominated convergence applies since the estimate is bounded by K + |μ|. Let K grow and the omitted atomic mass shrink. The limiting error is zero by square integrability and independence. Conditional expectation minimizes squared error, so E[W | Y] − W tends to zero in L². Combining the two projections proves the claim and hence Theorem A.

---

# How quickly do investors stop buying information?
## An atom changes the entry rate

Keep the notation on page 2. Let w = 1 − p be the total atomic mass and ρ = exp(−ac). Write k = bδ/σ = aσ/λ. The informed loss is the expectation of exp(−D²/2), where D = (bΘ − P)/σ = k(X − U) + aσU. By page 3, this expectation tends to ρ. This one condition determines the following rates.

### A density, possibly mixed with atoms

If w < ρ, then λ/σ → a/k₀, where k₀ is the unique positive solution of

$$
w+(1-w)\mathbb{E}\exp\left[-\tfrac12 k_0^2(X-\mu)^2\right]=\rho.
$$

For finite subsequential limits of k this follows from page 4, since X − U converges to 1{A}(X − μ). If k diverged, the loss would vanish on A because X has a density. The remaining contribution would be at most w, too small. The left side falls strictly from one to w. In particular, a purely continuous signal and standard normal X give k₀ = √(exp(2ac) − 1), the Gaussian benchmark even for a nonnormal signal. If w ≥ ρ, no finite k works, so λ/σ → 0.

### A single atom inside a density

Suppose 0 < w < 1 is concentrated at t and the remaining mass has a bounded density f, including its weight 1 − w, continuous and positive at t. In an atom realization let X = x. Along this realization y = t − δx. The tilted-mean equation gives

$$
\frac{x-U}{\delta}=\frac{\int(x-z)g(z)e^{-ab\delta Uz} f(t+\delta(z-x))\,dz}{w g(x)e^{-ab\delta Ux}+\delta\int g(z)e^{-ab\delta Uz} f(t+\delta(z-x))\,dz}.
$$

For fixed x the untilted version implies m → x, so U stays bounded. Dominated convergence gives the limit B(x) = f(t)(x − μ)/(w g(x)). For w ≥ ρ the continuous contribution to the loss vanishes because k diverges. Consequently if w > ρ,

$$
\frac{b\delta^2}{\sigma}\to h,\qquad w\,\mathbb{E}\exp[-h^2 B(X)^2/2]=\rho,\qquad \frac{\lambda}{\sigma^{3/2}}\to\frac{a}{\sqrt h}.
$$

Indeed the first ratio cannot diverge because B(X) is nonzero almost surely. Each finite limit must solve the displayed equation, which has exactly one positive root. At w = ρ the equation requires h = 0, so λ/σ → 0 but λ divided by σ to the power 3/2 tends to infinity. Page 9 gives an exact rate for a Gaussian mixture at this boundary.

---

# The binary case and general priors
## A second entry rate and an estimation identity

### Two possible signal values

Let X be standard normal and Θ take two values at distance Δ > 0 with fixed positive probabilities. Let Φ be the standard normal distribution function. Then

$$
\lambda=\frac{a\sigma^2}{b\Delta}\left[\sqrt{2\log(1/\sigma)}+\Phi^{-1}(\rho)+o(1)\right].
$$

**Proof.** In state i let s = ±1 point toward the other value, r = Δ/δ and πᵢ the prior probability of i. In the tilted posterior defining H, the log odds of the other state against i are

$$
\ell=\log(\pi_j/\pi_i)-r^2/2-srX-abUs\Delta.
$$

The wrong-state weight q = exp(ℓ)/(1 + exp(ℓ)) tends to zero in probability since U is tight and r → ∞. Exactly, bΘ − P = aσ²X − b(1 − λ)sΔq. Put z = [r²/2 − log(1/σ)]/r. Then log(q/σ)/r = −z − sX plus a term vanishing in probability. On any subsequence with z tending to an extended real limit z₀, the loss exp(−D²/2) tends in probability to the indicator of z₀ + sX > 0. Equality has probability zero. Boundedness and symmetry give limiting loss Φ(z₀), which must equal ρ. Thus z → Φ⁻¹(ρ). Solving the quadratic for r and substituting λ = aσ²r/(bΔ) proves the formula.

### How far does the classification go?

For standard normal supply put γ = 1/δ². The second line of Step 3 gives, for any allowed signal, including a singular continuous one,

$$
\mathrm{Var}(T)=\gamma\,\mathrm{mmse}(\Theta\mid\sqrt{\gamma}\Theta+G)+o(1),\qquad G\sim N(0,1)
$$

with independent G and minimum mean squared prediction error denoted by mmse. Wu and Verdú (2011, Theorem 15) identify the statistical limit for discrete and continuous mixtures. Theorem A also identifies the limiting random trade and the role of equilibrium entry.

**Every sufficiently small δ can occur at the same cost.** Take b = 1. Fix δ, let σ range from just above zero to √(δ/a), and set λ = aσ²/δ. At the left limit Step 2's fixed-δ argument gives loss ratio zero. At the right endpoint λ = 1, so the ratio approaches one as δ shrinks. Continuity gives an interior equilibrium for each sufficiently small δ. Thus the lower and upper limiting trade variances across these equilibria coincide with the lower and upper MMSE dimensions. Wu and Verdú's results for self-similar laws illustrate why absence of atoms alone is insufficient.

---

# What more informed traders reveal
## Theorem B  /  A counterexample to Conjecture 1

At fixed fundamentals and σ, raising λ lowers the scale of the price experiment Y = Θ − δX. GS (p. 397, footnote 7) invoke the Blackwell order. This requires that every decision using the old price can be replicated, possibly with randomization, using the new one. The following example violates that order with normal Θ and a smooth, strictly log-concave supply density.

### A decision made worse by higher participation

Set b = 1, aσ² = 1/2, Θ normal with standard deviation 8 and mean zero, and X = B + 0.1G, where B is uniform on [−1,1] and G standard normal, all independent. The convolution density g is strictly log concave. Indeed g is proportional to the integral of the normal density φ of 0.1G from x − 1 to x + 1. In its log derivative the upper endpoint density divided by that integral decreases strictly and the lower endpoint ratio increases strictly, by taking Gaussian density ratios inside the integral.

An outside observer chooses d in [−1,1] after seeing price and receives d cos(πΘ). At λ = 1/3 the scale is 3/2. The feasible action d = −cos(πY) gives, by symmetry and independence,

$$
-\mathbb{E}[\cos(\pi Y)\cos(\pi\Theta)]\ \geq\ \frac{\exp[-(0.15\pi)^2/2]}{3\pi}>0.0949.
$$

Here the uniform characteristic function at 3π/2 is −2/(3π), and the expected squared cosine is at least 1/2. At λ = 1/2 the scale is one. Even observing Θ − B before adding Gaussian noise gives optimal value at most

$$
\int\left|\frac12\int_{-1}^{1}\cos(\pi(y+v))f(y+v)\,dv\right|dy\ \leq\ \frac{\|f'\|_1}{2}=\frac{\sqrt{2/\pi}}{16}<0.0499.
$$

Here f is the signal density. Subtract f(y) inside the inner integral since a full cosine period averages to zero. The L¹ distance between f and its translate is at most |v| times the L¹ norm of its derivative. Adding independent noise cannot help. This strict reversal disproves the general Blackwell claim at fixed shares. The same reversal holds for d cos(πV) since residual risk multiplies both values by exp(−π²σ²/2).

### What remains true for forecasts

For any real strike t, the best decision to accept a payoff Θ − t uses an upper cutoff in Y by the likelihood ratio property. Suppose the old scale is k, the new one h < k and the old cutoff y₀. Use the new cutoff t + (h/k)(y₀ − t). Acceptance probability rises for Θ > t and falls for Θ < t, as direct substitution shows. Constant decisions are available at either scale. Thus all call values of the posterior mean rise weakly. Equal means give convex order, so its variance rises weakly and the mean squared forecast error falls weakly.

---

# The boundary of the Blackwell result
## When the stronger claim holds

**Characterization.** For a full real location parameter, a price with noise scale h Blackwell dominates one with scale k > h precisely when kX has the same distribution as hX plus an independent remainder. Consequently Conjecture 1 holds at every pair of positive informed shares exactly when X is self-decomposable, meaning that for every 0 < r < 1 one can write

$$
X\ \overset{d}{=}\ rX'+D_r,\qquad X'\sim X,\qquad X'\ \mathrm{independent\ of}\ D_r.
$$

This applies to the experiment indexed by all real signal values. It also applies under a prior with strictly positive density if a garbling is required only almost everywhere. Both output laws are continuous in the state in total variation by continuity of translated densities, so equality extends to every state. The necessity claim is not imposed on a finite signal support.

### Proof by averaging translations

Sufficiency follows by adding independent noise with the appropriate sign. For necessity let K be a randomization taking θ + N to an output with law θ − kX for every θ, where N has law −hX. Draw θ uniformly on [−R,R] independently of N, put Y = θ + N, generate Y' from K(Y), and let D = Y' − Y. Then N + D has law −kX for every R. The family of D is tight because D is the difference of variables with fixed marginal laws.

Given N = n, the law of D is obtained by applying the same displacement kernel to a uniform draw shifted by n. Its total variation distance from the law obtained with no shift is at most min(1, |n|/(2R)). The expectation of this bound vanishes. Hence the joint law of (N,D) approaches the product of its marginals in total variation. Take a weakly convergent subsequence. Its limit is independent and the sum retains law −kX. Reversing signs gives the required convolution. As h/k ranges over (0,1), this is exactly self-decomposability.

This is the classical location comparison of Boll and Lehmann applied to the equilibrium price statistic. It also describes the fixed-entry noise comparison in Conjecture 5. The financial example on page 7 makes the failure observable in a specific decision problem.

### Two limits in which markets do become thin

Holding the payoff law and σ fixed, as λ → 0 the δ → ∞ argument on page 3 gives U → X. The uniform fourth-moment bound gives T → 0 in L². At λ → 1 this follows directly from T = (1 − λ)(X − U). Thus both fixed-primitive endpoints of Conjecture 7 hold in this class.

If supply X = μ + sN shrinks toward μ, U → μ in L² uniformly in λ > 0 with σ fixed. In the tilt by exp(−abUΘ), restrict |m| and E[|Θ| given Y] to be at most K. Jensen bounds the denominator below by exp(−abK²). The absolute numerator for U − μ is bounded by s times the conditional mean of |N| exp(abK|Θ|), integrable by independence. Tightness and the fourth-moment bound finish the argument. Thus T vanishes in this limit too.

---

# Entry at the cost threshold
## The case of a point mass and a normal density

With standard normal X, take Θ to be zero with probability w and drawn from a centered normal with standard deviation τ > 0 otherwise. Put p = 1 − w. When w = ρ = exp(−ac), the boundary left by page 5 has the following exact rate.

$$
\lambda \ \sim\ a\tau^{-1/3}\sigma^{4/3}.
$$

**Proof.** Use k = bδ/σ → ∞ and h = kδ → 0 from page 5. Recall that D = k(X − U) + aσU. Because exp(−D²/2) has bounded derivative and U has bounded first moment, dropping aσU costs O(σ) = o(h) in the loss. The uninformed loss is 1 + O(δ) by Jensen's inequality, Cauchy-Schwarz and the price identity on page 3. This error too is o(h).

**Continuous draws.** Conditional on Y and the normal component, X has mean m₁ = −δY/(τ² + δ²) and variance v = τ²/(τ² + δ²). Completing the square gives the conditional informed loss after the omission above,

$$
(1+k^2v)^{-1/2}\exp\left[-\frac{k^2(m_1-U)^2}{2(1+k^2v)}\right].
$$

Multiplied by k, this is bounded for small δ and tends in probability to one on continuous draws since U → 0 there. The component's mean loss is therefore asymptotic to 1/k.

**Atomic draws.** Given Θ = 0 and X = x, we have Y = −δx. Write R for the tilted posterior odds of the continuous component versus the atom and C = p/(wτ). The Gaussian tilt gives

$$
R=\frac{p\delta}{w\sqrt{\tau^2+\delta^2}}\exp\left[\frac{vx^2}{2}+ab\delta Uvx+\frac{v(ab\delta U)^2}{2}\right],\qquad x-U=\frac{R}{1+R}v(x+ab\delta U).
$$

By symmetry take x ≥ 0, so 0 ≤ U ≤ x. On x ≤ √(4 log(1/h)), uniformly R = (1 + o(1))Cδ exp(x²/2), since δ < h eventually. The omitted normal tail is o(h). Substitute z = hx exp(x²/2) into the integral for the atomic loss deficit, one minus its conditional mean. With φ the standard normal density,

$$
\frac{2\phi(x)\,dx}{h}=\sqrt{2/\pi}\,\frac{x^2}{1+x^2}\,\frac{dz}{z^2}.
$$

For fixed z > 0, x → ∞, R → 0 and k(x − U) → Cz. On the truncated range |k(x − U)| is bounded by a constant times z, so the transformed integrand is bounded by a constant times min(1,z²)/z². Dominated convergence gives the deficit divided by h as √(2/π) times the integral of [1 − exp(−C²z²/2)]/z² over positive z, equal to C by integration by parts.

**Balance.** Indifference now gives p/k ∼ wCh, hence b²δ³/σ² → τ. Substitution proves the rate. For a = b = τ = 1, the ratio to the prediction is 0.969 at δ = 0.0000032 and 0.987 at δ = 10⁻¹².

---

# Where the seven conjectures stand
## Scope of the results and prior work

**1. More informed traders and better prices.** Pages 7 and 8 separate Blackwell dominance from better mean squared forecasts. The distinction matters even with normal payoffs, independent smooth supply and a strictly increasing price in Y. Gibbons, Holden and Powell also distinguish criteria when revisiting the seven questions in an intermediate-good market.

**2. The private incentive to acquire information.** Use the monetary value F(λ) = log(Lᵤ/Lᵢ)/a. The ratio of negative expected utilities is easy to misread. In the Gaussian case F falls with entry. Breon-Drish (2011, chapter 1) already finds nonmonotonic incentives outside joint normality. No general strategic substitution result is claimed here.

**3. Cost and participation.** Even when F is nonmonotone, the lowest and highest equilibrium shares both weakly decrease in cost. Indeed the lowest is the minimum of {λ such that F(λ) ≤ c} with 1 appended. The highest is the maximum of {λ such that F(λ) ≥ c} with 0 appended. Continuity on page 3 guarantees equality at interior extrema. The sets expand and contract respectively as cost rises. This elementary argument leaves arbitrary switching among multiple equilibria unrestricted.

**4. Quality of information.** GS Theorem 4 treats the Gaussian comparison and permits a change of sign in the participation response. Pages 3 to 6 derive a high-precision limit. They do not prove global monotonicity under an arbitrary change of signal quality. The path holds the signal law fixed before scaling by b and shrinks independent residual risk.

**5. Noise, information and welfare.** With fixed entry more Gaussian supply noise degrades the price experiment. The utility implication can fail because noise also creates opportunities to trade. Take a = b = σ = 1, Θ standard normal, X normal with mean zero and variance s², λ = 1/2. Then δ = 2, Var(V | Y) = (1 + 8s²)/(1 + 4s²) and U = m(1 + 4s²)/(1 + 6s²) by the Gaussian tilt. As Var(m) = 4s⁴/(1 + 4s²), the optimized utility is

$$
-L_U=-\mathbb{E}e^{-\mathrm{Var}(V\mid Y)U^2/2}=-\left[1+\frac{4s^4(1+8s^2)}{(1+6s^2)^2}\right]^{-1/2}.
$$

It rises from −0.759 to −0.478 as s goes from one to two. This checks the utility clause for investors with zero initial risky positions. GS's separate interior Gaussian result that entry rises and informativeness stays constant as noise rises is unaffected.

**6. Exactly zero supply noise.** With known X and λ > 0, clearing reveals Θ directly from price and uninformed demand. A positive fee rules out such entry. At zero entry and a no-information price there is a profitable deviation precisely if F(0) > c. This is the familiar qualification to nonexistence. The limit of noisy economies is a separate question.

**7. Thin markets.** Both fixed-primitive endpoints hold on page 8. Theorem A classifies the more difficult limit in which residual risk and entry vanish together. It does not count all trades due to heterogeneous endowments or risk preferences.

---

# Numerical checks and sources
## Reproducible calculations

The script solves 48 cases with a = b = 1, c = log 2 and standard normal supply. For each δ it solves for U, integrates the losses and finds σ such that Lᵢ/Lᵤ = 1/2 and λ = σ²/δ. Each row mixes an atom of mass w at zero with a standard normal draw. Entries are E[T²], which equals the variance by symmetry. The columns fix δ, so σ differs across rows.

| Atom mass w | δ = 0.05 | δ = 0.002 | δ = 0.00008 | δ = 0.0000032 | Limit |
| --- | --- | --- | --- | --- | --- |
| 0 | 0.96462 | 0.99866 | 0.99995 | 1.00000 | 1.00 |
| 0.25 | 0.83197 | 0.76330 | 0.75109 | 0.75007 | 0.75 |
| 0.50 | 0.60827 | 0.51203 | 0.50088 | 0.50005 | 0.50 |
| 0.75 | 0.33317 | 0.25761 | 0.25052 | 0.25003 | 0.25 |

At w = 0.75 the last column of computed values has δ²/σ = 1.934007. Direct integration of the limiting equation gives 1.934011. For equiprobable signals −1 and 1, E[T²] falls from 0.30263 at δ = 1/2 to 0.00365 at δ = 1/4 and about 4.1 × 10⁻¹² at δ = 1/8. This last case uses extremely small residual risk.

**Checks.** The script integrates normal draws on [−11,11] using composite Gauss-Legendre quadrature. Doubling the order from 16 to 32 changed log σ or E[T²] by less than 10⁻¹⁰. The maximum entry error was below 10⁻¹³. The purely Gaussian rows match the closed form. These are numerical diagnostics. The proofs do not rely on the grid.

### References and search scope

[Grossman and Stiglitz (1980)](https://www.pims.math.ca/files/Grossman_Stiglitz1980.pdf). On the Impossibility of Informationally Efficient Markets. American Economic Review 70, 393–408. See pp. 394–395, footnote 7 and Theorems 4–6.

[Ou-Yang and Wu (2017)](https://doi.org/10.1016/j.jet.2016.10.006). Net trade and market efficiency in Grossman and Stiglitz (1980). Journal of Economic Theory 167, 75–85. The corrected Gaussian limit is their result.

[Breon-Drish (2011)](https://escholarship.org/uc/item/1995j4hp). Essays on Asymmetric Information in Financial Markets, chapter 1. [Breon-Drish (2015)](https://doi.org/10.1093/restud/rdv012). On Existence and Uniqueness of Equilibrium in a Class of Noisy Rational Expectations Models. Review of Economic Studies 82, 868–921.

[Wu and Verdú (2011)](https://doi.org/10.1109/TIT.2011.2158905). MMSE Dimension. IEEE Transactions on Information Theory 57, 4857–4879, especially Theorems 15–16. [Lehmann (1988)](https://doi.org/10.1214/aos/1176350818). Comparing Location Experiments. Annals of Statistics 16, 521–533.

[Gibbons, Holden and Powell (2010)](https://www.nber.org/system/files/working_papers/w15783/w15783.pdf). Rational-Expectations Equilibrium in Intermediate Good Markets. NBER Working Paper 15783, section 5. [Kreps (1988), JEP-0060](https://doi.org/10.1257/jep.2.2.111). In Honor of Sandy Grossman, Winner of the John Bates Clark Medal. Journal of Economic Perspectives 2(2), 111–135. doi 10.1257/jep.2.2.111.

The local survey index runs to 2025 for ARFE and 2026 for ARE, JEL and JEP. Searches of primary papers and working papers targeted nonnormal supply, strategic complementarities, the correction to Theorem 6, discrete signals, Blackwell comparisons and MMSE dimension. The search cannot establish priority.


---

## Files

- [`verify.py`](verify.py): Deterministic Gauss-Legendre verification of all 48 equilibria and the Theorem B Blackwell counterexample bounds.
- [`equilibria.csv`](equilibria.csv): Computed equilibrium table generated by `verify.py`.
- [`Verify.lean`](Verify.lean): Lean 4 machine-checked verification of the market-clearing identities, Conjecture 1 cutoff shift and rational Blackwell separation, Conjecture 5 Gaussian welfare counterexample, and critical-threshold balance law (zero `sorry`, Lean 4 core only).
