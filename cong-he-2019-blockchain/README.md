# When Does a Blockchain Sustain Collusion?

**Correcting the repeated-game and equilibrium results in Cong and He (2019)**

This folder contains a mathematical audit and step-by-step repair of Lin William Cong and Zhiguo He (2019), [Blockchain Disruption and Smart Contracts](https://doi.org/10.1093/rfs/hhz007), *Review of Financial Studies* 32(5), 1754-1797, including both published appendices.

## What Cong and He (2019) Study

In Cong and He's model, $n$ sellers repeatedly compete to serve a unit mass of buyers who arrive each period with probability $\lambda \in (0, 1]$. Each period, sellers draw i.i.d. service qualities $q_i \in [\underline{q}, \bar{q}]$ and pay delivery cost $\mu < \underline{q}$, so seller $i$'s surplus margin is $m_i = q_i - \mu \in [L, U]$ with $L > 0$. Sellers observe the full vector of realized qualities $(q_1, \dots, q_n)$ before quoting prices (p. 1774).

In a traditional market, sellers cannot verify whether zero sales occurred because no buyers arrived or because a rival undercut the cartel, so every inactive period triggers a punishment phase (Bertrand competition for $T$ periods, or permanently). On a permissioned blockchain, aggregate market activity is public, eliminating false alarms when buyers do not arrive. On a public blockchain, smart contracts also let a new authentic seller enter by conditioning payment on delivery, moving the market from $n = 2$ to $n = 3$ sellers.

The paper's core economic insight survives, because verifiable delivery facilitates entry and transparent activity makes cartel punishments more targeted. However, the paper's repeated-game incentive constraints (Lemmas 2.2 and 2.6, Propositions 2.3 and 2.5, Corollary 2.8) and its theorem on universal collusion and equilibrium-set expansion (Theorem 2.7) fail as stated.

---

## 1. The Timing Error in the Collusion Incentive Constraints

Under a full-extraction cartel, each seller $i$ quotes its full quality $q_i$ (leaving buyers zero surplus) and receives a prescribed market share $f_i(q) > 0$, with $\sum_i f_i(q) = 1$.

Because sellers observe all realized qualities *before* choosing prices, seller $i$ can undercut by an arbitrarily small $\varepsilon > 0$ and capture the entire active market. The one-period gain from undercutting approaches $(1 - f_i(q)) m_i$. A cartel survives only if the discounted continuation loss from triggering punishment exceeds this gain in every realized state:

$$
\frac{d \lambda (1 - r) G}{1 - d + a d (1 - r)} \ge H, \qquad H = \operatorname{ess\,sup}_{q} \max_i (1 - f_i(q)) m_i.
$$

Here $d \in (0, 1)$ is the discount factor, $r = d^T$ for a $T$-period Bertrand punishment ($r = 0$ for permanent reversion), $G$ is a seller's expected per-period profit gain from collusion over Bertrand competition conditional on buyer arrival, and $a$ is the false-alarm rate ($a = 1 - \lambda$ in a traditional market and $a = 0$ on a blockchain).

**Where the published proof goes wrong.** Cong and He test the *interim* deviation gain $\bar{H} = \sup_x (1 - \mathbb{E}[f_i \mid q_i = x])(x - \mu)$, which averages over rivals' qualities before checking whether seller $i$ wants to undercut. That test is too weak whenever a high-quality seller sees a slightly higher-quality rival and is assigned a small share, because the seller knows its share is small in that period and immediately undercuts.

### Optimal Cartel Quotas and a Concrete Counterexample

When all $n$ sellers draw qualities near the top margin $U$, at least one seller must receive a share of at most $1/n$, so the worst-case deviation gain can never fall below

$$
h_0 = \frac{n - 1}{n} U.
$$

Section 5 of [Blockchain.tex](Blockchain.tex) solves the optimal cartel allocation for any finite $n$. To achieve the lowest possible discount-factor threshold, set the deviation cap to $h_0$, assign every non-top seller the smallest share that keeps its deviation gain at $h_0$, namely $b_{h_0}(m_i) = \max(0, 1 - h_0 / m_i)$, and give the remaining share to the highest-quality seller. Raising the cap above $h_0$ strictly reduces the ratio of cartel excess profit to deviation gain $G(h)/h$, so $h_0$ minimizes the required discount factor for both permanent and finite punishments.

Consider two sellers ($n = 2$) with uniform qualities on $[1/2, 1]$, cost $\mu = 1/4$ (so margins lie in $[1/4, 3/4]$), arrival rate $\lambda = 2/5$, and no outside entry.

| Rule and test | Cutoff for $d$ | Result at $d = 0.80$ |
| --- | --- | --- |
| Published test (give $1/2$ to the best seller, split the other $1/2$ equally) | $10/13 \approx 0.7692$ | Passes |
| Corrected test for the same rule (permanent Bertrand reversion) | $15/17 \approx 0.8824$ | Fails |
| Corrected test for **any** positive full-extraction rule (optimal quotas, permanent reversion) | $D_B^* \approx 0.822782$ | Fails |

The exact permissioned-blockchain infimum for this uniform example is

$$
G_* = \frac{27}{64}\log 2 - \frac{139}{1536}, \qquad D_B^* = \frac{3/8}{3/8 + (2/5)G_*} = 0.82278221184\ldots
$$

At $d = 0.80$, the published formula predicts sustainable blockchain collusion, whereas in reality no positive full-extraction allocation can be sustained even with optimal quotas and permanent reversion.

---

## 2. Why Theorem 2.7 Fails and How to Repair It

Theorem 2.7 of Cong and He (2019) claims that on a public blockchain ($n = 3$ authentic sellers), there is a single discount-factor threshold above which *every* feasible full-extraction allocation is sustainable, and concludes that the set of equilibrium welfare and buyer-surplus outcomes expands. Both claims require revision.

### Universal Enforcement of Every Full-Extraction Rule

Let $A_3 = \mathbb{E}[\min(m_1, m_2, m_3)]$ be the expected lowest margin among three sellers, and let $P$ be aggregate active profit under permanent punishment ($P = J_3 = \mathbb{E}[m_{(3)} - m_{(2)}]$ under the paper's Bertrand benchmark). Section 7 of [Blockchain.tex](Blockchain.tex) proves that a common discount factor $d < 1$ sustains every anonymous positive full-extraction rule if and only if

$$
A_3 > P \qquad \text{and} \qquad d \ge \frac{3U}{3U + \lambda(A_3 - P)}.
$$

When $A_3 \le P$, no universal threshold exists. Take the continuous quality quantile $Q(u) = (1 + u + u^2)/4$ on $[1/4, 3/4]$ with cost $\mu = 9/40$. The three expected ordered margins give $A_3 = 9/80$ and $J_3 = 11/80$, so $A_3 < J_3$. Assigning market shares $(0.90, 0.05, 0.05)$ in ascending quality order yields per-seller excess profit $G = -11/4800 < 0$. The cartel earns less than competitive Bertrand play, so "punishment" is a reward. Even if one discards allocations with $G \le 0$, varying the shares drives $G$ arbitrarily close to zero while keeping the deviation gain bounded away from zero, pushing the required discount factor to $1$.

### Replicating Traditional Welfare and Buyer-Surplus Pairs

Even when universal enforcement fails, one can ask whether a three-seller public blockchain can still reproduce every pair of aggregate welfare and buyer surplus $(W, C)$ achievable in a two-seller traditional market. Sections 8 and 9 of [Blockchain.tex](Blockchain.tex) show that the answer depends on the trading rules.

When entry lowers aggregate competitive profit ($J_2 > J_3$), every traditional two-seller competitive or sustainable trigger-strategy pair $(W, C)$ can be replicated at high enough patience. One construction uses public randomization, zero shares, and a common sales check, while a second keeps positive shares and uses financed signed offers.

Under a nonnegative price floor, a seller's guaranteed deviation profit can block replication of traditional outcomes even under arbitrary history-dependent punishments for some quality distributions.

Entry and collusion can still coexist. In the uniform example on $[1/2, 1]$ with $\mu = 1/4$ and $\lambda = 4/5$, we have $A_3 = 3/8 > J_3 = 1/8$, so universal collusion holds above $d = 45/49$. At $d = 19/20$, a three-seller cartel can give buyers zero surplus and generate welfare $33/80$, below the expected worst two-seller margin $5/12$, while competitive entry raises both welfare and buyer surplus.

---

## 3. Summary of All Repairs in the Note

| Published result | Issue identified and repair in [Blockchain.tex](Blockchain.tex) |
| --- | --- |
| Equation (4) and Appendix A (consensus variance) | Section 1 restores the omitted conditional variance term $\mathbb{E}[\mathrm{Var}(D \mid \omega)] = r(1-r)$ in Eq. (4) and states explicit orthogonality conditions for the continuous-report decomposition in Appendix A. |
| Propositions 2.1 and 2.4 (entry and smart-contract pricing) | Section 2 specifies the outside-entry belief conditions and corrects the winning success price from the p. 1790 calculation to $\mu + q_C - \max(q_A, q_B)$. |
| Lemmas 2.2 and 2.6, Propositions 2.3 and 2.5, Corollary 2.8 | Sections 3-6 derive the exact ex-post incentive constraint, specify proportional tie-breaking so sellers stay synchronized on phase transitions, solve the optimal $n$-seller quota problem, and compute the exact uniform cutoff $0.82278221184\ldots$. |
| Theorem 2.7 (universal collusion and payoff-set expansion) | Sections 7-9 give the counterexample with $G < 0$, prove the sharp condition $A_3 > P$ and $d \ge 3U / [3U + \lambda(A_3 - P)]$, and establish conditional replication results and a price-floor impossibility bound. |
| Proposition 3.1 (imperfect verification) | Section 10 treats strict separation as a feasibility problem (since the supremum is not attained) and separates private seller contacts from a public alarm. |
| Lemma 3.2, Proposition 3.3, and Corollary 3.4 (private-quality auction) | Sections 11-12 exhibit an alternative pooling price under pessimistic off-path beliefs, verify the insured auction payoff, and state the information and tie-breaking rules needed for symmetric payoff uniqueness. |

---

## Files and Reproduction

- [Blockchain.tex](Blockchain.tex): Complete 14-page LaTeX research note containing all derivations, counterexamples, corrected propositions, and a result-by-result map (Section 13).
- [Verify.lean](Verify.lean): Lean 4 formalization containing 303 verified theorems (268 audit theorems and 35 extension theorems) with zero `sorry`, zero warnings, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [claims.csv](claims.csv): Claim-by-claim index mapping all 12 numbered results and 38 equation labels in Cong and He (2019) to sections of `Blockchain.tex` and theorems in `Verify.lean`.
- [verify.py](verify.py): Independent Python script checking all numerical examples, certifying the logarithmic cutoff with exact rational arithmetic, testing quota allocations across 8,545 grid cases, and cross-checking claim references.

To run the Python checks (Python 3.10+, standard library only):

```sh
python verify.py
```

To compile and verify the Lean 4 proofs (Lean and Mathlib pinned to `v4.32.2`):

```sh
lake exe cache get
python verify.py --lean
```

To build the PDF note:

```sh
mkdir build
pdflatex -output-directory=build Blockchain.tex
pdflatex -output-directory=build Blockchain.tex
```

The source of record is the 44-page published article (SHA-256 `7443440ff639853da35ce610db59f88a1c4c28ac132d1f7415977741de261be5`). All scripts run without a copy of the PDF.
