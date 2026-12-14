# When does a blockchain sustain collusion?

An independent note on Lin William Cong and Zhiguo He (2019), [Blockchain Disruption and Smart Contracts](https://doi.org/10.1093/rfs/hhz007), *Review of Financial Studies* 32(5), 1754–1797, including both published appendices.

A seller can have very high quality and still lose to a slightly better rival. The seller sees this before pricing (p. 1774). Giving it a small share in precisely those states makes undercutting attractive. The published tests average over rivals before checking that incentive.

The distinction changes **whether any cartel can form**, even if the sellers can choose their quotas freely. It also matters for the claim that **all** allocations become sustainable.

## 1. Check the realized deviation

Let $m_i=q_i-\mu\in[L,U]$ be margins with $L>0$, $f_i$ the prescribed shares, $\lambda$ the probability of demand and $G$ the per-seller expected profit advantage of collusion over competition conditional on demand. For discount factor $d$ and $T$ punishment periods put $r=d^T$, or $r=0$ for permanent reversion. The full-extraction test is

$$
d\lambda(1-r)G \ge H[1-d+ad(1-r)], \qquad
H=\operatorname{ess\,sup}_q\max_i (1-f_i(q))m_i .
$$

Here $a=1-\lambda$ traditionally and $a=0$ with accurate monitoring. This test requires consistent phase transitions. With positive quotas, a single offer per seller and proportional tie-breaking, sellers can detect deviations from their own quantities. Activity information prevents a false punishment when demand is absent. Section 3 specifies the implementation.

## 2. Choose the best quotas

For $n$ sellers, some seller has at most $1/n$ of demand when all qualities are near the top. The smallest possible cap is therefore $h_0=(n-1)U/n$. At a cap $h\ge h_0$, give every lower-quality seller $\max(0,1-h/m_i)$ and give the residual to the best. The note proves that maximal excess rent divided by the cap decreases strictly in $h$. Thus $h_0$ optimizes both thresholds. Strictly positive shares may require taking a limit.

For two iid uniform qualities on $[1/2,1]$, cost $1/4$, arrival probability $2/5$ and no outside entry, the exact permissioned cutoff is

$$
G_*=\frac{27}{64}\log 2-\frac{139}{1536}, \qquad
D_B^*=\frac{3/8}{3/8+(2/5)G_*}=0.82278221184\ldots
$$

| Test | Result at $d=0.80$ |
| --- | --- |
| Published test for a rule giving half of demand to the best and splitting the rest equally | Passes, with cutoff $10/13$ |
| Corrected test for **any** strictly positive full-extraction allocation with Bertrand reversion | Fails, even under permanent reversion |

The lower endpoint is excluded for these parameters. At $d=0.90$ the first rule works on the permissioned chain. The traditional test fails for every $d<1$ here.

## 3. Separate uniform enforcement from joint payoff replication

Write $J_n$ for the expected gap between the two highest qualities and $A_3$ for the expected lowest of three margins. Permanent reversion yields aggregate active profit $P=J_3$ in the paper's competitive benchmark.

* **Every positive full-extraction allocation.** The exact common test is $A_3>P$ and $d\ge 3U/[3U+\lambda(A_3-P)]$. For the quantile $(1+u+u^2)/4$, cost $9/40$ and shares $(0.90,0.05,0.05)$ in ascending order, excess profit per seller is $-11/4800$. The proposed punishment is a reward.
* **Both welfare and buyer surplus.** When $J_2>P$, every traditional competitive or sustainable two-seller trigger pair can be reproduced at sufficiently high patience. One implementation needs public randomization, zero shares and a common sales check. Another retains positive shares and requires financing signed offers. These are post-entry comparisons with authentic sellers.
* **Other punishments.** A nonnegative price floor can prevent replication even with arbitrary history-dependent punishments. With credible signed losing offers a zero-profit stage equilibrium permits a stronger inclusion result. Section 9 derives the lower bound and explains the change in admissible offers.

The entry and collusion mechanisms can coexist. In the uniform example a three-seller cartel can give buyers zero and produce welfare $33/80$, below the expected worst two-seller margin $5/12$. Competitive entry increases both welfare and buyer surplus.

## 4. Repair the other results

| Published claim | Derivation in the note |
| --- | --- |
| Equation (4) and Appendix A | §1 adds the missing conditional variance and gives sufficient covariance conditions for continuous reports. |
| Propositions 2.1 and 2.4 | §2 specifies outside entry, the fee and the success price $\mu+q_C-\max(q_A,q_B)$. |
| Lemmas 2.2 and 2.6, Propositions 2.3 and 2.5, Corollary 2.8 | §§3–6 derive both duration tests, welfare under false alarms, optimal quotas and endpoint conditions. |
| Theorem 2.7 | §§7–9 give the counterexamples, a sharp uniform bound and two conditional constructions. |
| Proposition 3.1 | §10 treats strict separation as feasibility and distinguishes private contacts from a common alarm. |
| Lemma 3.2, Proposition 3.3 and Corollary 3.4 | §§11–12 give another pooling price, derive the insured auction and establish symmetric payoff uniqueness under the stated information and tie rules. |

## Files and reproduction

- [Blockchain.tex](Blockchain.tex) contains the 14-page derivation and result map.
- [Verify.lean](Verify.lean) contains 268 audit theorems and 35 additional theorems. These check mathematical implications, including counterexamples. The derivation supplies the economic implementation, the iid order-statistic interpretation and the belief arguments.
- [claims.csv](claims.csv) indexes the 12 numbered results and 38 equation labels. Each group in the Lean column starts with a section heading in the file followed by theorem names. The 80 audit rows include corrections and disproofs. Seven extension rows cover new results. Four scope rows and two boundary rows identify limits of the exercise.
- [verify.py](verify.py) independently checks the examples, bounds the logarithmic cutoff with rational arithmetic, tests quota choices on finite grids and checks references in both directions. The optional Lean step compiles the source with warnings fatal and inspects every theorem's axiom report.

From this directory, use Python 3.10 or newer. No Python dependencies are required.

~~~sh
python verify.py
~~~

For the full check, use Lean via Elan and Git. The toolchain and mathlib are pinned to v4.32.2. The first command fetches the mathlib cache.

~~~sh
lake exe cache get
python verify.py --lean
~~~

The only accepted foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`. The check does not assert uniqueness across arbitrary entry beliefs or asymmetric equilibria.

To typeset the note, create a build directory and run pdfLaTeX twice.

~~~sh
mkdir build
pdflatex -output-directory=build Blockchain.tex
pdflatex -output-directory=build Blockchain.tex
~~~

The source of record was the 44-page published article (SHA-256 `7443440ff639853da35ce610db59f88a1c4c28ac132d1f7415977741de261be5`). The checks run without a copy of the article.
