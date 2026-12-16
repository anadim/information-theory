# Gaussian MIMO Detection: Optimal Bit- and Block-Error Detection at Every SNR in Sub-Cubic Time

![Gaussian binary MIMO channel schematic](figures/channel-mimo.svg)

**One bounded-work detector asymptotically attains both the optimal bitwise bit-error rate and the optimal joint maximum-likelihood block-error rate uniformly across every SNR**, in sub-cubic worst-case arithmetic time and $O(N^2\log N)$ expected time.

Consider the square real Gaussian binary MIMO channel

$$
y = \sqrt{\frac{\rho}{N}} H x^\star + w,
$$

where $H \in \mathbb{R}^{N \times N}$ and $w \in \mathbb{R}^N$ have independent standard Gaussian entries, $x^\star \in \lbrace \pm 1 \rbrace^N$ has independent uniform signs, and the detector observes $(y, H, \rho)$. Let $B_{\mathrm{bit}}$ be the information-theoretically optimal bitwise posterior-majority bit-error rate (BER), and $P_{\mathrm{ML}}$ the optimal joint maximum-likelihood (ML) block-error rate. At finite $N$ the two Bayes rules can differ (bitwise MAP minimizes BER while joint ML minimizes block error); the theorem proves simultaneous asymptotic optimality of the ensemble risk limits across all $\rho > 0$.

## What the detector achieves at every SNR

As $N \to \infty$, a single deterministic detector—routing internally on $\rho$ with no regime-specific external tuning or fitted constants—satisfies both uniform ensemble-risk limits:

$$
\begin{aligned}
\sup_{\rho > 0} \left(\frac{B_{\mathrm{alg}}}{B_{\mathrm{bit}}} - 1\right) &\to 0, \\
\sup_{\rho > 0} \left(\frac{P_{\mathrm{alg}}}{P_{\mathrm{ML}}} - 1\right) &\to 0.
\end{aligned}
$$

| SNR regime | What the detector achieves | Section in [`paper.pdf`](paper/paper.pdf) |
|---|---|---|
| **Every SNR** | Uniformly matches optimal bitwise BER and joint ML block error across all $\rho > 0$ | Main theorem, §§1, 15 |
| **Constant SNR** | Held-out bit-first selection attains the optimal limiting bitwise BER at every fixed $\rho > 0$ | §4 |
| **Critical window** | Attains the entire limiting block-recovery curve, with Poisson error counts and asymptotic agreement with ML even on errors | §6 |
| **Linear SNR**, $\rho = cN$, every $c > 0$ | Exponentially small relative gap to both optima via one capped spectral list decoder beyond local sign-flip obstructions | §§7–8, 15 |
| **Superlinear SNR**, $\rho \gg N$ | Pinning 3 signs (8 branches), a rescaled small Newton feasibility system, and a signed linear lift for $\log_2 \rho > N^6$ give an exponentially small gap, with worst-case work cap independent of $\rho$ | §§9–15 |

Extending the first-order polynomial-time ML threshold of [arXiv:2609.19405](https://arxiv.org/abs/2609.19405) (Thm. 2.1; cf. Hu–Lu 2020 for box relaxation), in the **critical window**

$$
\rho = 2\ln N - \ln\ln N + c,
$$

the limiting probability of exact block recovery is

$$
\exp\left(-\frac{e^{-c/2}}{2\sqrt{\pi}}\right).
$$

At **linear SNR**, the detector satisfies

$$
\frac{\mathbb{P}(\hat{x} \neq \hat{x}_{\mathrm{ML}})}{B_{\mathrm{bit}}} \le e^{-\Omega_c(N)}.
$$

At **superlinear SNR**, it satisfies

$$
\frac{\mathbb{P}(\hat{x} \neq \hat{x}_{\mathrm{ML}})}{B_{\mathrm{bit}}} + \left(\frac{B_{\mathrm{alg}}}{B_{\mathrm{bit}}} - 1\right) \le e^{-\Omega(N)}.
$$

## Complexity

| Measure | Arithmetic work (ideal real-arithmetic model) |
|---|---|
| **Worst case, fast matrix multiplication** | $O_\varepsilon(N^{11/4+\varepsilon})$ for every fixed $0 < \varepsilon < 1/4$, hence $o(N^3)$ |
| **Worst case, conventional dense linear algebra** | $O(N^{7/2}\log^2 N)$ with $O(N^2)$ storage |
| **Expected, Gaussian ensemble** | $O(N^2\log N)$ |

The sub-cubic worst-case bound comes from replacing large ellipsoids and uncapped search trees with a rescaled feasibility step solving an $(N-1)$-row Newton system and a signed linear lift at $\log_2 \rho > N^6$.

**Status.** The unified monograph [`paper/paper.pdf`](paper/paper.pdf) proves the all-SNR risk and arithmetic complexity theorems in the ideal real-arithmetic model with error rates averaged over the Gaussian ensemble. The clean-room Lean 4 formalization in [`lean4/`](lean4/) passes end-to-end strict compilation and independent statement-fidelity audit (**6,234 declarations across 83 modules**, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`). Unconditional Lean theorems include `bounded_linear` (with Mathlib-only risk restatement `linear_risk_statement`; note that the Mathlib-only risk restatements are existential in the detector and do not encode runtime, which is certified separately via `execute_spec`, `dense_work_bounds`, and `all_snr_subcubic_reservation`), `bounded_middle`, `bounded_growing`, `bounded_high`, `bounded_extreme`, exact Craig genie asymptotics (`Q_craig`, `g_asymptotic`), `growing_optima`, `training_excess`, `dense_work_bounds`, and full matrix/Cholesky/Newton/bit-first circuit compilation. Both statistical inputs (`FixedAMP` via `fixedAMP` and `RegularRadiusEstimate` via `regularRadiusEstimate` / `matrixNets` / `quadraticIntervals`) are now **proved unconditionally in Lean 4**, giving zero-hypothesis all-SNR risk theorems `all_snr` and the pure Mathlib-only `all_snr_risk_unconditional`. The separate sub-cubic work reservation `all_snr_subcubic_reservation` takes **no statistical inputs**, retaining only the stated external fast matrix-multiplication exponent assumption (`ProductBound`, as an explicit hypothesis, never an axiom). The monograph analyzes a seven-interval real-arithmetic architecture (using a capped $8N$-visit QR tree and approximate diagonalization), while `lean4/` formalizes the related switched detector `bounded := detector (boundedPlan bitFirst)` (`MainTheorem.lean`, using exact `Spectral.decode` and direct fallback dispatch), with `all_snr_subcubic_reservation` certifying both uniform relative risk and a `noncomputable` $O_\varepsilon(N^{11/4+\varepsilon})$ reserved-work formula (not an operational Lean runtime). The bundled Python/NumPy implementation in [`code/`](code/) is a finite-precision bounded-work prototype.

## Prototype verification ([`code/`](code/))

**Fixed-SNR bitwise optimality** ($N = 16$, 512 trials per SNR, [`example_16.csv`](code/example_16.csv)). On this finite-dimension benchmark, the bit-first detector has lower empirical BER than exhaustive joint ML at every constant SNR tested, and matches exact bitwise posterior MAP with zero gap at $\rho \in \lbrace 8, 16 \rbrace$:

| $\rho$ | 0.5 | 1.0 | 2.0 | 4.0 |
|---|---:|---:|---:|---:|
| Bit-first detector BER | 0.2773 | 0.2160 | 0.1552 | 0.0782 |
| Exhaustive joint ML BER | 0.2874 | 0.2288 | 0.1674 | 0.0827 |

**High-SNR adversarial tail stress test** ([`tail_results.txt`](code/tail_results.txt)). Starting from the exact negation of the transmitted codeword with high-SNR fallback exercised directly, the prototype disagreed with exhaustive ML in **0 of 192** trials on ordinary and adversarial pair channels at

$$
\begin{aligned}
N &\in \lbrace 10, 12, 16 \rbrace, \\
\rho &= N^2 \in \lbrace 100, 144, 256 \rbrace.
\end{aligned}
$$

## Contents and reproduction

- **Unified manuscript** ([`paper/`](paper/)): [`paper.pdf`](paper/paper.pdf), [`paper.tex`](paper/paper.tex), and [`paper.bib`](paper/paper.bib) — complete self-contained monograph combining the bit-first detector, exact critical window, linear-SNR spectral list decoder, 3-sign pinning, rescaled $(N-1)$-row Newton solver, extreme-SNR signed linear lift, and $O_\varepsilon(N^{11/4+\varepsilon})$ / $O(N^2\log N)$ complexity proofs.
- **Lean 4 formalization** ([`lean4/`](lean4/)): standalone `MimoAllSNR` package (83 modules, 6,234 declarations, Lean `v4.35.0-rc3` with pinned Mathlib only, `MasterAudit` strictly standard axioms).
- **Prototype code** ([`code/`](code/)): [`uniform_ber.py`](code/uniform_ber.py), [`tail.py`](code/tail.py), [`check_ber.py`](code/check_ber.py), [`example_16.csv`](code/example_16.csv), [`tail_results.txt`](code/tail_results.txt), and [`README.txt`](code/README.txt).
- **Schematic** ([`figures/`](figures/)): [`channel-mimo.svg`](figures/channel-mimo.svg).

```sh
cd code
python3 -m pip install numpy
python3 check_ber.py
OPENBLAS_NUM_THREADS=1 python3 check_ber.py --n 16 --runs 512 --seed 170143
OPENBLAS_NUM_THREADS=1 python3 check_ber.py --tail-runs 32 --seed 227304
```
