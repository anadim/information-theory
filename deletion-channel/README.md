# Binary Deletion Channel Capacity

![Binary deletion channel schematic](figures/channel-deletion.svg)

Each bit of a binary input word is deleted independently with probability $d \in (0, 1)$. The receiver observes the surviving bits in order, with no marker of where deletions occurred. $C(d)$ denotes the Shannon capacity in bits per input bit.

The unified monograph is [`paper/paper.pdf`](paper/paper.pdf) ([TeX](paper/paper.tex) · [BibTeX](paper/paper.bib)).

## Main results

**Capacity within 0.0069 bits at every deletion probability (computer-assisted exact rational certificates).** For every $0 < d < 1$, the certified bounds satisfy

$$
\begin{aligned}
L(d) &\le C(d) \le U(d), \\
\frac{U(d) - L(d)}{2} &< 0.006811407 < 0.0069.
\end{aligned}
$$

The midpoint $(L + U)/2$ therefore lies within $0.0069$ bits of capacity everywhere on $(0, 1)$, with uniform mean radius below $0.0040995 < 0.0041$ bits. **Reproducibility boundary:** (clean-checkout `verify/bounds.py --only p070` and `--only bands` verify the shipped $d = 0.70$ upper anchor and small-deletion rational bands directly; the remaining multi-gigabyte row shards and sharper archived lower-bound certificates are archived externally outside Git limits.) The previous all-rate enclosure, *Binary Deletion Channel Capacity to Within One Hundredth of a Bit* ([arXiv:2609.19412](https://arxiv.org/abs/2609.19412)), gave $0.0095$ and $0.0065$ bits.

**High-deletion upper bound** $C(d) \le 0.18622(1-d)$ **(and** $0.18483(1-d)$ **on the extended replay).** Signed reverse-window certificates, independently replayed in exact integer arithmetic over 2,018,574,336 inequalities, prove

$$
\begin{aligned}
C(d) &\le 0.186215697(1-d) &&\text{for all } d \in [118/119, 1), \\
C(d) &\le 0.186215656(1-d) &&\text{for all } d \in [128/129, 1).
\end{aligned}
$$

An extended exact integer replay over 5,249,695,744 inequalities further lowers the high-deletion constant to $0.184825(1-d)$. Together with the Poisson-limit lower bound, the published table establishes

$$
0.130110 \le \liminf_{d \to 1^-} \frac{C(d)}{1-d} \le \limsup_{d \to 1^-} \frac{C(d)}{1-d} \le 0.186216,
$$

improving on $0.22177$ ([arXiv:2609.19412](https://arxiv.org/abs/2609.19412)), $1/4$ in Lean 4 (Soysal 2026, [arXiv:2609.13351](https://arxiv.org/abs/2609.13351)), $0.3578$ (Pinto–Ribeiro 2026, [arXiv:2604.05867](https://arxiv.org/abs/2604.05867)), and earlier bounds (Dalai 2011; Rahmati–Duman 2015; Cheraghchi 2019). The Poisson-limit equality $c_{\ast} = \lim_{\lambda\downarrow 0} C(\mathrm{Pois}(\lambda))/\lambda$ is established in Aghajan–Duman (2026, [arXiv:2611.36585](https://arxiv.org/abs/2611.36585)).

**Lean 4: high-deletion limit strictly below** $1/5$. Independently of the sharper numerical certificates above, the kernel-checked theorem `DeletionCapacity.Upper.BelowFifth.sharpened` proves

$$
C(d) \le 0.19898959(1-d) \qquad \text{for all } d \in [4/5, 1),
$$

with corollary `BelowFifth.limsup_lt` giving

$$
\limsup_{d \to 1^-} \frac{C(d)}{1-d} < \frac{1}{5}.
$$

On $[3/4, 1)$, `ThreeQuarters.sharpened` proves

$$
C(d) \le 0.208220991(1-d).
$$

`Upper.Bounds.all_d` combines six certified anchors into an upper envelope on $(0, 1)$. This kernel-checked envelope is intentionally much looser than the numerical table below (for instance, Lean certifies $C(1/2) \le 0.24$, compared with $0.1200626$ in the numerical table).

**Optimal inputs require infinite memory for every** $0 < d < 1$ **(Lean 4).** `DeletionCapacity.Structural.part1_operational` proves that a stationary capacity-achieving input exists and that, for **every** such input $\mu$ and every finite raw word $z$ with $\mu(z) > 0$ (including the empty word), the raw-marker Hankel matrix $[\mu(xzy)]_{x,y}$ has a nonzero minor of every size:

$$
\operatorname{rank}_{\mathbb{R}}[\mu(xzy)]_{x,y} = \infty.
$$

Consequently no finite-order bit Markov source, no finite-state hidden Markov source (with no primitivity assumption), and no fixed-order run-length Markov source attains capacity at any $0 < d < 1$, and each fixed complexity class incurs a uniform positive rate gap (`marker_gap`, `run_gap`). Here a run-length Markov source of order $k$ with $S$ labels (`DeletionCapacity.Structural.RunLengthMarkov` in [`RunLengthMarkov.lean`](lean4/DeletionCapacity/Structural/RunLengthMarkov.lean)) generates successive run lengths and finite labels in $\lbrace 0, \ldots, S-1 \rbrace$ from a kernel depending only on the previous $k$ run lengths, the next bit color, and the single current label (with no bound on run length). This extends the small-deletion bounded-state Markov/HMM obstruction of Kanoria–Montanari (2013, Remark I.2 and Thm. VI.1; cf. Zenodo 25110392 for small-deletion run-window models) to **every** interior deletion probability $0 < d < 1$, every stationary optimizer, and every supported raw marker, assuming neither ergodicity nor full support.

**Explicit finite-deletion expansion (analytical + exact interval replay).** With the Kanoria–Montanari linear constant ([arXiv:0912.5176](https://arxiv.org/abs/0912.5176))

$$
A_1 \in (1.154163765109574, 1.154163765109575),
$$

define

$$
D(d) = 1 + d\log_2 d - A_1 d.
$$

The analytical transfer in [`paper/paper.pdf`](paper/paper.pdf) (§4.6) and [`PAPER.md`](PAPER.md) (§5), paired with exact rational interval checks (`verify/bounds.py --only bands`), yields

$$
\begin{aligned}
C(d) &\le D(d) + 1.88 d^2 &&\text{for } 0 < d \le 1/10, \\
C(d) &\le D(d) + 1.84 d^2 &&\text{for } 1/10 \le d \le 1/5, \\
C(d) &\le D(d) + 1.83 d^2 &&\text{for } 0 < d \le 1/2048.
\end{aligned}
$$

(Note: Kanoria and Montanari, IEEE TIT 2013, Thm. I.1, already determined the exact asymptotic quadratic term $D(d) + A_2 d^2 + O(d^{3-\varepsilon})$; our contribution is explicit certified one-sided constants on specified finite intervals—including a proved finite-interval tail to zero—in §4.6 of [`paper/paper.pdf`](paper/paper.pdf), with exact interval replay via `bounds.py --only bands`.)

## Bounds across all deletion probabilities

![Lower bound, upper bound and midpoint of the binary deletion channel capacity for d from 0 to 1, comparing this work with arXiv:2609.19412, with a zoomed inset and the midpoint error as a function of d.](figures/deletion-bounds-linear.svg)

**Figure 1.** Capacity enclosure on a linear $d$ axis. Left: lower bound, upper bound and midpoint for this work and for arXiv:2609.19412. Right: the maximum midpoint error $(U - L)/2$.

![The same capacity bounds and midpoint error plotted against a logarithmic deletion-probability axis from 0.0001 to 1.](figures/deletion-bounds-logd.svg)

**Figure 2.** The same comparison on a logarithmic $d$ axis, which resolves the small-deletion regime, where the error falls by one to two orders of magnitude.

### Representative values

Rates are in bits per input bit. **Max error** is $(U - L)/2$, the largest possible distance between the midpoint and $C(d)$. Lower bounds are rounded down and upper bounds are rounded up to seven decimals (outward rounding), with midpoints and outward max errors computed from those outward endpoints.

| $d$ | Lower $L(d)$ | Upper $U(d)$ | Midpoint | Max error | Midpoint, arXiv:2609.19412 | Max error, arXiv:2609.19412 | Error reduction |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.001 | 0.9886304 | 0.9888820 | 0.9887562 | **0.0001258** | 0.9938152 | 0.0051848 | 41.2× |
| 0.005 | 0.9560069 | 0.9560570 | 0.9560320 | **0.0000251** | 0.9575351 | 0.0015282 | 60.9× |
| 0.01 | 0.9221196 | 0.9222078 | 0.9221637 | **0.0000441** | 0.9253288 | 0.0032092 | 72.8× |
| 0.05 | 0.7302965 | 0.7304852 | 0.7303909 | **0.0000944** | 0.7331471 | 0.0033115 | 35.1× |
| 0.1 | 0.5682302 | 0.5692475 | 0.5687389 | **0.0005087** | 0.5695247 | 0.0029182 | 5.7× |
| 0.15 | 0.4502440 | 0.4535644 | 0.4519042 | **0.0016602** | 0.4519206 | 0.0045988 | 2.8× |
| 0.2 | 0.3612723 | 0.3647332 | 0.3630028 | **0.0017305** | 0.3620135 | 0.0052650 | 3.0× |
| 0.25 | 0.2929540 | 0.2974579 | 0.2952060 | **0.0022520** | 0.2948349 | 0.0047112 | 2.1× |
| 0.3 | 0.2396407 | 0.2460288 | 0.2428348 | **0.0031941** | 0.2449375 | 0.0059021 | 1.8× |
| 0.35 | 0.1984861 | 0.2045378 | 0.2015120 | **0.0030259** | 0.2046236 | 0.0072390 | 2.4× |
| 0.4 | 0.1649065 | 0.1724486 | 0.1686776 | **0.0037711** | 0.1708636 | 0.0073537 | 2.0× |
| 0.45 | 0.1375891 | 0.1459430 | 0.1417661 | **0.0041770** | 0.1440693 | 0.0074624 | 1.8× |
| 0.5 | 0.1156230 | 0.1200626 | 0.1178428 | **0.0022198** | 0.1222155 | 0.0079459 | 3.6× |
| 0.55 | 0.0952741 | 0.1074990 | 0.1013866 | **0.0061125** | 0.1038661 | 0.0085920 | 1.4× |
| 0.6 | 0.0795443 | 0.0892501 | 0.0843972 | **0.0048529** | 0.0862383 | 0.0066939 | 1.4× |
| 0.625 | 0.0719590 | 0.0802347 | 0.0760969 | **0.0041379** | 0.0795415 | 0.0075825 | 1.8× |
| 0.65 | 0.0644258 | 0.0729507 | 0.0686883 | **0.0042625** | 0.0728707 | 0.0084449 | 2.0× |
| 0.7 | 0.0510763 | 0.0609566 | 0.0560165 | **0.0049402** | 0.0588030 | 0.0077267 | 1.6× |
| 0.75 | 0.0402308 | 0.0493156 | 0.0447732 | **0.0045424** | 0.0469564 | 0.0084849 | 1.9× |
| 0.8 | 0.0308150 | 0.0381631 | 0.0344891 | **0.0036741** | 0.0365803 | 0.0077728 | 2.1× |
| 0.85 | 0.0219431 | 0.0282386 | 0.0250909 | **0.0031478** | 0.0263291 | 0.0069357 | 2.2× |
| 0.9 | 0.0140911 | 0.0187337 | 0.0164124 | **0.0023213** | 0.0173458 | 0.0048307 | 2.1× |
| 0.95 | 0.0067608 | 0.0093669 | 0.0080639 | **0.0013031** | 0.0086729 | 0.0024154 | 1.9× |
| 0.99 | 0.0013109 | 0.0018734 | 0.0015922 | **0.0002813** | 0.0017346 | 0.0004831 | 1.7× |
| **Every** $0 < d < 1$ **(supremum)** | | | | **0.0068115** | | 0.0094973 | 1.4× |
| **Average over** $0 < d < 1$ | | | | **0.0040995** | | 0.0065216 | 1.6× |

Against earlier published pointwise bounds (lower bounds from Venkataramanan–Tatikonda–Ramchandran 2013, Rubinstein–Con 2023, and Chen 2026; upper bounds from Pinto–Ribeiro 2026, building on Fertonani–Duman 2010, Dalai 2011, Rahmati–Duman 2015, and Cheraghchi 2019; full citations in [`paper/paper.bib`](paper/paper.bib)), the error falls by a factor of 5 to 396:

| $d$ | Earlier literature, $[L, U]$ | Earlier max error | Max error, this work | Reduction |
|---:|---:|---:|---:|---:|
| 0.05 | $0.7291$ – $0.8039$ | 0.0374 | 0.0000944 | 396× |
| 0.1 | $0.5638$ – $0.6577$ | 0.04695 | 0.0005087 | 92× |
| 0.2 | $0.3482$ – $0.4574$ | 0.0546 | 0.0017305 | 32× |
| 0.3 | $0.2225$ – $0.3314$ | 0.05445 | 0.0031941 | 17× |
| 0.4 | $0.14981$ – $0.248$ | 0.049095 | 0.0037711 | 13× |
| 0.5 | $0.110324$ – $0.1896$ | 0.039638 | 0.0022198 | 18× |
| 0.6 | $0.071838$ – $0.1438$ | 0.035981 | 0.0048529 | 7× |
| 0.7 | $0.047726$ – $0.10734$ | 0.029807 | 0.0049402 | 6× |
| 0.8 | $0.024758$ – $0.07156$ | 0.023401 | 0.0036741 | 6× |
| 0.9 | $0.012379$ – $0.03578$ | 0.011701 | 0.0023213 | 5× |

**Between table points.** Divide each endpoint at anchor $a$ by $1 - a$. For $C(d)/(1-d)$, take the smallest upper value from anchors $a \le d$ and the largest lower value from anchors $a \ge d$, then multiply by $1 - d$. Never interpolate linearly. [`ALL_D_BOUNDS.md`](ALL_D_BOUNDS.md) gives the anchor list reproduced directly from plain-text inputs and the transport rules (note: its elementary lower bound at $d = 1/2$ is weaker than the archived sharper lower witness $0.115623$ used in the headline enclosure above).

## How the bounds are certified

- **Upper bounds.** Upper values come from finite reverse-window certificates (signed prices on short output windows that bound the information rate of every input process) and, for small $d$, from the small-deletion expansion above. The verifier checks every unfolded inequality in exact integer and rational arithmetic, with no floating-point step. The operational reduction from these finite inequalities to capacity is proved in [`paper/paper.pdf`](paper/paper.pdf) and [`PAPER.md`](PAPER.md).
- **Lower bounds.** Each lower value is a deterministic information-rate computation for an explicit input process; the high-deletion limit $0.130110$ is a Poisson-limit calculation. [`ALL_D_BOUNDS.md`](ALL_D_BOUNDS.md) lists the subset that this folder regenerates end to end from plain-text inputs, which includes the elementary lower bounds; the remaining lower certificates and the upper value $0.1200626$ at $d = 1/2$ come from archived deterministic computations.
- **Lean 4.** The kernel theorems above are independent of the numerical table: Lean does not certify the sharper numerical bounds, and the numerical replay does not rely on Lean.

### Numerical reproduction

Requires 64-bit Linux, Python 3.12 (standard library only), `g++` with C++20 and OpenMP, and 16 GiB of free memory for the largest sweep. No accelerator or network access is needed. Both commands below run out of the box from a clean checkout of this repository:

```sh
export OMP_NUM_THREADS=2
python3 -B -I -O verify/bounds.py --only p070     # clean-checkout single-anchor check (6.15M rows, ~2 s)
python3 -B -I -O verify/bounds.py --only bands    # small-deletion constants, dyadic tail, and rational intervals
```

Running the full table without `--only` checks over a billion integer inequalities; its remaining multi-gigabyte row shards (`verify/rows/` beyond `p070-000.jsonl`) exceed standard GitHub repository limits and are archived separately. A single-anchor command checks that anchor only, not the whole table.

### Lean 4 reproduction

The formalization in [`lean4/`](lean4/) uses Lean `v4.35.0-rc3` with a pinned Mathlib and builds from this folder against its pinned Mathlib manifest (`lake build` also runs `DeletionCapacity.MasterAudit`; note that `Upper/SmallDLiteral.lean` uses a small base64-to-`Nat` literal elaborator `bank64%` for compact certificate storage):

```sh
cd lean4
lake --wfail --rehash build DeletionCapacity
lake env lean -DwarningAsError=true DeletionCapacity/MasterAudit.lean
```

Both commands finish without warnings, and `MasterAudit.lean` verifies **53,479 declarations across 628 modules** (including vendored libraries), confirming that every declaration depends solely on `propext`, `Classical.choice`, and `Quot.sound` — no `sorry`, no `native_decide`, and no custom axioms.

| Lean 4 theorem | Statement |
|---|---|
| `DeletionCapacity.Structural.part1_operational` | A stationary capacity-achieving input exists; every such input has infinite Hankel rank at every supported finite word, for every $0 < d < 1$ |
| `DeletionCapacity.Structural.marker_gap`, `run_gap` | Uniform positive rate loss at every fixed marker rank bound and every fixed run-length Markov order and label budget |
| `DeletionCapacity.Upper.BelowFifth.sharpened` | $C(d)$ is at most $0.19898959(1-d)$ for all $d \in [4/5, 1)$ |
| `DeletionCapacity.Upper.BelowFifth.limsup_lt` | The limit superior of $C(d)/(1-d)$ as $d \to 1^-$ is strictly below $1/5$ |
| `DeletionCapacity.Upper.ThreeQuarters.sharpened` | $C(d)$ is at most $0.208220991(1-d)$ for all $d \in [3/4, 1)$ |
| `DeletionCapacity.Upper.SmallDSharp05.sharpened`, `SmallDSharp10.sharpened` | Certified small-deletion upper anchors at $d = 1/20$ and $d = 1/10$ |
| `DeletionCapacity.Upper.Bounds.all_d` | Six-anchor upper envelope on $(0, 1)$ at $d \in \lbrace 1/20, 1/10, 1/2, 13/20, 3/4, 4/5 \rbrace$ |

## Finite-length codes at half deletion

Capacity is an asymptotic quantity. The bounds

$$
L(1/2) \le C(1/2) \le U(1/2)
$$

constrain only the best rate as the block length $n \to \infty$. At finite length the relevant comparison is with a finite-length converse (for general finite-length deletion bounds, see Morozov–Duman 2026; the specific 119/1,187 ceilings below are separately reported benchmark ceilings, not outputs of their closed-form formula). At $d = 1/2$ and a target block-error rate (BLER) of $10^{-3}$:

| Block length $n$ | Payload bits of explicit codes | Rate | Finite-length converse ceiling | Share of ceiling | Asymptotic range $n[L(1/2), U(1/2)]$ |
|---:|---:|---:|---:|---:|---:|
| 1,000 | **80** | 0.0800 | 119 | 67% | 115.6 – 120.1 |
| 10,000 | **915** | 0.0915 | 1,187 | 77% | 1,156.2 – 1,200.7 |

- **Codes.** The explicit constructions meet the $10^{-3}$ BLER target on held-out Monte Carlo trials. These are empirical measurements, not analytical theorems.
- **Converse.** Reported finite-length converse ceilings for length $n$ codes with average block-error probability at most $10^{-3}$ (see §6 of [`paper/paper.pdf`](paper/paper.pdf); separate from the Lean 4 formalization).
- **Asymptotic bounds.** The last column scales the Shannon bounds by $n$ for orientation only. It is neither achievable nor a ceiling at finite $n$ and fixed error probability.

## Contents

- [`paper/`](paper/): unified house-style monograph [`paper.pdf`](paper/paper.pdf) ([TeX](paper/paper.tex) · [BibTeX](paper/paper.bib)).
- [`PAPER.md`](PAPER.md): companion technical exposition of the reverse-window certificates, signed pricing, gap transport, operational reduction, and infinite-memory theorem.
- [`ALL_D_BOUNDS.md`](ALL_D_BOUNDS.md): the anchor table reproduced by this folder, the small-deletion bands, and the transport rules between anchors.
- [`lean4/`](lean4/): self-contained Lean 4 formalization (53,479 declarations across 628 modules): operational capacity, structural infinite-memory and window-hierarchy theorems, the $< 1/5$ theorem (`Upper/BelowFifth/`), `SmallDSharp05`/`10`, `ThreeQuarters`, and `Bounds.all_d`.
- [`verify/`](verify/): exact integer/rational verifier [`bounds.py`](verify/bounds.py), C++20/OpenMP regenerators [`middle.cpp`](verify/middle.cpp) and [`guarded.cpp`](verify/guarded.cpp), full anchor/paired/band/gap/price JSON certificates, and the clean-checkout [`rows/p070-000.jsonl`](verify/rows/p070-000.jsonl) shard.
- [`figures/`](figures/): [`channel-deletion.svg`](figures/channel-deletion.svg), [`deletion-bounds-linear.svg`](figures/deletion-bounds-linear.svg), and [`deletion-bounds-logd.svg`](figures/deletion-bounds-logd.svg).
