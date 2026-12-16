# Bounds for one unmarked binary trace

For `0 < d < 1` put `s=1-d` and `S(d)=C(d)/s`. The table gives **raw**
bits per input bit, except for the last row. Lower values are rounded down;
upper coefficients and raw upper values are rounded up. These are the
estimates reproduced by this package, not a survey of the strongest claims.
Run `python3 -B -I -O verify/bounds.py --only p070` and `python3 -B -I -O verify/bounds.py --only bands` from the package root.

> **Archive and version boundary:** `verify/bounds.py --only p070` verifies the bundled clean-checkout anchor `p070` (`0.214250817956` bits per survivor, `0.0642752453868` raw; the table's sharper `0.060956590997` uses the externally archived `r070` bank at `0.203188636656` bits per survivor), and `verify/bounds.py --only bands` verifies all 53 closed intervals plus the dyadic tail (active small-d constants `1.730359`, `1.741640`, `1.779`, `1.764999` through `1/4`). The table below records the 48-rate historical comparison snapshot; full unfiltered `verify/bounds.py` replay expects the externally archived row shards and the extended 49-rate `f455` bank set.

| Deletion probability | Lower | Upper |
| ---: | ---: | ---: |
| 1/20 | 0.724479942392 | 0.730417746163 |
| 557/8192 | 0.654689551269 | 0.665574680575 |
| 3/40 | 0.629383654174 | 0.643740298055 |
| 1/10 | 0.545805588732 | 0.569247480332 |
| 1/8 | 0.470653653390 | 0.506832515459 |
| 3/20 | 0.402126958628 | 0.453564321611 |
| 7/40 | 0.339052357881 | 0.408673044987 |
| 1/5 | 0.280610587532 | 0.364733281768 |
| 9/40 | 0.226202074067 | 0.329716149648 |
| 1/4 | 0.175373353580 | 0.297457811152 |
| 11/40 | 0.127773372513 | 0.273189098287 |
| 3/10 | 0.083125946409 | 0.246028886273 |
| 13/40 | 0.041211597808 | 0.223825745175 |
| 7/20 | 0.032555840047 | 0.204537717790 |
| 3/8 | 0.028750000000 | 0.187394244581 |
| 2/5 | 0.027600000000 | 0.172448584003 |
| 17/40 | 0.026450000000 | 0.165263226336 |
| 9/20 | 0.025300000000 | 0.145942935094 |
| 19/40 | 0.024150000000 | 0.139309165317 |
| 1/2 | 0.023000000000 | 0.126187733443 |
| 21/40 | 0.009209678033 | 0.119878346771 |
| 11/20 | 0.007413956624 | 0.107498985239 |
| 23/40 | 0.005895590967 | 0.101526819393 |
| 3/5 | 0.004624026525 | 0.089250048708 |
| 5/8 | 0.003570647252 | 0.080234617619 |
| 13/20 | 0.002708721586 | 0.072950626685 |
| 67/100 | 0.002140239671 | 0.068782019446 |
| 27/40 | 0.002013357983 | 0.067739867637 |
| 7/10 | 0.001461468722 | 0.060956590997 |
| 29/40 | 0.001031740813 | 0.055876875081 |
| 3/4 | 0.000704612976 | 0.049315539718 |
| 31/40 | 0.000462257748 | 0.044383985746 |
| 4/5 | 0.000288567865 | 0.038163085995 |
| 33/40 | 0.000169146184 | 0.033392700245 |
| 17/20 | 0.000091298434 | 0.028238572946 |
| 6/7 | 0.000075111026 | 0.026762424995 |
| 7/8 | 0.000044028230 | 0.023417121871 |
| 8/9 | 0.000027486449 | 0.020815219441 |
| 9/10 | 0.000018033800 | 0.018733697497 |
| 37/40 | 0.000005705982 | 0.014050273123 |
| 16/17 | 0.000002159181 | 0.011019822057 |
| 19/20 | 0.000001127105 | 0.009366848749 |
| 32/33 | 0.000000152064 | 0.005676878030 |
| 39/40 | 0.000000070444 | 0.004683424375 |
| 64/65 | 0.000000010102 | 0.002882107308 |
| 99/100 | 0.000000001803 | 0.001873369750 |
| 118/119 | 0.000000000899 | 0.001564837783 |
| 128/129 | 0.000000000651 | 0.001443532212 |
| left limsup, normalized | 0 | 0.186215655250 |

**Between rows:** divide each raw endpoint at `a` by `1-a`. For `S(d)`
take the minimum upper from `a <= d` (also 1), and the maximum lower
from `a >= d` (also 0). Multiply by `s`. Do not interpolate. The
[proof](PAPER.md) also gives `max(s-h_2(d), -log2(1-s^4/8))`
as a lower for every `d`; thus capacity tends to one at zero deletion.
At complete deletion raw capacity is zero, not the normalized limit.

**Continuous small-deletion bounds.** Put
`A1 = 1 + (1 - sum_{i>=1} i ln(i)/2^(i+1))/ln(2)` and
`D(d) = 1 + d log2(d) - A1 d`. Here
`1.154163765109574 < A1 < 1.154163765109575`. Also take the minimum
with the following raw bounds at the requested rate, not just at the
displayed grid. Where intervals overlap use the smaller coefficient.

| Deletion probability | Upper in bits per input |
| --- | --- |
| `0 < d <= 1/4096` | `D(d) + 1.730359 d^2` |
| `0 < d <= 1/2048` | `D(d) + 1.83 d^2` |
| `0 < d <= 1/10` | `D(d) + 1.88 d^2` |
| `1/10 <= d <= 1/5` | `D(d) + 1.84 d^2` |

`python3 -B -I -O verify/bounds.py --only bands` checks the dyadic
tail constants and both ends of 53 closed intervals (37 low-band + 16 high-band) with a curvature
allowance. The analytical transfer is in Section 5 of `PAPER.md` (§4.6 of `paper/paper.pdf`).

`verify/anchors.json` gives normalized upper ceilings. In the `odds`
list, zero means no gap charge; any signed energy is still paid.
A final inverse-odds cutoff `R` and an intermediate `odds_inv` value
`H` require `d >= max(1-(1-anchor)/(1+H), R/(1+R))`. Missing
first-thinning cutoffs are zero. In particular the `6/7` raw
anchor of `z086` does **not** license its use before `118/119`.
The `q` entries use single actions and the `r` entries disjoint pairs
with their own signed energies. Each row below is an **alternative**
bound on `S(d)`. Prices must not be combined, even within one bank.

| From | Bank | Upper per survivor |
| ---: | --- | ---: |
| 9/40 | z225 | 0.425440193093 |
| 11/40 | z275 | 0.376812549361 |
| 13/40 | z325 | 0.331593696555 |
| 5/8 | z625 | 0.213958980316 |
| 13/20 | r065 | 0.208430361957 |
| 7/10 | r070 | 0.203188636656 |
| 3/4 | r075 | 0.197262158871 |
| 4/5 | r080 | 0.190815429971 |
| 17/20 | q085 | 0.188465864865 |
| 17/20 | r085 | 0.188257152969 |
| 6/7 | q086 | 0.187554964963 |
| 6/7 | r086 | 0.187336974962 |
| 118/119 | z086 | 0.186215696167 |
| 128/129 | q085 | 0.188462604484 |
| 128/129 | r085 | 0.188253990841 |
| 128/129 | q086 | 0.187553109733 |
| 128/129 | r086 | 0.187335041726 |
| 128/129 | z086 | 0.186215655250 |

The five `o` points at `1/20`, `1/10`, `1/8`, `3/20` and `7/40`
use the 19-mark construction in the paper. The `n` points use
20 marks. The `q025`, `q035` and
`q375` points are at `1/4`, `7/20` and `3/8`. The four `m` entries
use the balanced raw-code bound and pay `479/480` of their log-pressure.

The operational lower estimates apart from the elementary independent-bit
bound use `capacity_quartic_lower` and `capacity_half_lower` in
`lean4/DeletionCapacity/Operational/Lower.lean`. The upper table uses
the analytical proof and exhaustive integer calculations; it is not
a table of kernel theorems. Separate kernel results include
`ThreeQuarters.sharpened`: `S(d) <= 0.208220991` from `3/4`, and
`BelowFifth.sharpened`: `S(d) <= 0.19898959` from `4/5`. The latter
also has an upper-limit corollary strictly below `1/5`.
`Upper.Bounds.all_d` combines certified normalized upper coefficients
`0.76978535`, `0.63319424`, `0.48`, `0.248947855`, `0.208220991`,
`0.19898959` at `1/20`, `1/10`, `1/2`, `13/20`, `3/4`, `4/5`.
Its two-anchor terms include the entropy of the surviving route labels.
