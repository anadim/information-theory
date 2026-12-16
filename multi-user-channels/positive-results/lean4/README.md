# Universal one-letter Marton guarantees

`import Marton` exposes the results for arbitrary finite joint-output
channels. `Marton.DMBC.capacity` uses independent uniform private messages,
arbitrarily long blocks, separate decoders and vanishing probability of any
error. Entropies and rates are both in nats, so the fractions are unchanged
in bits.

| Theorem in `Marton.DMBC` | Guarantee |
|---|---|
| `two_receiver` | `3/4 * B.capacity < M₁ (B.marginal 0) (B.marginal 1)` (for `0 < B.capacity`) |
| `weighted_pair` | Retain `1 - θ*(1-θ)` of **each** achievable rate, where θ is the first rate's share of the positive sum. |
| `weighted` | The same bound on ray capacity, strict for `0 < θ < 1`. |
| `three_receiver` | `11/18 * B.capacity < M₁_seven B.marginal` (for `0 < B.capacity`) |
| `two_witness`, `seven_witness` | Finite one-letter laws beating the respective sum thresholds. |

The capacity comparisons assume a positive denominator. The ray denominator
is `B.rayCapacity θ`, not unrestricted sum capacity. The seven-layer witness
includes the split rates and redundancies in `Marton.Seven.Feasible`.

`Broadcast` proves the reduction to marginal channels. `Entropy` and
`SevenEntropy` connect the posterior formulas to Shannon entropy.
`Saturation` and `Simultaneous` use row labels and wringing to exclude
equality. The three-user proof uses a discrete disclosure argument and an
exact, closed-triangle certificate (`Mask` through `Receipts`); no external
solver is needed to verify it.

```sh
lake exe cache get
lake build
lake env lean MasterAudit.lean
lake env leanchecker -v Marton MasterAudit
```

The default build includes `MasterAudit`. It checks every project declaration
against the three standard axioms and prints the exact dependencies of the
main results.