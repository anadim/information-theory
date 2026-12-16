# Positive Multi-User Results: Proofs and Standalone Verifiers

This folder collects the supporting anonymous proof documents (`proofs/`) and standalone, assert-free Python verifiers (`verify/`) for the positive coding theorems, sharp universal guarantees, exact capacities, computable estimators, and polynomial-time criteria summarized alongside the impossibility results in the repository READMEs and [`../RESULTS-TABLES.md`](../RESULTS-TABLES.md).

All twelve verifiers contain zero bare `assert` statements (so `python3 -B -I -O` checks every inequality) and run from a clean checkout with no external archives or network access. Eleven of the twelve use only the Python 3 standard library; `check_broadcast_binary_k2_k3.py` additionally requires 64-bit Linux with `g++` (C++17) and `libmpfr.so.6` (even in default mode) to run its two embedded interval readers.

## Lean 4 Formalizations of Flagship Positive Results

- **Universal one-letter Marton guarantees** (strict $3/4$ for $K = 2$, sharp $1 - \theta(1-\theta)$ ray bound, and strict seven-layer $11/18$ for $K = 3$): standalone 27-module package in [`lean4/`](lean4/) (568 theorems, zero `sorry`, standard axioms only).
- **Exact padded two-unicast capacity & full ordered region** ($C_2 = n - [\beta - b]_+/4$): [`../lean4/ExtraChannels/TwoUnicastPadding.lean`](../lean4/ExtraChannels/TwoUnicastPadding.lean), [`TwoUnicastDAG.lean`](../lean4/ExtraChannels/TwoUnicastDAG.lean), and [`TwoUnicastRegion.lean`](../lean4/ExtraChannels/TwoUnicastRegion.lean).
- **Polynomial-time up-set cut test & executable Picard min-cut solver** (Theorem 1): [`../lean4/PositiveMultiUser/UpSetCutTest.lean`](../lean4/PositiveMultiUser/UpSetCutTest.lean) and [`ClosureAlgorithm.lean`](../lean4/PositiveMultiUser/ClosureAlgorithm.lean).

## Contents

| Topic | Supporting proof | Standalone verifier (`python3 -B -I -O`) |
|---|---|---|
| Binary-input broadcast, $K = 2$ (97.51%) and $K = 3$ (92.5018607%) | [`01-broadcast-binary-k2-k3.md`](proofs/01-broadcast-binary-k2-k3.md) | [`check_broadcast_binary_k2_k3.py`](verify/check_broadcast_binary_k2_k3.py) |
| Binary-input broadcast, arbitrary $K$ (more than 71.58% general; at least 93.45% reflection-symmetric) | [`02-broadcast-binary-allk.md`](proofs/02-broadcast-binary-allk.md) | [`check_broadcast_binary_allk.py`](verify/check_broadcast_binary_allk.py) |
| Arbitrary-alphabet broadcast: sharp $3/4$, $1-\theta(1-\theta)$, $11/18$, and fixed-input floors | [`03-broadcast-sharp-k2-k3.md`](proofs/03-broadcast-sharp-k2-k3.md) | [`check_broadcast_sharp_k2_k3.py`](verify/check_broadcast_sharp_k2_k3.py) |
| Binary-input broadcast additive loss ($< 0.00999$ bit) and midpoint/region estimators | [`04-broadcast-binary-estimators.md`](proofs/04-broadcast-binary-estimators.md) | [`check_broadcast_binary_estimators_bssc.py`](verify/check_broadcast_binary_estimators_bssc.py) |
| Binary-input exact Marton/unicast thresholds ($0.547015512$, $0.578163598$) and half-BSSC | [`05-broadcast-thresholds-bssc.md`](proofs/05-broadcast-thresholds-bssc.md) | [`check_broadcast_binary_estimators_bssc.py`](verify/check_broadcast_binary_estimators_bssc.py) |
| Explicit broadcast separations — $3\times2\times2$, even-blocklength exact, $3\times2\times2\times2$, and $\Theta(n^{-1/2})$ | [`06-broadcast-explicit-separations.md`](proofs/06-broadcast-explicit-separations.md) | [`check_broadcast_separations.py`](verify/check_broadcast_separations.py) |
| Two-user interference channel: exact $13$-bit zero-error capacity and unbounded two-use gains | [`07-interference-2use-exact.md`](proofs/07-interference-2use-exact.md) | [`check_interference_2use.py`](verify/check_interference_2use.py) |
| Two-packet relay channel: exact $C_0 = C = 3$ and finite-block optimum $2^{3n-1}$ | [`08-relay-two-packet-exact.md`](proofs/08-relay-two-packet-exact.md) | [`check_relay_two_packet.py`](verify/check_relay_two_packet.py) |
| Diamond relay channel: exact saturation equivalence and quantitative bounds | [`09-diamond-relay-saturation.md`](proofs/09-diamond-relay-saturation.md) | [`check_diamond_relay.py`](verify/check_diamond_relay.py) |
| Single-unicast index coding: $> 1/14$ nonlinear saving and exact $(184, 185)$ gap | [`10-index-coding-nonlinear.md`](proofs/10-index-coding-nonlinear.md) | [`check_index_coding.py`](verify/check_index_coding.py) |
| Network coding: exact panel and padded two-unicast families, shallow routing | [`11-network-coding-positive.md`](proofs/11-network-coding-positive.md) | [`check_network_coding.py`](verify/check_network_coding.py) |
| Multiple descriptions $(a+\beta)R_X(D)$, distributed source coding, and GF-MAC regimes | [`12-md-source-gfmac-positive.md`](proofs/12-md-source-gfmac-positive.md) | [`check_md_source_gfmac.py`](verify/check_md_source_gfmac.py) |
| Unifying theory: polynomial-time up-set cut test for single-letter optimality | [`13-universal-single-letter-test.md`](proofs/13-universal-single-letter-test.md) | [`check_single_letter_test.py`](verify/check_single_letter_test.py) |

## Quick reproduction

```sh
for f in verify/*.py; do
  python3 -B -I -O "$f" || exit 1
done
```

**Replay scope.** By default, `check_broadcast_binary_k2_k3.py` runs fast exact checks; pass `--full` for the complete exhaustive grid audit of the $K=2$ and $K=3$ binary-input Marton bounds. `check_broadcast_binary_estimators_bssc.py` replays finite algebraic and numerical spot checks, while the full certified analytical proofs of the additive-loss ($< 0.00999$ bit), estimator, and half-BSSC bounds are given in [`proofs/04-broadcast-binary-estimators.md`](proofs/04-broadcast-binary-estimators.md) and [`proofs/05-broadcast-thresholds-bssc.md`](proofs/05-broadcast-thresholds-bssc.md).
