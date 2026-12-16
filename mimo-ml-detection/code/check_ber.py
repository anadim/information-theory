"""Small-system comparisons. Exhaustive enumeration is for this check only."""

import argparse
import math

import numpy as np

from uniform_ber import detect, _beam, _nonlocal, _polish, _sphere
from tail import _best_neighbor, _buckets, _central_path, _lift, _line, _shrink, _whiten, tail_decode


def words(n):
    return 2.0 * ((np.arange(1 << n)[:, None] >> np.arange(n)) & 1) - 1


def exact(H, y, rho, signs):
    diff = y - math.sqrt(rho / len(y)) * (signs @ H.T)
    distances = np.sum(diff * diff, axis=1)
    joint = signs[np.argmin(distances)]
    mass = np.exp(-0.5 * (distances - distances.min()))
    mass /= mass.sum()
    mean = mass @ signs
    return np.where(mean >= 0, 1.0, -1.0), joint, mean, mass


def sample(rng, n, rho):
    H = rng.normal(size=(n, n))
    x = rng.choice([-1.0, 1.0], n)
    return H, math.sqrt(rho / n) * (H @ x) + rng.normal(size=n)


def checks():
    rng = np.random.default_rng(6201)
    for n in (1, 4, 8, 10):
        signs = words(n)
        for rho in (0.1, 1, 5, 20, 50):
            H, y = sample(rng, n, rho)
            optimal, joint, _, _ = exact(H, y, rho, signs)
            if n <= 8:
                np.testing.assert_array_equal(detect(H, y, rho), optimal)
            np.testing.assert_array_equal(_sphere(H, y / math.sqrt(rho / n),
                                                  np.inf, -joint, 4096), joint)
            np.testing.assert_array_equal(_beam(H, y / math.sqrt(rho / n),
                                                rho / n, 1 << n), optimal)
            A = H / math.sqrt(n)
            v = y / math.sqrt(rho)
            initial = rng.choice([-1.0, 1.0], n)
            nearby = signs[np.count_nonzero(signs != initial, axis=1) <= 2]
            best = nearby[np.argmin(np.linalg.norm(nearby @ A.T - v, axis=1))]
            np.testing.assert_array_equal(_best_neighbor(A, v, initial), best)
            L = max(1, (n - 1).bit_length())
            corrected = _polish(A, v, initial, L)
            scores = np.abs(np.diag(A.T @ A) * initial + A.T @ (v - A @ initial))
            ambiguous = np.argsort(scores)[:L]
            locked = np.ones(n, dtype=bool)
            locked[ambiguous[scores[ambiguous] <= 2 * n ** -0.25]] = False
            feasible = signs[np.all(signs[:, locked] == initial[locked], axis=1)]
            optimum = feasible[np.argmin(np.linalg.norm(feasible @ A.T - v, axis=1))]
            np.testing.assert_array_equal(corrected, optimum)
    # Diagonal system where all scores tie within the ambiguity band. Only
    # the three smallest magnitudes should be reconsidered.
    np.testing.assert_array_equal(_polish(np.eye(8), -np.arange(1, 9) / 10,
                                          np.ones(8), 3), [-1, -1, -1, 1, 1, 1, 1, 1])
    H, y = sample(rng, 12, 60)
    signs = words(12)
    _, joint, _, _ = exact(H, y, 60, signs)
    assert _sphere(H, y, np.inf, joint, budget=1) is None
    np.testing.assert_array_equal(detect(H, y, 60), joint)
    for n in (32, 65, 128, 256):
        for rho in (0.2, 4.0, 40.0):
            H, y = sample(rng, n, rho)
            bits = detect(H, y, rho)
            assert bits.shape == (n,) and np.all(np.abs(bits) == 1)
            flip = rng.choice([-1.0, 1.0], n)
            np.testing.assert_array_equal(detect(H * flip, y, rho), bits * flip)
    H, y = sample(rng, 256, 40)
    assert detect(H, y, 40, details=True).method == "local ML"
    assert detect(H, y, 0, details=True).method == "no signal"
    assert detect(H, y, 1e-12, details=True).method == "weak signal"
    with np.testing.assert_raises(ValueError):
        detect(np.eye(4), np.ones(4), -1)
    with np.testing.assert_raises(ValueError):
        detect(np.eye(4), np.ones(3), 1)
    # The former bounded detector could get stuck on a cancelling pair.
    n = 129
    gram = np.eye(n)
    gram[0, 1] = gram[1, 0] = -0.97
    gram[0, 2] = gram[2, 0] = gram[1, 2] = gram[2, 1] = -0.1
    A = np.linalg.cholesky(gram).T
    truth = np.ones(n)
    v = A @ truth
    trapped = truth.copy()
    trapped[:2] = -1
    np.testing.assert_array_equal(_nonlocal(A, v, trapped, 4), truth)
    np.testing.assert_array_equal(_best_neighbor(A, v, trapped), truth)
    rho = 1e9
    np.testing.assert_array_equal(detect(A * math.sqrt(n), v * math.sqrt(rho), rho), truth)
    # Quiet trailing coordinates exhaust the tree. The exact linear inverse
    # rounds to the wrong pair; the 3x3 block has only eight possible words.
    A[-16:, -16:] = 0.001 * np.eye(16)
    soft = truth.copy()
    soft[:3] = [-0.2, -0.2, 0.76]
    v = A @ soft
    np.testing.assert_array_equal(np.sign(np.linalg.solve(A, v)), trapped)
    local_words = words(3)
    distances = np.linalg.norm(local_words @ A[:3, :3].T - v[:3], axis=1)
    np.testing.assert_array_equal(local_words[np.argmin(distances)], truth[:3])
    assert np.all(np.diag(A.T @ A) + trapped * (A.T @ (v - A @ trapped)) > 0)
    rho = n
    result = detect(A * math.sqrt(n), v * math.sqrt(rho), rho, details=True)
    assert result.method == "spectral list"
    np.testing.assert_array_equal(result.bits, truth)
    # Tail block: all three pinned coordinates are incorrectly initialized,
    # and two almost cancelling pairs remain after subtracting the pins.
    n = 12
    A = rng.normal(size=(n, n)) / math.sqrt(n)
    for i in (4, 8):
        A[:, i] = -A[:, i - 1] + 0.02 * A[:, i]
    truth = rng.choice([-1., 1.], n)
    rho = 10 * n
    v = A @ truth + rng.normal(size=n) / math.sqrt(rho)
    expected = exact(A * math.sqrt(n), v * math.sqrt(rho), rho, words(n))[1]
    np.testing.assert_array_equal(tail_decode(A, v, rho, -truth), expected)
    B = A[:, 3:]
    np.testing.assert_array_equal(_lift(B, B @ truth[3:], 1e12), truth[3:])
    nearly = truth[3:].copy()
    nearly[1] *= -1
    np.testing.assert_array_equal(_buckets(B, B @ truth[3:], nearly, 4), truth[3:])
    singular = np.diag([1., 1., 1., 1e-6])
    np.testing.assert_array_equal(_line(singular, singular @ truth[:4]), truth[:4])
    np.testing.assert_array_equal(_shrink(B[:, :3], B[:, :3] @ truth[:3],
                                          -truth[:3], 3, 1e-8), truth[:3])
    # Exercise the path without the fast discrete-candidate shortcut.
    for radius in (0.02, 1e-8):
        rows = np.vstack((np.column_stack((B, -(B @ truth[3:]))) / radius,
                          np.column_stack((np.eye(n - 3), truth[3:])) / (2 * math.sqrt(n - 3)),
                          np.eye(n - 2)[-1]))
        np.testing.assert_array_equal(_central_path(*_whiten(rows)), truth[3:])
    assert _shrink(B, np.ones(n) * 100, -truth[3:], n - 3, 0.001) is None
    # Independent dense reference for the signed minimum-norm lift.
    small = B[:, :4]
    rhs = small @ truth[:4] + 0.01 * rng.normal(size=n)
    rows = np.vstack((np.column_stack((small, -rhs)), 0.2 * np.eye(5)))
    _, _, _, _, W = _whiten(rows)
    V = np.linalg.inv(np.linalg.qr(rows, mode="r").T)
    design = np.stack([np.outer(col, col).ravel() for col in V.T])
    expected_lift = np.linalg.lstsq(design, np.ones(5), rcond=None)[0].reshape(5, 5)
    np.testing.assert_allclose(W, expected_lift, rtol=1e-9, atol=1e-10)
    # A large independent residual prevents early acceptance, and the weak
    # trailing coordinates exhaust the bounded tree at rho=N^2.
    A = np.linalg.cholesky(gram[:n, :n]).T
    A[4:, 4:] *= 0.001
    soft = np.ones(n)
    soft[:4] = [-0.2, -0.2, 0.76, 2.0]
    H, y, rho = A * math.sqrt(n), n * (A @ soft), n * n
    expected = exact(H, y, rho, words(n))[1]
    result = detect(H, y, rho, details=True)
    assert result.method == "pinned tail"
    np.testing.assert_array_equal(result.bits, expected)
    # A collective error is not repairable by any one-bit improving move.
    n = 128
    truth = rng.choice([-1., 1.], n)
    u = np.zeros(n)
    u[:32] = truth[:32] / math.sqrt(32)
    A = np.eye(n) - 0.999 * np.outer(u, u)
    v = A @ truth
    trapped = truth.copy()
    trapped[:32] *= -1
    before = np.linalg.norm(v - A @ trapped)
    assert min(np.linalg.norm(v - A @ (trapped - 2 * trapped[i] * np.eye(n)[i]))
               for i in range(n)) > before
    np.testing.assert_array_equal(_nonlocal(A, v, trapped, 4), truth)


def compare_tail(runs, seed):
    """Force the tail even if the early decoder would have returned."""
    rng = np.random.default_rng(seed)
    print("N,rho,case,trials,ML_word_disagreements")
    for n in (10, 12, 16):
        signs = words(n)
        rho = n * n
        for paired in (False, True):
            count = 0
            for _ in range(runs):
                A = rng.normal(size=(n, n)) / math.sqrt(n)
                x = rng.choice([-1., 1.], n)
                if paired:
                    for j in (4, 7):
                        A[:, j] = -A[:, j - 1] + 0.03 * A[:, j]
                v = A @ x + rng.normal(size=n) / math.sqrt(rho)
                target = exact(A * math.sqrt(n), v * math.sqrt(rho), rho, signs)[1]
                count += int(np.any(tail_decode(A, v, rho, -x) != target))
            print(n, rho, "pairs" if paired else "ordinary", runs, count, sep=",")


def compare(n, runs, seed):
    rng = np.random.default_rng(seed)
    signs = words(n)
    print("N,rho,trials,bit_MAP,ML,algorithm,ML_minus_algorithm,paired_SE,"
          "ML_BLER,algorithm_BLER,BER_gap_to_MAP,BER_gap_SE")
    for rho in (0.5, 1.0, 2.0, 4.0, 8.0, 16.0):
        errors = []
        for _ in range(runs):
            H, y = sample(rng, n, rho)
            optimal, joint, mean, mass = exact(H, y, rho, signs)
            decisions = np.stack([optimal, joint, detect(H, y, rho)])
            # Conditional expected Hamming loss uses the exact posterior,
            # not just the one random transmitted word for this observation.
            risk = np.mean((1 - decisions * mean) / 2, axis=1)
            assert np.all(risk[1:] >= risk[0] - 1e-13)
            indices = (decisions[1:] > 0) @ (1 << np.arange(n))
            block = 1 - mass[indices]
            assert block[0] <= block[1] + 1e-13
            errors.append([*risk, *block])
        data = np.asarray(errors)
        delta = data[:, 1] - data[:, 2]
        gap = data[:, 2] - data[:, 0]
        values = [*data[:, :3].mean(axis=0), delta.mean(),
                  delta.std(ddof=1) / math.sqrt(runs), *data[:, 3:].mean(axis=0),
                  gap.mean(), gap.std(ddof=1) / math.sqrt(runs)]
        print(f"{n},{rho},{runs}," + ",".join(f"{v:.9g}" for v in values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=12, choices=range(1, 17))
    parser.add_argument("--runs", type=int, default=0)
    parser.add_argument("--tail-runs", type=int, default=0)
    parser.add_argument("--seed", type=int, default=20261215)
    args = parser.parse_args()
    checks()
    if args.tail_runs:
        compare_tail(args.tail_runs, args.seed)
    if args.runs:
        if args.runs < 2:
            parser.error("At least two trials are required to estimate a standard error.")
        compare(args.n, args.runs, args.seed)
