BIT-FIRST GAUSSIAN MIMO DETECTION: STRUCTURED SOLVER
====================================================

Requirements: Python 3.10+ and NumPy. Install with `python -m pip install
numpy`. No trained weights, generic conic solver, GPU or internet connection
are needed after installation. See the unified monograph `../paper/paper.pdf` for the complete
algorithm, statistical proofs, and complexity bounds.

    import numpy as np
    from uniform_ber import detect

    rng = np.random.default_rng(7)
    N, rho = 128, 4.0                   # linear SNR, NOT dB
    x = rng.choice([-1., 1.], N)
    H = rng.normal(size=(N, N))         # unscaled, real, unit variance
    y = np.sqrt(rho / N) * (H @ x) + rng.normal(size=N)
    result = detect(H, y, rho, details=True)
    print(result.method, np.mean(result.bits != x))

detect(H, y, rho) returns the sign vector alone. The decoder never needs x.
For dB input convert once: rho = 10 ** (snr_db / 10).

Default: deterministic, bounded work. At fixed SNR it targets the minimum
mean number of wrong bits, not the probability that the entire word is
correct. The two objectives differ even for a uniform sign prior. The small
systems use likelihood-weighted QR lists; the large-system argument uses
adaptive approximate message passing with a held-out residual comparison.
The high-SNR path uses parallel corrections and, near the transition,
enumerates only the least certain coordinates. Starting at
max(N**0.9, N/J), J = max(4, ceil((ln N)**0.1)), a residual test can
accept the fast candidate. Otherwise a QR search gets at most 8N node
visits. If it runs out of budget, the new spectral list decoder searches
the weak singular directions, refines toward +/-1, and can take uphill
moves. Both list widths and depths are capped, even on atypical inputs.
The residual test is statistical, not a certificate on a specific matrix.

Beyond rho = N * J**(1/64), the remaining branch skips the spectral
list and pins three signs in eight ways. It uses rescaled quadratic
constraints and a trace budget, growing the trial radius only on a
rejection. If a discrete candidate fits, the central path is skipped.
The linear lift for log2(rho) > N**6 uses the same small system. There
is no ellipsoid and no uncapped tree. The old solver flags are removed.

The proposed worst-case bound is O(N^(11/4 + epsilon)) for every fixed
epsilon > 0, using the 9/4 matrix multiplication exponent, not standard
NumPy. With dense kernels the operation count for the most
expensive branch is O(N**3.5 log(N)**2), with O(N**2) storage. Under
the Gaussian model the candidate expected bound is O(N**2 log(N)).
These are asymptotic counts, not measured wall-clock speedups.

The candidate theorem is about ideal arithmetic in the large-N limit.
This package is a numerical prototype, not a certified solver for all
real rho. Floating-point solves do not certify the proof's exact
equalities. Very large rho can be outside the range of floating point.
The final tail checks all pairs as well as individual sign flips. The
linear lift is exercised directly in the checks. Some finite-size
branches are deliberately stress tested even when they are not selected
on ordinary Gaussian examples.

The proof concerns the square iid real Gaussian model with independent
equiprobable transmitted signs, known H, independent standard Gaussian
noise and known rho. Results for average risk over this ensemble are not
guarantees on individual channels. Numerical code uses floating point;
it is not a way to estimate vanishingly small risks at arbitrary precision.

Reproduction
------------
Run `python check_ber.py` for the smoke and exact-small-system checks.
Run the following from the extracted directory to regenerate the CSV:

    OPENBLAS_NUM_THREADS=1 python check_ber.py --n 16 --runs 512 --seed 170143

At N=16 the detector keeps at most 1,024 candidate words per QR layer.
Only the comparison script enumerates all 65,536 words. For each generated
matrix and observation it computes the exact posterior and integrates the
bit loss and block loss of all three decisions. Each CSV line averages 512
independent observations. Risks and paired standard errors are fractions,
not percentages. The saved example used NumPy 2.5.5. Do not infer exact
equality from rounded values or a zero observed gap. The proof draft
distinguishes the finite experiment from asymptotic performance.

The separate stress test bypasses early exits and starts the tail from
the negation of the true word. It compares the returned word with the
exhaustive ML word. The "pairs" rows deliberately change the channel
law; they are not samples from the iid Gaussian theorem.

    OPENBLAS_NUM_THREADS=1 python check_ber.py --tail-runs 32 --seed 227304
    OPENBLAS_NUM_THREADS=1 python check_ber.py --tail-runs 32 --seed 935091
