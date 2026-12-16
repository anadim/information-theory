"""Bit-first detection for y = sqrt(rho / N) H x + w, real iid Gaussian H,w.

Use detect(H, y, rho) for bounded work. No uncapped search is used.
Inputs are in linear SNR units, not dB. Requires only NumPy.
"""

import math
from typing import NamedTuple

import numpy as np


class Decision(NamedTuple):
    bits: np.ndarray
    method: str


def _sign(x):
    return np.where(x >= 0, 1.0, -1.0)


def _amp(A, v, inv_s, rounds, damping=1.0):
    """Yield bit decisions, using the posterior variance to track AMP noise."""
    n, p = A.shape
    x = np.zeros(p)
    r = v.copy()
    variance = inv_s + p / n
    for _ in range(rounds):
        field = x + A.T @ r
        yield _sign(field)
        posterior = np.tanh(field / variance)
        uncertainty = np.sum(1 - posterior * posterior) / n
        correction = uncertainty / variance
        residual = v - A @ posterior + correction * r
        x += damping * (posterior - x)
        r += damping * (residual - r)
        variance += damping * (inv_s + uncertainty - variance)
        variance = max(variance, inv_s)


def _parallel(A, v, inv_s, levels, warm, extra=0):
    x = np.zeros(A.shape[1])
    steps = min(levels, math.ceil(inv_s ** -0.25))
    for _ in range(steps):
        x += A.T @ (v - A @ x) / 16
    x = _sign(x)
    if np.linalg.norm(v - A @ warm) < np.linalg.norm(v - A @ x):
        x = warm
    diag = np.einsum("ij,ij->j", A, A)
    for _ in range(4 * levels + 80 + extra):
        updated = _sign(diag * x + A.T @ (v - A @ x))
        if np.array_equal(updated, x):
            break
        x = updated
    return x


def _polish(A, v, x, L):
    """Search only the subcube of nearly tied coordinates, never more than 2N words."""
    residual = v - A @ x
    scores = np.einsum("ij,ij->j", A, A) * x + A.T @ residual
    idx = np.flatnonzero(np.abs(scores) <= 2 * len(x) ** -0.25)
    if not len(idx):
        return x
    if len(idx) > L:
        idx = idx[np.argsort(np.abs(scores[idx]), kind="stable")[:L]]
    local = A[:, idx]
    target = residual + local @ x[idx]
    gram, field = local.T @ local, local.T @ target
    # Enumerate relative flips so neither exponential storage nor large bit shifts
    # are needed. The original word is always one of the candidates.
    best = x.copy()
    best_cost = float("inf")
    for start in range(0, 1 << len(idx), 256):
        masks = np.arange(start, min(start + 256, 1 << len(idx)))
        words = x[idx] * (1 - 2 * ((masks[:, None] >> np.arange(len(idx))) & 1))
        costs = np.sum(words * (words @ gram - 2 * field), axis=1)
        i = np.argmin(costs)
        if costs[i] < best_cost:
            best_cost = costs[i]
            best[idx] = words[i]
    return best


def _beam(A, v, s, width=256):
    """Marginalize over a bounded QR list, without using a joint hard decision."""
    n, p = A.shape
    Q, R = np.linalg.qr(A, mode="reduced")
    b = Q.T @ v
    words = np.zeros((1, p))
    dist = np.zeros(1)
    for j in range(p - 1, -1, -1):
        predicted = words[:, j + 1:] @ R[j, j + 1:] if j < n else 0
        target = b[j] - predicted if j < n else 0
        scale = R[j, j] if j < n else 0
        costs = np.concatenate([dist + (target + scale) ** 2,
                                dist + (target - scale) ** 2])
        keep = np.argsort(costs, kind="stable")[:width]
        length = len(words)
        words = words[keep % length]
        words[:, j] = np.where(keep < length, -1.0, 1.0)
        dist = costs[keep]
    weights = np.exp((-0.5 * s) * (dist - dist.min()))
    return _sign(weights @ words)


def _select(H, y, rho, levels):
    p = H.shape[1]
    h = min(p // 64, math.ceil(p ** (2 / 3))) if p >= 256 else 0
    n = p - h
    s = rho * n / p
    A, v = H[:n] / math.sqrt(n), y[:n] / math.sqrt(s)
    if p <= 20 or (p <= 64 and s >= 6):
        return _beam(A, v, s, width=1024)
    damped = list(_amp(A, v, 1 / s, 8 * levels + 16, damping=0.65))
    preferred = damped[-1]
    if not h and s < 6:
        return preferred
    candidates = list(_amp(A, v, 1 / s, 6 * levels + 8))
    warm = min([*damped, *candidates], key=lambda x: np.linalg.norm(v - A @ x))
    cleaned = _parallel(A, v, 1 / s, levels, warm)
    if not h:
        return min([warm, cleaned], key=lambda x: np.linalg.norm(v - A @ x))
    # Penalize switching away from the soft/list estimate when validation
    # has few rows. The penalty vanishes with the holdout size.
    pool = np.stack([preferred, *candidates, *damped, cleaned])
    residuals = pool @ (H[n:].T * math.sqrt(rho / p)) - y[n:]
    scores = np.mean(residuals * residuals, axis=1)
    scores[1:] += 2 * (1 + rho) / math.sqrt(h)
    return pool[np.argmin(scores)]


def _sphere(A, v, radius2, fallback, budget):
    """Return None on budget exhaustion, never an uncertified partial answer."""
    Q, R = np.linalg.qr(A)
    b = Q.T @ v
    p = len(b)
    x = np.empty(p)
    best = fallback
    stack = [(p - 1, 0.0, 0)]
    while stack:
        if not budget:
            return None
        budget -= 1
        j, cost, branch = stack.pop()
        if cost > radius2:
            continue
        if j < 0:
            radius2, best = cost, x.copy()
            continue
        target = b[j] - R[j, j + 1:] @ x[j + 1:]
        nearest = 1.0 if R[j, j] * target >= 0 else -1.0
        if branch == 0:
            stack.append((j, cost, 1))
        x[j] = nearest if branch == 0 else -nearest
        stack.append((j - 1, cost + (target - R[j, j] * x[j]) ** 2, 0))
    return best


def _weak_space(A, v, J):
    """Keep both the truncated center and the complete least-squares candidate."""
    left, singular, right = np.linalg.svd(A, full_matrices=False)
    strong = singular > 1 / J
    projected = left.T @ v
    center = right[strong].T @ (projected[strong] / singular[strong])
    usable = singular > np.finfo(float).eps * len(v) * singular.max()
    least_squares = right[usable].T @ (projected[usable] / singular[usable])
    return center, right[~strong].T, _sign(least_squares)


def _coarse_centers(A, v, center, V, J, width, depth):
    """Use the identities x_i^2=1 to find directions of missing signal."""
    if V.shape[1] == 0:
        return [center]
    p = len(center)
    step = math.sqrt(p) / J
    states = [center]
    for _ in range(depth):
        children = []
        for z in states:
            children.append(z)
            b = _sign(z * z - np.mean(z * z))
            b -= b.mean()
            linear = V.T @ (b * z)
            length = np.linalg.norm(linear)
            if length:
                update = V @ (linear / length) * step
                children.extend((z + update, z - update))
            values, vectors = np.linalg.eigh(V.T @ (b[:, None] * V))
            for i in np.argsort(-np.abs(values), kind="stable")[:J]:
                update = (V @ vectors[:, i]) * step
                children.extend((z + update, z - update))
        if len(children) <= width:
            states = children
        else:
            scores = np.linalg.norm(_sign(np.stack(children)) @ A.T - v, axis=1)
            states = [children[i] for i in np.argsort(scores, kind="stable")[:width]]
    return states


def _contract(A, v, seeds, V, J, incumbent):
    """Reduce the distance to the nearest sign word within the affine slice."""
    p = len(incumbent)
    pool = np.stack(seeds)
    best = incumbent
    cost = np.linalg.norm(v - A @ best)
    radius = math.sqrt(p)
    while True:
        signs = _sign(pool)
        scores = np.linalg.norm(signs @ A.T - v, axis=1)
        i = np.argmin(scores)
        if scores[i] < cost:
            best, cost = signs[i], scores[i]
        if radius <= 1 or V.shape[1] == 0:
            return best
        direction = _sign(signs - pool)
        pool += (radius / (J * math.sqrt(p))) * ((direction @ V) @ V.T)
        radius *= 1 - 1 / (J * J)


def _finish(A, v, x, J, width, depth):
    """Allow non-improving moves; keep the best word seen at any depth."""
    best, cost = x, np.linalg.norm(v - A @ x)
    states = [x]
    for _ in range(depth):
        children = {}
        for word in states:
            gains = -word * (A.T @ (v - A @ word))
            for i in np.argsort(-gains, kind="stable")[:min(width, J ** 14)]:
                if gains[i] < 1 / J:
                    break
                child = word.copy()
                child[i] *= -1
                children[child.tobytes()] = child
        if not children:
            break
        pool = np.stack(list(children.values()))
        scores = np.linalg.norm(pool @ A.T - v, axis=1)
        order = np.argsort(scores, kind="stable")[:width]
        if scores[order[0]] < cost:
            best, cost = pool[order[0]], scores[order[0]]
        states = pool[order]
    return best


def _nonlocal(A, v, incumbent, J):
    """A polynomially capped list decoder; no exponential fallback."""
    p = len(incumbent)
    width = math.ceil(p ** (1 / 3))
    levels = max(1, (p - 1).bit_length())
    center, V, direct = _weak_space(A, v, J)
    incumbent = min([incumbent, direct], key=lambda x: np.linalg.norm(v - A @ x))
    seeds = _coarse_centers(A, v, center, V, J, width, min(levels, J * J))
    nearest = _contract(A, v, seeds, V, J, incumbent)
    return _finish(A, v, nearest, J, width, min(levels, J ** 8))


def _high_snr(A, v, rho, incumbent, J):
    """The quick test is statistical. Only a completed radius search is exact ML."""
    p = len(incumbent)
    residual = v - A @ incumbent
    field = A.T @ residual
    squared = residual @ residual
    if (squared <= 1.5 * p / rho
            and np.max(np.abs(field)) <= 1 / 3
            and np.all(np.einsum("ij,ij->j", A, A) + incumbent * field >= 0)):
        return Decision(incumbent, "residual test")
    exact = _sphere(A, v, squared, incumbent, budget=8 * p)
    if exact is not None:
        return Decision(exact, "certified tree")
    if rho / p < J ** (1 / 64):
        return Decision(_nonlocal(A, v, incumbent, J), "spectral list")
    from tail import tail_decode
    return Decision(tail_decode(A, v, rho, incumbent), "pinned tail")


def detect(H, y, rho, *, details=False):
    """Return a vector of +/-1, or Decision(bits, method) with details=True.

    H is the unscaled N-by-N matrix and y is the physical observation.
    This implementation uses ordinary dense floating-point arithmetic,
    not the subcubic multiplication kernels in the operation-count proof.
    """
    if np.iscomplexobj(H) or np.iscomplexobj(y):
        raise ValueError("This detector requires a real matrix and observation.")
    H, y = np.asarray(H, dtype=float), np.asarray(y, dtype=float)
    if H.ndim != 2 or not H.shape[0] or H.shape[0] != H.shape[1]:
        raise ValueError("H must be a nonempty square matrix.")
    p = H.shape[0]
    if y.shape != (p,) or not np.isfinite(H).all() or not np.isfinite(y).all():
        raise ValueError("Expected finite inputs, with y a vector of length N.")
    if not np.isfinite(rho) or rho < 0:
        raise ValueError("rho must be a finite nonnegative linear SNR.")
    rho = float(rho)
    L = max(1, (p - 1).bit_length())
    levels = 1 + (L - 1).bit_length()
    if rho == 0:
        result = Decision(np.ones(p), "no signal")
    else:
        with np.errstate(over="raise", divide="raise", invalid="raise"):
            if rho < p ** -2:
                result = Decision(_sign(H.T @ y), "weak signal")
            elif p <= 8:
                result = Decision(_beam(H / math.sqrt(p), y / math.sqrt(rho),
                                        rho), "full posterior")
            elif rho <= max(32.0 if p <= 64 else 8.0, L / 8):
                result = Decision(_select(H, y, rho, levels), "bitwise selection")
            else:
                A, v = H / math.sqrt(p), y / math.sqrt(rho)
                candidates = list(_amp(A, v, 1 / rho, 6 * levels + 8))
                candidates.extend(_amp(A, v, 1 / rho, 6 * levels + 8, damping=0.65))
                warm = min(candidates, key=lambda x: np.linalg.norm(v - A @ x))
                if p <= 128 and np.linalg.norm(v - A @ warm) ** 2 > 1.5 * p / rho:
                    beam = _beam(A, v, rho)
                    warm = min([warm, beam], key=lambda x: np.linalg.norm(v - A @ x))
                J = max(4, math.ceil(math.log(p) ** 0.1))
                use_list = rho >= max(p / J, p ** 0.9)
                extra = 2 * L + 4 if not use_list and rho > p ** 0.9 else 0
                bits = _parallel(A, v, 1 / rho, levels, warm, extra)
                if 4 * L / 3 <= rho < 6 * L:
                    bits = _polish(A, v, bits, L)
                    result = Decision(bits, "local ML")
                else:
                    result = Decision(bits, "parallel")
                if use_list:
                    result = _high_snr(A, v, rho, bits, J)
    return result if details else result.bits
