"""Structured all-SNR tail. Only square systems of order N are factored."""

from itertools import combinations, product
import math

import numpy as np


def _line(A, v):
    """Try all rounding cells along the weakest right singular direction."""
    left, singular, right = np.linalg.svd(A, full_matrices=False)
    if singular.size < 2:
        score = float(A[:, 0] @ v)
        return np.array([1.0 if score >= 0 else -1.0])
    keep = singular[:-1] > np.finfo(float).eps * max(A.shape) * singular[0]
    z = right[:-1][keep].T @ ((left[:, :-1][:, keep].T @ v) / singular[:-1][keep])
    q = right[-1]
    active = np.flatnonzero(q != 0)
    order = active[np.argsort(-z[active] / q[active])]
    word = np.where(z >= 0, 1.0, -1.0)
    word[active] = -np.sign(q[active])
    initial = word.copy()
    residual = v - A @ word
    best_cost, best_length = residual @ residual, 0
    for k, i in enumerate(order, 1):
        residual += 2 * word[i] * A[:, i]
        cost = residual @ residual
        if cost < best_cost:
            best_cost, best_length = cost, k
    initial[order[:best_length]] *= -1
    return initial


def _buckets(A, v, candidate, groups):
    """Free the buckets that may contain errors, fixing all other signs."""
    blocks = np.array_split(np.arange(len(candidate)), groups)
    residual = v - A @ candidate
    best, cost = candidate, residual @ residual
    for selected in combinations(range(groups), groups // 4):
        if not selected:
            continue
        idx = np.concatenate([blocks[j] for j in selected])
        local = A[:, idx]
        target = residual + local @ candidate[idx]
        proposal = _line(local, target)
        r = target - local @ proposal
        value = r @ r
        if value < cost:
            best = candidate.copy()
            best[idx] = proposal
            cost = value
    return best


def _schur(left, right, Xleft, Xright):
    mixed = left.T @ Xright
    return ((left.T @ Xleft) * (right.T @ Xright) + mixed * mixed.T) / 2


def _whiten(rows):
    """QR and factored differences avoid subtracting nearly equal outer products."""
    R = np.linalg.qr(rows, mode="r")
    V = np.linalg.solve(R.T, np.eye(R.shape[0]))
    norms = np.linalg.norm(V, axis=0)
    U = V / norms
    b = 1 / norms**2
    left, right = U.copy(), U.copy()
    # For near-parallel columns replace the ith equation by its difference
    # with the last, before normalizing. The right-hand side becomes zero.
    idx = np.flatnonzero(np.abs(U[:, :-1].T @ U[:, -1]) > 0.8)
    if len(idx):
        add = V[:, idx] + V[:, -1:]
        sub = V[:, idx] - V[:, -1:]
        left[:, idx] = add / np.linalg.norm(add, axis=0)
        right[:, idx] = sub / np.linalg.norm(sub, axis=0)
        b[idx] = 0
    coeff = np.linalg.solve(_schur(left, right, left, right), b)
    W = (left * coeff) @ right.T
    return U, left, right, b, (W + W.T) / 2


def _round(U, W):
    return np.where(U[:, :-1].T @ (W @ U[:, -1]) >= 0, 1.0, -1.0)


def _lift(A, v, rho):
    """Signed quadratic lift, with a Schur system of just p+1 rows."""
    d = A.shape[1] + 1
    rows = np.vstack((np.column_stack((A, -v)), np.eye(d) / math.sqrt(rho)))
    U, _, _, _, W = _whiten(rows)
    return _round(U, W)


def _shifted_step(left, right, b, X, shift, slack, weight):
    """Full Newton step in a diagonal-constraint basis plus one trace row."""
    d = len(b)
    XL, XR = X @ left, X @ right
    cross = np.sum(XL * XR, axis=0)
    system = np.empty((d + 1, d + 1))
    system[:d, :d] = _schur(left, right, XL, XR)
    system[d, :d] = system[:d, d] = cross
    system[d, d] = np.sum(X * X) + slack**2
    c = np.append(np.sum(left * right, axis=0), d + 1)
    system += shift**2 * np.outer(c, c)
    # Project the unconstrained Newton step; also cancel accumulated
    # equality residuals rather than doubling them at each iteration.
    rhs = np.append(b, 4.0)
    defect = np.append(np.sum(left * XR, axis=0), np.trace(X) + slack) - shift * c - rhs
    multipliers = np.linalg.solve(system, rhs + 2 * defect + weight * shift**2 * c)
    Y = 2 * X - (XL * multipliers[:-1]) @ XR.T - multipliers[-1] * (X @ X)
    shift = 2 * shift - shift**2 * (weight - c @ multipliers)
    slack = 2 * slack - slack**2 * multipliers[-1]
    return (Y + Y.T) / 2, shift, slack


def _shrink(A, v, word, k, radius):
    """None means the current pins or radius have no usable certificate."""
    if np.linalg.norm(A @ word - v) <= radius:
        return word
    p = len(word)
    d = p + 1
    rows = np.vstack((np.column_stack((A, -v)) / radius,
                      np.column_stack((np.eye(p), -word)) / (2 * math.sqrt(k)),
                      np.eye(d)[-1]))
    U, left, right, b, W = _whiten(rows)
    if np.linalg.norm(W) > 3.01:
        return None
    # A discrete feasible lift is already a certificate; the cone solve
    # is only needed when rounding the linear estimate fails this test.
    direct = _round(U, W)
    if np.count_nonzero(direct != word) <= k and np.linalg.norm(A @ direct - v) <= radius:
        return direct
    return _central_path(U, left, right, b, W)


def _central_path(U, left, right, b, W):
    d = len(b)
    nu = d + 2
    shift = 100 * (7 + 3 * math.sqrt(d))
    eye = np.eye(d)
    X = W + shift * eye
    slack = 4 + shift - np.trace(W)
    weight = nu / shift
    factor = 1 + 0.15 / math.sqrt(nu)
    steps = math.ceil(math.log(2 * d * nu / weight) / math.log(factor)) + 1
    for _ in range(steps):
        weight *= factor
        X, shift, slack = _shifted_step(left, right, b, X, shift, slack, weight)
        if not (shift > 0 and slack > 0 and np.isfinite(X).all()):
            raise ArithmeticError("The floating-point central path lost precision.")
        if shift <= 1 / d:
            W = X - shift * eye
            if np.max(np.abs(np.sum(left * (W @ right), axis=0) - b)) > 1e-6:
                raise ArithmeticError("Diagonal constraints lost precision.")
            np.linalg.cholesky(X)
            return _round(U, W)
    return None


def _best_neighbor(A, v, word):
    """Check every single flip and pair using one Gram matrix."""
    gram = A.T @ A
    cost = np.diag(gram) + word * (A.T @ (v - A @ word))
    i = np.argmin(cost)
    best_cost = min(0.0, cost[i])
    change = [i] if best_cost < 0 else []
    for i in range(len(word) - 1):
        pairs = cost[i] + cost[i + 1:] + 2 * word[i] * word[i + 1:] * gram[i, i + 1:]
        j = np.argmin(pairs)
        if pairs[j] < best_cost:
            change, best_cost = [i, i + 1 + j], pairs[j]
    result = word.copy()
    result[change] *= -1
    return result


def tail_decode(A, v, rho, incumbent):
    """Try the eight pin assignments. No ellipsoid or unbounded tree."""
    n = A.shape[1]
    if n < 8:
        raise ValueError("The tail decoder requires at least eight signs.")
    B = A[:, 3:]
    groups = min(n - 3, max(4, 1 + ((n - 1).bit_length() - 1).bit_length()))
    best = incumbent.copy()
    r = v - A @ best
    best_cost = r @ r
    Q = np.linalg.qr(B, mode="reduced")[0]
    for pin in product((-1.0, 1.0), repeat=3):
        target = v - A[:, :3] @ pin
        # Even the unconstrained fit cannot improve the incumbent here.
        lower = np.linalg.norm(target - Q @ (Q.T @ target))
        if lower > math.sqrt(best_cost) + 32 * n * np.finfo(float).eps * np.linalg.norm(target):
            continue
        first = _line(B, target)
        proposals = [first]
        if math.log2(rho) > n ** 6:
            proposals.append(_lift(B, target, rho))
        else:
            k, candidate = n - 3, first
            for j in range(8 * (n - 1).bit_length() + 1):
                radius = math.sqrt((2**j) * n / rho)
                while k > groups // 4:
                    shrunk = _shrink(B, target, candidate, k, radius)
                    if shrunk is None:
                        break
                    candidate = shrunk
                    k //= 2
                else:
                    proposals.append(_buckets(B, target, candidate, groups))
                    break
        for proposal in proposals:
            residual = target - B @ proposal
            cost = residual @ residual
            if cost < best_cost:
                best, best_cost = np.concatenate((pin, proposal)), cost
    return _best_neighbor(A, v, best)
