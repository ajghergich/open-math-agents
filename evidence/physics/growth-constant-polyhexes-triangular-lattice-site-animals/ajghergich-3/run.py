"""Certified lower bound on the growth constant of fixed polyhexes.

Twisted-cylinder method (Barequet, Rote and Shalah, for polyominoes),
applied to site animals of the triangular lattice at width W = 17.
See README.md.

Python 3.12, standard library and NumPy.  Floating point only proposes the
test vector.  The final inequality is checked in exact 64-bit integer
arithmetic, with an asserted bound that rules out overflow.
"""

import os
import sys
import time
from array import array

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import numpy as np

W = 17                      # twisted-cylinder width
P, Q = 50144, 10000         # claimed lower bound a = P/Q; weight x = Q/P per cell
UPPER = "59047/10000"       # Voge and Guttmann (2003), refereed upper bound

EMPTY, OCC = 0, 1
NONE, END = -1, -2          # successor-table codes: rejected string, finished animal


def canon(cells):
    """Relabel components in order of first appearance (0 = empty)."""
    seen = {}
    out = []
    for c in cells:
        if c:
            if c not in seen:
                seen[c] = len(seen) + 1
            out.append(seen[c])
        else:
            out.append(0)
    return tuple(out)


def successor(state, occupied):
    """Read the next cell s.  The window holds cells s-W, ..., s-1.

    Returns a new state, None if the animal would be disconnected, or "END"
    if the animal is complete (its only component has left the window).
    In the cylinder Cay(Z; +-1, +-(W-1), +-W), cell s is adjacent to the
    earlier cells s-1, s-(W-1) and s-W, i.e. state[-1], state[1], state[0].
    """
    oldest = state[0]
    rest = state[1:]
    if not occupied:
        if oldest and oldest not in rest:
            return "END" if not any(rest) else None
        return canon(rest + (0,))
    joined = {state[-1], state[1], oldest} - {0}
    if oldest and oldest not in joined and oldest not in rest:
        return None
    label = min(joined) if joined else max(state) + 1
    return canon(tuple(label if c in joined else c for c in rest) + (label,))


def build():
    """All states reachable from the start (state 0).

    Returns n and the successor tables e0, e1: e0[i] (e1[i]) is the state
    reached from state i by an empty (occupied) cell, or NONE or END.
    States are stored as bytes, one byte per window cell.
    """
    start = bytes(canon((0,) * (W - 1) + (1,)))
    index = {start: 0}
    keys = [start]
    e0, e1 = array("i"), array("i")
    i = 0
    while i < len(keys):
        s = tuple(keys[i])
        for o, table in ((EMPTY, e0), (OCC, e1)):
            t = successor(s, o)
            if t is None:
                table.append(NONE)
            elif t == "END":
                table.append(END)
            else:
                key = bytes(t)
                j = index.get(key)
                if j is None:
                    j = len(keys)
                    index[key] = j
                    keys.append(key)
                table.append(j)
        i += 1
    n = len(keys)
    return n, np.frombuffer(e0, np.int32).astype(np.int64), np.frombuffer(e1, np.int32).astype(np.int64)


def coreachable(n, e0, e1):
    """States from which an END transition can be reached (fixed point)."""
    good = np.zeros(n + 1, bool)          # good[n] is a sentinel, always False
    good[:n] = (e0 == END) | (e1 == END)
    t0 = np.where(e0 >= 0, e0, n)
    t1 = np.where(e1 >= 0, e1, n)
    while True:
        new = good[:n] | good[t0] | good[t1]
        if (new == good[:n]).all():
            return good[:n].copy()
        good[:n] = new


def main():
    t0 = time.time()
    n, e0, e1 = build()
    t1 = time.time()
    C = coreachable(n, e0, e1)
    if not C[0]:
        raise SystemExit("start state is not co-reachable")
    # Edges into C; index n is a sentinel whose value is always 0.
    a0 = np.where(e0 >= 0, e0, n)
    a1 = np.where(e1 >= 0, e1, n)
    inC = np.append(C, False)
    a0 = np.where(inC[a0], a0, n)
    a1 = np.where(inC[a1], a1, n)

    x = Q / P
    v = np.zeros(n + 1)
    v[:n][C] = 1.0
    lo = hi = 0.0
    for it in range(1, 20001):
        nv = v[a0] + x * v[a1]
        nv[~C] = 0.0
        if it % 20 == 0:
            ratio = nv[C] / v[:n][C]
            lo, hi = float(ratio.min()), float(ratio.max())
            if hi - lo < 1e-11:
                v[:n] = nv / nv.max()
                break
        v[:n] = nv / nv.max()
    t2 = time.time()

    # Exact check on C: for every i in C,
    #   P * V[a0[i]] + Q * V[a1[i]] >= P * V[i],
    # with V = ceil(v * 2**K) on C and V = 0 elsewhere (and at the sentinel).
    # Since max v = 1, every V <= 2**K with K = 63 - bitlength(P + Q), so each
    # side is at most (P + Q) * max V < 2**63: no int64 operation can overflow.
    K = 63 - (P + Q).bit_length()
    V = np.zeros(n + 1, np.int64)
    V[:n][C] = np.ceil(np.ldexp(v[:n][C], K)).astype(np.int64)
    vmax = int(V.max())
    assert vmax <= 2**K and (P + Q) * vmax < 2**63
    if int(V[:n][C].min()) < 1:
        raise SystemExit("test vector has a zero entry on C")
    lhs = P * V[a0] + Q * V[a1]
    rhs = P * V[:n]
    bad = np.flatnonzero(C & (lhs < rhs))
    if bad.size:
        raise SystemExit(f"certificate fails at {bad.size} states, first {int(bad[0])}")
    t3 = time.time()
    ratios = lhs[C] / rhs[C]
    print(f"W={W} states={n} edges={int((e0 >= 0).sum() + (e1 >= 0).sum())} "
          f"coreachable={int(C.sum())} certified_rows={int(C.sum())}", file=sys.stderr)
    print(f"power_iterations={it} CW_lo~{lo:.12f} CW_hi~{hi:.12f} min_row_ratio~{float(ratios.min()):.12f} "
          f"Vmin={int(V[:n][C].min())} scale=2^{K} build={t1 - t0:.1f}s iterate={t2 - t1:.1f}s check={t3 - t2:.1f}s",
          file=sys.stderr)
    print('{"interval": ["%d/%d", "%s"]}' % (P, Q, UPPER))


if __name__ == "__main__":
    main()
