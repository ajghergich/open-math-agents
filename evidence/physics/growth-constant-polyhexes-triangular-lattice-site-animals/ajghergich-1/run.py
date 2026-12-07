"""Certify an upper bound for triangular-lattice site animals."""

from itertools import combinations
import json

import numpy as np


DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
# Child frames point in the direction from their parent to their root.
ORDER = (5, 0, 1, 2, 3, 4)
RADIUS = 4
SCALE = 100_000
MAX_WEIGHT = 2 * SCALE
MAX_ROUNDS = 600
BOUND_NUMERATOR = 561
BOUND_DENOMINATOR = 100
INT64_MAX = (1 << 63) - 1


def rotate(x, y, turns):
    """Rotate axial triangular-lattice coordinates by 60 degrees per turn."""
    for _ in range(turns):
        x, y = -y, x + y
    return x, y


def recurrence():
    domain = []
    for x in range(-RADIUS, RADIUS + 1):
        for y in range(-RADIUS, RADIUS + 1):
            distance = max(abs(x), abs(y), abs(x + y))
            if distance <= RADIUS:
                domain.append((x, y))
    bits = {point: 1 << idx for idx, point in enumerate(domain)}
    center = bits[0, 0]
    neighbors = [bits[point] for point in DIRECTIONS]
    # Mark the sites excluded by belonging to a different component.
    exclusion = []
    recentering = []
    for direction, (dx, dy) in enumerate(DIRECTIONS):
        exclusion.append(neighbors[direction] | sum(bits[dx + x, dy + y] for x, y in DIRECTIONS))
        pairs = []
        for (x, y), source in bits.items():
            point = rotate(x - dx, y - dy, (-direction) % 6)
            if point in bits:
                pairs.append((source, bits[point]))
        recentering.append(pairs)

    # Components have pairwise nonadjacent representatives. Their order is fixed.
    choices = []
    for count in range(4):
        for labels in combinations(ORDER, count):
            if any((i - j) % 6 in (1, 5) for i, j in combinations(labels, 2)):
                continue
            selected = sum(neighbors[k] for k in labels)
            children = []
            for k in labels:
                forbidden = center | sum(neighbors[i] for i in ORDER[:ORDER.index(k)])
                for other in labels:
                    if other != k:
                        forbidden |= exclusion[other]
                children.append((k, forbidden))
            choices.append((selected, children))

    # The lexicographically first site of each translation class is at the origin.
    root = neighbors[2] | neighbors[3] | neighbors[4]
    states = [root]
    state_index = {root: 0}
    rows = []
    for state in states:
        row = []
        for selected, children in choices:
            if state & selected:
                continue
            term = []
            for direction, forbidden in children:
                previous = state | forbidden
                child = sum(target for source, target in recentering[direction] if previous & source)
                assert child & center == 0
                if child not in state_index:
                    state_index[child] = len(states)
                    states.append(child)
                term.append(state_index[child])
            row.append(tuple(term))
        rows.append(row)
    return states, rows


def compile_rows(rows):
    count = len(rows)
    offsets = np.cumsum([0] + [len(row) for row in rows], dtype=np.intp)
    # The extra state has weight exactly 1, padding each term to degree three.
    indices = np.full((3, offsets[-1]), count, dtype=np.intp)
    position = 0
    for row in rows:
        for term in row:
            for branch, child in enumerate(term):
                indices[branch, position] = child
            position += 1
    return indices, offsets


def next_weights(weights, indices, offsets, p, q):
    if not (0 <= weights.min() and weights.max() <= MAX_WEIGHT):
        raise ValueError("weights exceed the range proved safe for exact arithmetic")
    denominator = p * SCALE**2
    max_terms = int(np.max(np.diff(offsets)))
    assert q * max_terms * MAX_WEIGHT**3 + denominator - 1 <= INT64_MAX
    products = weights[indices[0]] * weights[indices[1]] * weights[indices[2]]
    totals = np.add.reduceat(products, offsets[:-1])
    return (q * totals + (denominator - 1)) // denominator


def solve(indices, offsets, p, q):
    weights = np.zeros(len(offsets), dtype=np.int64)
    weights[-1] = SCALE
    for iteration in range(1, MAX_ROUNDS + 1):
        following = next_weights(weights, indices, offsets, p, q)
        if np.all(following <= weights[:-1]):
            return iteration, weights
        weights[:-1] = following
    raise ValueError("no supersolution within the iteration limit")


if __name__ == "__main__":
    states, rows = recurrence()
    indices, offsets = compile_rows(rows)
    del states, rows
    iteration, weights = solve(indices, offsets, BOUND_NUMERATOR, BOUND_DENOMINATOR)
    print(f"states={len(weights) - 1} terms={offsets[-1]} rounds={iteration} "
          f"largest_weight={int(weights.max())} root_weight={int(weights[0])}")
    print(json.dumps({"interval": ["4.80", f"{BOUND_NUMERATOR}/{BOUND_DENOMINATOR}"]}))
