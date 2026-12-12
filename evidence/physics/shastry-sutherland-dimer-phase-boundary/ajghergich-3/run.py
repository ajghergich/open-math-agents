#!/usr/bin/env python3
"""Enclose the dimer phase boundary of the spin-1/2 Shastry-Sutherland model.

The lower check uses two positive-deficit estimates on overlapping clusters.
The upper check constructs an exactly stationary strip state and applies
two layers of gates. Neither check assumes convergence of its proposal.
"""
# SPDX-License-Identifier: Apache-2.0
# See README.md for the math, error bounds, and credits.

import base64
import gc
import itertools
import math
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
import json
import lzma
from math import comb, gcd, isqrt, lcm, prod
import os
import sys

for name in ("VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np



STAR = ((0, 1), (-1, 0), (-1, 2), (1, 0), (1, 2), (-2, 1), (0, -1), (0, 3), (2, 1))


CELL_DIMERS = ((0, 1), (1, 0))


SIDES = tuple(product(range(2), repeat=2))


SECTORS = tuple(product((1, -1), repeat=3))


def endpoints(anchor):
    x, y = anchor
    return ((x, y + 1), (x + 1, y)) if x % 2 else ((x, y), (x + 1, y + 1))


SITES = tuple(site for anchor in STAR for site in endpoints(anchor))


def rotate(site):
    x, y = site
    return 1 - y, x


def glide(site):
    x, y = site
    return y - 1, x + 1


def point_images(site):
    for start in (site, glide(site)):
        for _ in range(4):
            yield start
            start = rotate(start)


def transform_tables(data):
    return tuple(zip(*(point_images(site) for site in data)))


def normalize(word):
    """Pick a representative modulo even translations."""
    word = sorted(word)
    if not word:
        return ()
    dx, dy, _ = word[0]
    dx, dy = dx - (dx % 2), dy - (dy % 2)
    return tuple((x - dx, y - dy, tag) for x, y, tag in word)


def coordinate_word(sites, tag):
    return normalize((*site, tag) for site in sites)


def masks(value):
    while value:
        bit = value & -value
        yield bit
        value ^= bit


def nonzero(poly):
    return {key: coeff for key, coeff in poly.items() if coeff}


def patch_permutations():
    site_index = {site: i for i, site in enumerate(SITES)}
    permutations = set()
    for image in transform_tables(SITES):
        for x, y in SITES:
            dx, dy = x - image[0][0], y - image[0][1]
            if dx % 2 or dy % 2:
                continue
            shifted = tuple((u + dx, v + dy) for u, v in image)
            if set(shifted) == set(SITES):
                permutations.add(tuple(site_index[z] for z in shifted))
    return sorted(permutations)


def geometry_controls():
    cells = [endpoints(anchor) for anchor in CELL_DIMERS]
    dimer_classes = {coordinate_word(edge, 2) for edge in cells}
    square_classes = {coordinate_word((p, (p[0] + dx, p[1] + dy)), 2)
                      for p in SIDES for dx, dy in ((0, 1), (1, 0))}
    assert len(dimer_classes) == 2 and len(square_classes) == 8
    # The linear parts are signed permutations. Their images of both dimer
    # templates cover both templates modulo even translations.
    for image in transform_tables(cells[0] + cells[1]):
        assert {coordinate_word(image[:2], 2), coordinate_word(image[2:], 2)} == dimer_classes
    count = Counter()
    for anchor, (a, b) in zip(CELL_DIMERS, cells):
        x, y = anchor
        apices = ((x, y), (x + 1, y + 1)) if x % 2 else ((x + 1, y), (x, y + 1))
        count.update(coordinate_word((apex, endpoint), 2) for apex in apices for endpoint in (a, b))
    assert count == Counter({edge: 1 for edge in square_classes})
    coverage = Counter()
    for op_image in transform_tables(SITES):
        coverage.update(coordinate_word(op_image[2*i:2*i+2], 2) for i in range(9))
    assert coverage == Counter({edge: 36 for edge in dimer_classes})
    assert len(set(SITES)) == 18
    assert all(max(axis) - min(axis) <= 5 for axis in zip(*SITES))
    print("Geometry OK: eight square bonds covered once per cell; each dimer occurs in 36 images")


def wallpaper(poly):
    result = Counter()
    images = transform_tables(SITES)
    for flipped, phased in poly:
        word = [(bit.bit_length() - 1, bool(bit & flipped) + 2 * bool(bit & phased))
                for bit in masks(flipped | phased)]
        for image in images:
            key = normalize((*image[i], pauli) for i, pauli in word) if word else ()
            result[key] += poly[flipped, phased]
    return nonzero(result)


def physical(coupling):
    # Four times H(g) + (3N/8) I. The two dimers in each cell are triplet
    # projectors. Each square bond occurs once with the positive direction.
    result = Counter({(): 6})
    for tag, sign in ((1, 1), (2, 1), (3, -1)):
        for anchor in CELL_DIMERS:
            result[coordinate_word(endpoints(anchor), tag)] += sign
        for x, y in SIDES:
            for dx, dy in ((0, 1), (1, 0)):
                result[coordinate_word(((x, y), (x + dx, y + dy)), tag)] += sign * coupling
    return nonzero(result)


def perm_mask(mask, permutation):
    return sum(1 << permutation[bit.bit_length() - 1] for bit in masks(mask))


def check_symmetry(poly, permutations):
    comm_x, comm_z = Counter(), Counter()
    for (x, z), value in poly.items():
        if (x & z).bit_count() % 2 or z.bit_count() % 2:
            raise ValueError("Hermiticity or spin-flip symmetry fails")
        for bit in masks(z):
            comm_x[x ^ bit, z] -= 2 * value
        for bit in masks(x):
            comm_z[x, z ^ bit] += 2 * value
        for p in permutations:
            if poly.get((perm_mask(x, p), perm_mask(z, p))) != value:
                raise ValueError("Spatial symmetry fails")
    if nonzero(comm_x) or nonzero(comm_z):
        raise ValueError("Total-spin symmetry fails")


def bell_action(x, z):
    image = sorted((state ^ x, sign * (-1) ** ((state & z).bit_count() % 2))
                   for state, sign in ((1, 1), (2, -1)))
    (first, sign), (second, other) = image
    return (first, second, sign * other), sign


def check_singlet(poly):
    # Sixteen two-spin words map the singlet to signed members of a
    # four-element orthogonal Bell basis. Use its tensor products as labels.
    actions = {(x, z): bell_action(x, z) for x, z in product(range(4), repeat=2)}
    assert len({key for key, _ in actions.values()}) == 4
    result = Counter()
    for (x, z), coeff in poly.items():
        labels = []
        for bit in range(0, 18, 2):
            label, sign = actions[(x >> bit) & 3, (z >> bit) & 3]
            labels.append(label)
            coeff *= sign
        result[tuple(labels)] += coeff
    if nonzero(result):
        raise ValueError("Dimer singlet is not in the kernel")


def traces(permutation, flips):
    unseen = set(range(18))
    lengths = []
    while unseen:
        site = start = min(unseen)
        count = 0
        while site in unseen:
            unseen.remove(site)
            count += 1
            site = permutation[site]
        assert site == start
        lengths.append(count)
    counts = Counter({0: 1})
    for length in lengths:
        if flips and length % 2:
            return 0
        options = (length // 2,) * 2 if flips else (0, length)
        new = Counter()
        for used, coeff in counts.items():
            for weight in options:
                new[used + weight] += coeff
        counts = new
    return counts[9]


def symmetry_dimensions(permutations):
    identity, first, second, both = permutations
    assert identity == tuple(range(18))
    assert tuple(first[second[i]] for i in range(18)) == tuple(second[first[i]] for i in range(18)) == both
    assert all(p[p[i]] == i for p in permutations for i in range(18))
    assert all(p[2*d] // 2 == p[2*d+1] // 2 for p in permutations for d in range(9))
    characters = {}
    for a, b, f in SECTORS:
        total = sum(p * fl * traces(perm, flip) for perm, p in zip(permutations, (1, a, b, a*b))
                    for flip, fl in enumerate((1, f)))
        assert total > 0 and total % 8 == 0
        characters[a, b, f] = total // 8
    assert sum(characters.values()) == comb(18, 9)
    singlet = tuple((-1) ** sum(p[::2]) for p in (first, second)) + (-1,)
    return characters, singlet


N = 18


STRIP = 192


def states_and_images(permutations):
    states = np.array(sorted(sum(1 << i for i in spins) for spins in combinations(range(N), N // 2)),
                      dtype=np.int32)
    images = []
    for permutation in permutations:
        image = np.zeros_like(states)
        for initial, final in enumerate(permutation):
            image |= ((states >> initial) & 1) << final
        images.extend((image, image ^ ((1 << N) - 1)))
    return states, np.array(images)


def character_basis(states, images, key):
    # Keep an orbit if the character is trivial on its stabilizer. Projection
    # coefficients are signs on a distinct set of computational states.
    a, b, flip = key
    chars = np.array([1, flip, a, a*flip, b, b*flip, a*b, a*b*flip], dtype=np.int8)
    is_rep = states == np.min(images, axis=0)
    choices = images[:, is_rep]
    stabilizer = choices == choices[0, :]
    valid = np.all(~stabilizer | (chars[:, None] == 1), axis=0)
    kept = choices[:, valid]
    sorted_members = np.sort(kept, axis=0)
    sizes = 1 + np.count_nonzero(np.diff(sorted_members, axis=0), axis=0)
    row = np.full(1 << N, -1, dtype=np.int32)
    sign = np.zeros(1 << N, dtype=np.int8)
    indices = np.arange(len(sizes), dtype=np.int32)
    for members, char in zip(kept, chars):
        row[members], sign[members] = indices, char
    assert all((row[members] == indices).all() and (sign[members] == char).all()
               for members, char in zip(kept, chars))
    assert np.count_nonzero(sign) == sum(sizes)
    return kept[0, :], sizes, row, sign, kept


def phases():
    values = np.empty(1 << N, dtype=np.int8)
    values[0] = 1
    for k in range(N):
        values[1 << k:2 << k] = -values[:1 << k]
    return values


def by_flip(poly):
    grouped = defaultdict(list)
    for (x, z), n in poly.items():
        grouped[x].append((z, n))
    return grouped


def pauli_block(grouped, phase, representatives, sizes, rows, signs, kept):
    # The unnormalized character ket has one coefficient +/-1 per orbit
    # member. Commutation with the group lets us use one input member and
    # multiply its matrix elements by the number of members in that orbit.
    count = len(sizes)
    assert 8 * sum(abs(v) for group in grouped.values() for _, v in group) < (1 << 62)
    matrix = np.zeros((count, count), dtype=np.int64)
    columns = np.arange(count, dtype=np.int32)
    for flip, terms in grouped.items():
        target = representatives ^ flip
        target_rows = rows[target]
        use = target_rows >= 0
        rep = representatives[use]
        coeff = np.zeros(len(rep), dtype=np.int64)
        for z, n in terms:
            coeff += n * phase[rep & z].astype(np.int64)
        matrix[target_rows[use], columns[use]] += coeff * signs[target[use]] * sizes[use]
    for start in range(0, count, STRIP):
        end = min(start + STRIP, count)
        assert np.array_equal(matrix[start:end, :], matrix[:, start:end].T)
    # Compare a few entries against the defining double sum over orbit kets.
    samples = {0, count // 3, count // 2, count - 1}
    for i in samples:
        for j in samples:
            expected = 0
            for u in set(map(int, kept[:, i])):
                for v in set(map(int, kept[:, j])):
                    entry = sum(n * (-1) ** ((v & z).bit_count() % 2) for z, n in grouped.get(u ^ v, ()))
                    expected += int(signs[u]) * int(signs[v]) * entry
            assert int(matrix[i, j]) == expected
    return matrix


NO = 12                                     # overlap spins


def overlap_sites():
    first = [i for i in range(18) if rotate(SITES[i]) in SITES]
    rotated = [SITES.index(rotate(SITES[i])) for i in first]
    assert len(first) == NO and sorted(rotated) != first and len(set(rotated)) == NO
    for place in (first, rotated):          # whole dimers, in consecutive pairs
        assert all(place[2*j] // 2 == place[2*j+1] // 2 and place[2*j] != place[2*j+1] for j in range(6))
    return first, rotated


def codes(up):
    return np.array(sorted(sum(1 << i for i in c) for c in combinations(range(NO), up)), dtype=np.int64)


def ballots(n, total):
    out = []
    def rec(seq, h):
        if len(seq) == n:
            if h == total: out.append(tuple(seq))
            return
        rec(seq + [1], h + 1)
        if h > 0: rec(seq + [-1], h - 1)
    rec([], 0)
    return out


def pairing_vector(seq):
    stack, pairs = [], []
    for j, s in enumerate(seq):
        if s == 1: stack.append(j)
        else: pairs.append((stack.pop(), j))
    vec = {sum(1 << i for i in stack): 1}
    for i, j in pairs:
        new = {}
        for code, a in vec.items():
            new[code | (1 << i)] = a
            new[code | (1 << j)] = -a
        vec = new
    return vec


def classic_spin_basis(S):
    """Integer vectors with 6+S raised spins.  They only define how the tables are generated."""
    cs = codes(6 + S); pos = {int(c): i for i, c in enumerate(cs)}
    seqs = ballots(NO, 2 * S)
    B = np.zeros((len(cs), len(seqs)), dtype=np.int64)
    for a, seq in enumerate(seqs):
        for code, val in pairing_vector(seq).items():
            B[pos[code], a] = val
    if S == 0:
        a0 = seqs.index(tuple([1, -1] * 6)); s = B[:, a0].copy(); cols = []
        for a in range(B.shape[1]):
            if a == a0: continue
            o = int(s @ B[:, a]); f = gcd(64, abs(o)) if o else 64
            cols.append((64 // f) * B[:, a] - (o // f) * s)
        B = np.stack(cols, axis=1)
    return B


def overlap_block(tables, places, rows, signs, count):
    """U^T (O@places[0] - O@places[1]) U for unnormalized character kets U (entries 0, +1, -1)."""
    matrix = np.zeros((count, count), dtype=np.int64)
    for weight, bits in zip((1, -1), places):
        rest = [b for b in range(18) if b not in bits]
        for r in range(1 << 6):
            M = 3 - bin(r).count("1")
            state = spread(codes(6 + M), bits) | int(spread(np.array([r]), rest)[0])
            rr, ss = rows[state].astype(np.int64), signs[state].astype(np.int64)
            keep = np.flatnonzero(rr >= 0)
            block = tables[M][np.ix_(keep, keep)] * (weight * ss[keep][:, None] * ss[keep][None, :])
            np.add.at(matrix, (rr[keep][:, None], rr[keep][None, :]), block)
    return matrix


def entry_by_definition(tables, places, kept, signs, i, j):
    """One entry of the same block from the definition, with separate bit extraction."""
    total = 0
    for u in set(map(int, kept[:, i])):
        for v in set(map(int, kept[:, j])):
            for weight, bits in zip((1, -1), places):
                mask = sum(1 << b for b in bits)
                if (u & ~mask) != (v & ~mask):
                    continue
                cu = sum(((u >> b) & 1) << l for l, b in enumerate(bits))
                cv = sum(((v >> b) & 1) << l for l, b in enumerate(bits))
                M = bin(cu).count("1") - 6
                if bin(cv).count("1") - 6 != M:
                    continue
                cs = codes(6 + M)
                a, b2 = int(np.searchsorted(cs, cu)), int(np.searchsorted(cs, cv))
                total += weight * int(signs[u]) * int(signs[v]) * int(tables[M][a, b2])
    return total


def ordered_orbit_key(sites):
    x, y = min(sites)
    return tuple((a - 2 * (x // 2), b - 2 * (y // 2)) for a, b in sites)


def verify_pair_geometry(permutations, places):
    """Verify the ordered overlap cancellation and the pair triplet weights."""
    geometry_controls()
    sites = SITES
    images = [tuple(point_images(site)) for site in sites]
    balance = Counter()
    for p in permutations:
        for bits, sign in zip(places, (1, -1)):
            for action in range(8):
                balance[ordered_orbit_key([images[p[i]][action] for i in bits])] += sign
    require(not any(balance.values()), "ordered whole-overlap placements do not cancel")

    dimers = {tuple(sorted(images[i + j][action] for j in (0, 1)))
              for i in range(0, len(sites), 2) for action in (0, 1)}
    unique = {p for d in dimers for p in d}
    require(len(dimers) == 12 and len(unique) == 24 and
            all(max(axis) - min(axis) < 8 for axis in zip(*unique)),
            "pair is not a twelve-dimer union that embeds at period eight")
    classes = Counter(coordinate_word(image, 2) for d in dimers for image in zip(*map(point_images, d)))
    expected = {coordinate_word(endpoints(cell), 2): 48 for cell in CELL_DIMERS}
    require(classes == expected, "twelve-dimer triplet cover has incorrect orbit weights")


def check_wallpaper(poly, den, coupling, dimer_weight):
    actual = {word: Fraction(n, den) for word, n in wallpaper(poly).items()}
    expected = Counter(physical(coupling))
    for word, value in physical(0).items():
        expected[word] += (dimer_weight - 1) * value
    for word in sorted(actual.keys() | expected.keys()):
        require(actual.get(word, 0) == expected[word], f"incorrect wallpaper coefficient at {word}")


def tree_basis():
    """Reconstruct the #258009 vacuum-orthogonal singlet tree in the local bit order."""
    paths = ballots(12, 0)
    states = codes(6)
    positions = {int(x): i for i, x in enumerate(states)}
    basis = np.zeros((len(states), len(paths)), dtype=np.int64)
    for j, path in enumerate(paths):
        for mask, weight in pairing_vector(path).items():
            basis[positions[mask], j] = weight
    vacuum = basis[:, paths.index(tuple([1, -1] * 6))]
    overlaps = vacuum @ basis
    levels = abs(overlaps)
    require(set(levels) == {2, 4, 8, 16, 32, 64}, "singlet tree overlap levels changed")
    columns, previous = [], None
    for level in (2, 4, 8, 16, 32, 64):
        group = np.flatnonzero(levels == level)
        for j, index in enumerate(group):
            parent = group[(j - 1) // 2] if j else previous
            if parent is not None:
                ratio, rem = divmod(int(overlaps[index]), int(overlaps[parent]))
                require(rem == 0, "nonintegral singlet tree correction")
                columns.append(basis[:, index] - ratio * basis[:, parent])
        previous = group[-1]
    result = np.column_stack(columns)
    require(result.shape == (924, 131) and not np.any(vacuum @ result), "invalid singlet tree")
    return result


def freeze_modes(representatives, row, phase, sizes, vacuum, bits):
    """Quantize proposed amplitudes and remove the vacuum in exact integers."""
    overlap, coords = orbit_vacuum(row, phase, sizes, vacuum)
    vac_power = int(np.count_nonzero(vacuum)).bit_length() - 1
    require(vac_power <= bits <= 48, "invalid dyadic mode denominator")
    rounded = np.rint(np.ldexp(representatives, bits - vac_power))
    require(np.isfinite(rounded).all() and magnitude(rounded) < 2 ** 43,
            "proposed amplitude outside the dyadic range")
    integers = rounded.astype(np.int64)
    weighted = integers << vac_power
    if np.any(overlap):
        weighted -= coords[:, None] * (overlap @ integers)[None, :]
    return weighted


UNIT = Fraction(1, 1 << 53)


TINY = float(2.0 ** -400)


TILE = 384


def require(condition, text):
    if not condition:
        raise ValueError(text)


def gamma(operations):
    error = operations * UNIT
    require(0 <= error < 1, "arithmetic operation count outside the rounding bound")
    return error / (1 - error)


def f64(x):
    return Fraction.from_float(float(x))


def magnitude(a):
    """Largest absolute array entry, without allocating a second array."""
    low, high = a.min(initial=0), a.max(initial=0)
    if a.dtype.kind == 'f':
        return max(abs(float(low)), abs(float(high)))
    return max(abs(int(low)), abs(int(high)))


def sqrt_up(value, bits=80):
    """Round a nonnegative square root upward on a power-of-two grid."""
    value = Fraction(value)
    require(value >= 0, "negative square-root argument")
    scaled = value * Fraction(2) ** (2 * bits)
    root = isqrt(scaled.numerator // scaled.denominator)
    if root * root != scaled:
        root += 1
    return root * Fraction(2) ** (-bits)


def sqrt_float_up(value):
    """Return an exactly representable upper bound and one grid unit."""
    value = Fraction(value)
    require(value > 0, "nonpositive square-root argument")
    bits = 50 - (value.numerator.bit_length() - value.denominator.bit_length()) // 2
    bound = sqrt_up(value, bits)
    require(Fraction(2) ** -160 <= bound <= Fraction(2) ** 160,
            "square-root scale outside the binary64 proof range")
    require(f64(bound) == bound, "square-root upper bound lost its exact dyadic representation")
    return bound, Fraction(2) ** (-bits)


def upper_square_sum(observed, length):
    """Bound an exact sum of squares from a checked binary64 sum."""
    require(np.isfinite(observed) and observed >= 0, "invalid sum of squares")
    return f64(observed) / (1 - gamma(2 * length + 2))


def column_squares(a):
    """Measure column sums in tiles to limit memory use."""
    sums = np.zeros(a.shape[1], dtype=np.float64)
    for i in range(0, len(a), TILE):
        sums += np.sum(np.square(a[i:i + TILE]), axis=0)
    return sums


def frobenius_upper(a):
    return sqrt_up(upper_square_sum(np.sum(column_squares(a)), a.size))


def lower_tiles(n):
    """Visit every tile on or below the main diagonal."""
    for i in range(0, n, TILE):
        rows = slice(i, min(i + TILE, n))
        for j in range(0, i + 1, TILE):
            yield rows, slice(j, min(j + TILE, n))


def write_symmetric(a, rows, cols, tile):
    if rows.start == cols.start:
        tile = np.tril(tile) + np.tril(tile, -1).T
    a[rows, cols] = tile
    if rows.start != cols.start:
        a[cols, rows] = tile.T


def prove_positive(center, entry_error, cushion, factor=None):
    """Bound the least eigenvalue of the exact target plus the diagonal cushion.

    Each exact target entry lies within entry_error of center. The least
    diagonal cushion is cushion. A Cholesky routine only supplies a proposal.
    """
    n = len(center)
    require(center.dtype == np.float64 and center.shape == (n, n) and n > 0,
            "Cholesky target must be a nonempty square binary64 array")
    require(cushion > 0 and entry_error >= 0, "invalid matrix enclosure")
    if factor is None:
        try:
            factor = np.linalg.cholesky(center)
        except np.linalg.LinAlgError:
            raise ValueError("no numerical Cholesky proposal for this target") from None
    require(factor.dtype == np.float64 and factor.shape == center.shape,
            "invalid Cholesky proposal shape")
    row_square = 0.0
    for i in range(0, n, TILE):
        slab = factor[i:i + TILE]
        require(np.isfinite(slab).all() and magnitude(slab) <= 2.0 ** 32,
                "factor has a nonfinite or oversize entry")
        slab[np.abs(slab) < TINY] = 0.0
        for j, row in enumerate(slab, i):
            require(not np.any(row[j + 1:]), "Cholesky proposal has an upper-triangle entry")
        row_square = max(row_square, float(np.max(np.sum(np.square(slab), axis=1))))
    # Entries of L are multiples of 2^-452 after the cutoff. A nonzero
    # product or partial sum is at least 2^-904 in magnitude.
    dot_rounding = gamma(2 * n + 2) * upper_square_sum(row_square, n)
    budget = cushion / n - dot_rounding - entry_error
    require(budget > 0, "matrix cushion is smaller than the arithmetic error bound")
    worst = Fraction(0)
    for rows, cols in lower_tiles(n):
        left = factor[rows, :cols.stop]
        right = factor[cols, :cols.stop]
        residual = left @ right.T
        residual -= center[rows, cols]
        observed = magnitude(residual)
        require(np.isfinite(observed), "nonfinite Cholesky residual")
        # Include the error from the subtraction. The extra term also covers
        # subtraction rounded in the subnormal range.
        round_residual = (f64(observed) + Fraction(1, 1 << 1075)) / (1 - UNIT)
        require(round_residual < budget,
                f"Cholesky residual exceeds its bound at tile {rows.start},{cols.start}")
        worst = max(worst, round_residual)
    return cushion - n * (worst + dot_rounding + entry_error)


@lru_cache(maxsize=None)
def kets(spins, up):
    return np.array(sorted(sum(1 << j for j in bits)
                           for bits in combinations(range(spins), up)), dtype=np.int64)


def dimer_signs(codes, spins):
    """Return integer amplitudes for the product of ordered singlets."""
    signs = np.ones(len(codes), dtype=np.int64)
    for j in range(0, spins, 2):
        pair = (codes >> j) & 3
        signs *= np.where(pair == 1, 1, np.where(pair == 2, -1, 0))
    return signs


@dataclass(frozen=True)
class LocalBlock:
    """Exact congruence matrix and proposed weighted orbit amplitudes.

    row and phase give the signed orbit coordinates of sorted M=0 kets.
    A row of -1 and phase 0 marks an absent ket. The mode amplitudes use
    the common dyadic denominator supplied to certify_pair.
    """

    key: object
    matrix: np.ndarray
    denominator: int
    row: np.ndarray
    phase: np.ndarray
    amplitudes: np.ndarray
    spins: np.ndarray


def verify_orthogonal(row, phase, old_row, old_phase, old_rank):
    """Check all pairwise orbit overlaps against one earlier block."""
    keep = (row >= 0) & (old_row >= 0)
    codes = row[keep].astype(np.int64) * old_rank + old_row[keep]
    _, index = np.unique(codes, return_inverse=True)
    overlap = np.zeros(int(index.max(initial=-1)) + 1, dtype=np.int64)
    np.add.at(overlap, index, phase[keep] * old_phase[keep])
    require(not np.any(overlap), "signed orbit bases of two blocks overlap")


def check_basis(row, phase, n, state_count):
    require(row.dtype.kind == "i" and phase.dtype.kind == "i" and
            row.shape == phase.shape == (state_count,), "invalid signed orbit map")
    require(int(row.min()) >= -1 and int(row.max()) < n,
            "orbit row index outside the block")
    keep = row >= 0
    require(np.all(np.abs(phase[keep].astype(np.int64)) == 1) and not np.any(phase[~keep]),
            "invalid orbit signs")
    size = np.bincount(row[keep], minlength=n)
    require(np.all(size > 0), "orbit basis contains an empty row")
    return keep, size


def orbit_vacuum(row, phase, size, raw_vacuum):
    overlap = np.zeros(len(size), dtype=np.int64)
    keep = row >= 0
    np.add.at(overlap, row[keep], phase[keep] * raw_vacuum[keep])
    coords, rem = np.divmod(overlap, size)
    require(not np.any(rem), "vacuum is incongruent with the signed orbits")
    return overlap, coords


def local_center(matrix, den, size, overlap, vac_den, z, shift):
    """Enclose K + |vac><vac| + Z Z^T minus the subtraction on the orbit basis."""
    order, rank = z.shape
    largest_row_sq = float(np.max(np.sum(np.square(z), axis=1), initial=0.0))
    z_dot_bound = upper_square_sum(largest_row_sq, rank)
    base_bound = Fraction(magnitude(matrix), den)
    vac_bound = Fraction(magnitude(overlap) ** 2, vac_den)
    shift_center = float(shift)
    max_size = int(size.max())
    shift_bound = shift * max_size
    error = UNIT * base_bound + gamma(2 * rank + 2) * z_dot_bound
    error += (abs(f64(shift_center) - shift) + UNIT * abs(f64(shift_center))) * max_size
    error += gamma(4) * (base_bound + z_dot_bound + vac_bound + shift_bound + error)
    center = np.empty((order, order), dtype=np.float64)
    for rows, cols in lower_tiles(order):
        tile = matrix[rows, cols].astype(np.float64) / den
        if rank:
            tile += z[rows] @ z[cols].T
        if vac_bound:
            tile += np.outer(overlap[rows], overlap[cols]) / vac_den
        if rows.start == cols.start:
            tile.flat[::len(tile) + 1] -= shift_center * size[rows]
        write_symmetric(center, rows, cols, tile)
    return center, error


def check_local(block, raw_vacuum, bits, h, cushion, earlier):
    """Prove K >= h(I-Q) - W W^T in the supplied magnetization-zero block."""
    matrix, row, phase = block.matrix, block.row, block.phase
    n, den = len(block.matrix), block.denominator
    require(n > 0 and matrix.dtype in (np.dtype("int32"), np.dtype("int64")) and
            matrix.shape == (n, n) and type(den) is int and 0 < den < 2 ** 53,
            "invalid integer block matrix or denominator")
    top = magnitude(matrix)
    require(top < 2 ** 53, "block entries are too large for exact binary64 conversion")
    keep, size = check_basis(row, phase, n, len(raw_vacuum))
    for old_row, old_phase, old_rank in earlier:
        verify_orthogonal(row, phase, old_row, old_phase, old_rank)
    earlier.append((row.copy(), phase.copy(), n))
    for rows, cols in lower_tiles(n):
        require(np.array_equal(matrix[rows, cols], matrix[cols, rows].T),
                f"integer block is asymmetric at tile {rows.start},{cols.start}")
    vac_den = int(np.count_nonzero(raw_vacuum))
    overlap, coords = orbit_vacuum(row, phase, size, raw_vacuum)
    require(top * int(np.sum(np.abs(coords))) < 2 ** 62, "vacuum kernel dot can overflow")
    if np.any(coords):
        require(not np.any(matrix @ coords), "exact vacuum kernel fails")

    q, spins = block.amplitudes, block.spins
    require(q.dtype == np.int64 and q.ndim == 2 and q.shape[0] == n and
            spins.dtype.kind == "i" and spins.shape == (q.shape[1],),
            "invalid mode amplitudes or total-spin labels")
    q_top = magnitude(q)
    require(q_top * int(size.max()) < 2 ** 53, "congruent mode amplitudes exceed exact cast range")
    require(q_top * int(np.sum(np.abs(overlap))) < 2 ** 62, "vacuum overlap dot can overflow")
    if np.any(overlap) and q.shape[1]:
        require(not np.any(overlap @ q), "a proposed mode overlaps the vacuum exactly")
    z = np.ldexp((q * size[:, None]).astype(np.float64), -bits)
    center, radius = local_center(matrix, den, size, overlap, vac_den, z, h + cushion)
    residual_reserve = prove_positive(center, radius, cushion * int(size.min()))
    full = np.zeros((len(row), q.shape[1]), dtype=np.int64)
    full[keep] = q[row[keep]] * phase[keep, None]
    return full, residual_reserve / int(size.max())


@lru_cache(maxsize=None)
def ladder_edges(spins, up):
    lo, hi = kets(spins, up), kets(spins, up + 1)
    edges = []
    for bit in range(spins):
        cols = np.flatnonzero((lo & (1 << bit)) == 0)
        rows = np.searchsorted(hi, lo[cols] | (1 << bit))
        edges.append((rows, cols))
    return len(hi), len(lo), edges


def ladder(a, spins, up, adjoint=False):
    """Apply the exact integer spin raising map, or its transpose."""
    hi, lo, edges = ladder_edges(spins, up)
    require(a.shape[0] == (hi if adjoint else lo), "spin ladder has the wrong input dimension")
    require(magnitude(a) * spins < 2 ** 62, "integer spin ladder can overflow")
    result = np.zeros((lo if adjoint else hi, a.shape[1]), dtype=np.int64)
    for rows, cols in edges:
        if adjoint:
            result[cols] += a[rows]
        else:
            result[rows] += a[cols]
    return result


def ladder_square(spin, magnetic):
    return prod((spin - k) * (spin + k + 1) for k in range(magnetic))


def projected_ladder_error_sq(spin, magnetic, max_spin):
    """Squared ratio of leakage to the measured Casimir residual."""
    blocks = [Fraction(ladder_square(other, magnetic),
                       ladder_square(spin, magnetic) *
                       (other * (other + 1) - spin * (spin + 1)) ** 2)
              for other in range(magnetic, max_spin + 1) if other != spin]
    return max(blocks, default=Fraction(0))


def int_dyadic(a, bits):
    require(magnitude(a) < 2 ** 53, "integer mode or ladder value exceeds exact cast range")
    return np.ldexp(a.astype(np.float64), -bits)


def spin_residual_squares(q, bits, spins, n_local):
    """Upper-bound each exact squared Casimir residual from an integer action."""
    center = n_local // 2
    exc = spins * (spins + 1)
    casimir = ladder(ladder(q, n_local, center), n_local, center, adjoint=True)
    require(magnitude(casimir) + magnitude(q) * center * (center + 1) < 2 ** 53,
            "Casimir residual exceeds exact cast range")
    casimir -= q * exc[None, :]
    squares = column_squares(int_dyadic(casimir, bits))
    return [upper_square_sum(x, len(q)) for x in squares]


def gram_dominators(q, bits, spins, characters):
    """Bound the projected weighted Gram by per-column diagonal entries."""
    bounds = [Fraction(0)] * q.shape[1]
    for label in sorted(set(zip(characters, spins))):
        ids = np.flatnonzero((characters == label[0]) & (spins == label[1]))
        w = int_dyadic(q[:, ids], bits)
        squares = column_squares(w)
        norms = [sqrt_up(upper_square_sum(x, len(w))) for x in squares]
        gram = w.T @ w
        product_rounding = gamma(2 * len(w) + 2)
        for i, mode in enumerate(ids):
            row_sum = sum(abs(f64(gram[i, j])) + product_rounding * norms[i] * norms[j]
                          for j in range(len(ids)))
            bounds[mode] = row_sum
    return bounds


def cap_spin_error(ids, spins, magnetic, n_local, residuals, scales):
    squared = sum(residuals[i] * scales[i] ** 2 *
                  projected_ladder_error_sq(int(spins[i]), magnetic, n_local // 2) for i in ids)
    return sqrt_up(squared)


def lifted_centers(raw, bits, ids, scales, spins, magnetic):
    """Represent normalized ladder columns with enclosed binary64 amplitudes."""
    stored = int_dyadic(raw, bits)
    relative = Fraction(0)
    dyadics = []
    for i in ids:
        if magnetic:
            dyadic, radius = sqrt_float_up(scales[i] ** 2 / ladder_square(int(spins[i]), magnetic))
            relative = max(relative, radius / dyadic)
        else:
            dyadic = scales[i]
        dyadics.append(float(dyadic))
    stored *= np.asarray(dyadics)[None, :]
    # The cast and power-of-two conversion are exact. The dyadic coefficient
    # brackets the radical within one grid unit and one multiplication remains.
    arithmetic_error = (relative + UNIT) * frobenius_upper(stored) / (1 - UNIT)
    return stored, arithmetic_error


@dataclass(frozen=True)
class SpinFrame:
    columns: dict
    spins: np.ndarray
    frobenius: dict
    norm_upper: Fraction
    embed_error: Fraction
    effective_shift: Fraction
    minimum_slack: Fraction
    vacuum_weight_sq: Fraction
    local_projection_error: Fraction
    diagonal_bounds: tuple


def make_spin_frame(q, bits, spins, characters, n_local, outer, raw_vacuum, h, delta):
    n = q.shape[1]
    require(np.all((0 <= spins) & (spins <= n_local // 2)), "total-spin label outside the physical range")
    residuals = spin_residual_squares(q, bits, spins, n_local)
    diagonal = gram_dominators(q, bits, spins, characters)
    projection_error = cap_spin_error(range(n), spins, 0, n_local, residuals, [Fraction(1)] * n)
    projected_norm = sqrt_up(max(diagonal, default=0))
    h_eff = h - projection_error * (2 * projected_norm + projection_error)
    require(h_eff > 0, "spin projection uses the full local shift")

    threshold = 2 * h_eff - delta
    bounds = [h_eff, *diagonal]
    slack = [threshold - bound for bound in bounds]
    minimum_slack = min(slack)
    require(minimum_slack > 0, "nonpositive diagonal slack in the weighted Schur test")
    vacuum_scale, *scales = [sqrt_float_up(1 / x)[0] for x in slack]
    vacuum_weight_sq = vacuum_scale ** 2 * h_eff
    norm_upper = sqrt_up(max(vacuum_weight_sq,
                             max((s ** 2 * b for s, b in zip(scales, diagonal)), default=0)))

    ids = np.arange(n)
    at_zero, round_error = lifted_centers(q, bits, ids, scales, spins, 0)
    vac_den = int(np.count_nonzero(raw_vacuum))
    vac_value, vac_radius = sqrt_float_up(vacuum_weight_sq / vac_den)
    columns = {0: np.column_stack((raw_vacuum * float(vac_value), at_zero))}
    center_error = cap_spin_error(ids, spins, 0, n_local, residuals, scales)
    embed_error = center_error + round_error + sqrt_up(vac_den) * vac_radius

    center = n_local // 2
    max_m = min(outer // 2, int(spins.max(initial=0)))
    for direction in (1, -1):
        raw, ids = q, np.arange(n)
        for m in range(1, max_m + 1):
            keep = spins[ids] >= m
            ids = ids[keep]
            up = center + m - 1 if direction == 1 else center - m
            raw = ladder(raw[:, keep], n_local, up, adjoint=direction == -1)
            stored, round_error = lifted_centers(raw, bits, ids, scales, spins, m)
            repair = cap_spin_error(ids, spins, m, n_local, residuals, scales)
            embed_error = max(embed_error, repair + round_error)
            columns[direction * m] = stored
    frobenius = {m: frobenius_upper(a) for m, a in columns.items()}
    return SpinFrame(columns, np.r_[0, spins], frobenius, norm_upper, embed_error, h_eff, minimum_slack,
                     vacuum_weight_sq, projection_error, tuple(bounds))


@dataclass(frozen=True)
class PairGeometry:
    left: tuple
    right: tuple
    outer_l: tuple
    outer_r: tuple
    vacuum_sign: int

    @classmethod
    def rotate(cls, sites):
        a = np.asarray(sites)
        require(a.dtype.kind in "iu" and a.ndim == 2 and a.shape[1] == 2 and
                2 <= len(a) <= 18 and len(a) % 2 == 0, "invalid patch sites")
        local = [tuple(map(int, site)) for site in a]
        by_site = {site: i for i, site in enumerate(local)}
        require(len(by_site) == len(local), "patch repeats a site")
        rotated = [(1 - y, x) for x, y in local]
        right = tuple(i for i, site in enumerate(rotated) if site in by_site)
        left = tuple(by_site[rotated[i]] for i in right)
        outer_l = tuple(i for i in range(len(local)) if i not in left)
        outer_r = tuple(i for i in range(len(local)) if i not in right)
        parity = 0
        for part in (left, right, outer_l, outer_r):
            require(len(part) % 2 == 0 and all(i // 2 == j // 2 for i, j in zip(part[::2], part[1::2])),
                    "the rotation cuts a dimer between the overlap and an exterior")
            parity += sum(i > j for i, j in zip(part[::2], part[1::2]))
        return cls(left, right, outer_l, outer_r, (-1) ** parity)


def spread(codes, bits):
    packed = np.zeros(len(codes), dtype=np.int64)
    for index, bit in enumerate(bits):
        packed |= ((codes >> index) & 1) << bit
    return packed


def gather(a, n_local, m, overlap, outer, common_kets, exterior_kets):
    codes = kets(n_local, n_local // 2 + m)
    masks = spread(exterior_kets, outer)[:, None] | spread(common_kets, overlap)[None, :]
    indices = np.searchsorted(codes, masks)
    require(np.all(indices < len(codes)) and np.array_equal(codes[indices], masks),
            "overlap and exterior kets do not combine to the claimed magnetization")
    return np.ascontiguousarray(a[indices].transpose(2, 0, 1))


def frame_positions(frame, outer):
    exterior = {m: kets(outer, outer // 2 - m) for m in frame.columns}
    positions, stop = {}, 0
    for m, a in frame.columns.items():
        length = a.shape[1] * len(exterior[m])
        positions[m] = slice(stop, stop + length)
        stop += length
    return exterior, positions, stop


def cross_center(frame, geometry, n_local, max_columns):
    """Enclose the normalized cross Gram on the complement of the union vacuum."""
    shared, outer = len(geometry.left), len(geometry.outer_l)
    exterior, positions, stop = frame_positions(frame, outer)
    require(stop <= max_columns, f"normalized frame has {stop} columns, over limit {max_columns}")
    result = np.zeros((stop, stop), dtype=np.float64)
    square_error = Fraction(0)
    for m, left in frame.columns.items():
        for j, right in frame.columns.items():
            up = shared // 2 + m + j
            if not 0 <= up <= shared:
                continue
            common = kets(shared, up)
            a = gather(left, n_local, m, geometry.left, geometry.outer_l, common, exterior[j])
            b = gather(right, n_local, j, geometry.right, geometry.outer_r, common, exterior[m])
            dots = a.reshape(-1, len(common)) @ b.reshape(-1, len(common)).T
            qt = dots.reshape(a.shape[0], len(exterior[j]), b.shape[0], len(exterior[m]))
            rows, cols = positions[m], positions[j]
            result[rows, cols] = qt.transpose(0, 3, 2, 1).reshape(rows.stop - rows.start, -1)
            dot_error = gamma(2 * len(common) + 2) * frame.frobenius[m] * frame.frobenius[j]
            square_error += dot_error ** 2

    ext_signs = dimer_signs(exterior[0], outer)
    keep = np.flatnonzero(ext_signs)
    vacuum_indices = keep + positions[0].start
    signs = ext_signs[keep]
    vacuum_entry = frame.vacuum_weight_sq / (1 << (outer // 2))
    require(len(keep) == 1 << (outer // 2), "exterior vacuum has the wrong support size")
    submatrix = result[np.ix_(vacuum_indices, vacuum_indices)]
    center = float(vacuum_entry)
    subtraction_error = abs(f64(center) - vacuum_entry) + UNIT * (f64(magnitude(submatrix)) + f64(center))
    subtraction_error += Fraction(1, 1 << 1075)
    submatrix -= (geometry.vacuum_sign * center) * np.outer(signs, signs)
    result[np.ix_(vacuum_indices, vacuum_indices)] = submatrix
    for i in range(0, len(result), TILE):
        slab = result[i:i + TILE]
        require(np.isfinite(slab).all(), "nonfinite normalized cross entry")
        slab[np.abs(slab) < TINY] = 0.0
    cutoff_error = len(result) * f64(TINY)
    product_error = frame.embed_error * (2 * frame.norm_upper + frame.embed_error)
    return result, product_error + sqrt_up(square_error) + len(keep) * subtraction_error + cutoff_error


def frame_involution(frame, n_local, outer):
    """Induce global spin flip on the exact normalized domain of either frame."""
    exterior, positions, width = frame_positions(frame, outer)
    partner = np.empty(width, dtype=np.int64)
    signs = np.empty(width, dtype=np.int64)
    for m, where in positions.items():
        ids = frame.spins >= abs(m)
        local_spin = frame.spins[ids]
        exterior_size = len(exterior[m])
        require(where.stop - where.start == len(local_spin) * exterior_size and
                np.array_equal(exterior[m] ^ ((1 << outer) - 1), exterior[-m][::-1]),
                "frame labels do not match spin flip")
        opposite = np.arange(positions[-m].start, positions[-m].stop).reshape(-1, exterior_size)
        partner[where] = opposite[:, ::-1].ravel()
        signs[where] = np.repeat(1 - 2 * ((n_local // 2 + local_spin) % 2), exterior_size)
    require(np.array_equal(partner[partner], np.arange(width)) and np.array_equal(signs[partner], signs),
            "spin flip must act as a signed involution")
    return partner, signs


def parity_centers(cross, error, partner, signs):
    """Enclose the two orthogonal compressions to the eigenspaces of spin flip."""
    indices = np.arange(len(cross), dtype=np.int64)
    fixed = indices == partner
    dyadic, radical_error = sqrt_float_up(Fraction(1, 2))
    entry_error = 4 * f64(magnitude(cross)) * (gamma(8) + 2 * radical_error) + f64(TINY)
    total = 0
    for parity in (1, -1):
        reps = indices[(indices < partner) | (fixed & (signs == parity))]
        if not len(reps):
            continue
        other = partner[reps]
        weight = np.where(fixed[reps], 0, parity * signs[reps])
        norm = np.where(fixed[reps], 1.0, float(dyadic))
        block = np.empty((len(reps), len(reps)), dtype=np.float64)
        for i in range(0, len(reps), TILE):
            r = slice(i, i + TILE)
            tile = cross[np.ix_(reps[r], reps)]
            tile += weight[r, None] * cross[np.ix_(other[r], reps)]
            tile += weight * cross[np.ix_(reps[r], other)]
            tile += (weight[r, None] * weight) * cross[np.ix_(other[r], other)]
            tile *= norm[r, None]
            tile *= norm
            tile[np.abs(tile) < TINY] = 0.0
            block[r] = tile
        total += len(block)
        yield parity, block, error + len(block) * entry_error
    require(total == len(cross), "spin-flip subspaces do not span the cross matrix")


def schur_center(cross, error, cushion, cap):
    """Enclose (cap-error)^2 I - C^T C - cushion I for the stored C."""
    threshold = cap - error
    require(threshold > 0, "normalized cross arithmetic error is at least one")
    shift = threshold ** 2 - cushion
    require(shift > 0, "normalized cross cushion exceeds the squared threshold")
    shift_center = float(shift)
    n = len(cross)
    largest_square = np.max(column_squares(cross))
    col_sq_bound = upper_square_sum(largest_square, n)
    radius = gamma(2 * n + 2) * col_sq_bound
    radius += abs(f64(shift_center) - shift) + UNIT * (abs(f64(shift_center)) + col_sq_bound + radius)
    center = np.empty_like(cross)
    for rows, cols in lower_tiles(n):
        tile = -(cross[:, rows].T @ cross[:, cols])
        if rows.start == cols.start:
            tile.flat[::len(tile) + 1] += shift_center
        write_symmetric(center, rows, cols, tile)
    return center, radius, threshold


@dataclass(frozen=True)
class PairResult:
    pair_gap: Fraction
    effective_shift: Fraction
    local_reserve: Fraction
    minimum_slack: Fraction
    cross_norm_upper: Fraction
    cross_error: Fraction
    spin_projection_error: Fraction
    mode_count: int
    frame_columns: int


def certify_pair(sites, blocks, h, delta, *, bits=44, local_cushion=Fraction(1, 1 << 21),
                 schur_cushion=Fraction(1, 1 << 21), cross_cap=Fraction(1), max_columns=6000,
                 progress=None, split_parity=True):
    """Prove K + R K R^-1 >= delta (I - Q_union).

    The block provider must check that K is spin invariant, block diagonal,
    and represented by the supplied exact congruences. The checker verifies
    the orbit basis, all eigenvalue bounds and all frame errors.
    """
    h, delta = Fraction(h), Fraction(delta)
    local_cushion, schur_cushion = Fraction(local_cushion), Fraction(schur_cushion)
    cross_cap = Fraction(cross_cap)
    require(type(bits) is int and 0 <= bits <= 48 and Fraction(1, 1 << 80) <= h < 1 and
            0 <= delta < 2 * h and 0 < local_cushion < 1 and 0 < schur_cushion < 1 and
            0 < cross_cap <= 1,
            "shift, reserve or mode denominator outside the proof range")
    require(type(max_columns) is int and max_columns > 0, "invalid normalized frame limit")
    shape = PairGeometry.rotate(sites)
    n_local = len(sites)
    vacuum = dimer_signs(kets(n_local, n_local // 2), n_local)
    earlier, data, labels, groups, reserves = [], [], [], [], []
    for index, block in enumerate(blocks):
        require(isinstance(block, LocalBlock), "expected exact LocalBlock input")
        try:
            q, reserve = check_local(block, vacuum, bits, h, local_cushion, earlier)
        except ValueError as error:
            raise ValueError(f"local block {block.key}: {error}") from None
        data.append(q)
        labels.append(block.spins.astype(np.int64))
        groups.extend([index] * q.shape[1])
        reserves.append(reserve)
        if progress:
            progress(f"local block {block.key}, size {len(block.matrix)}, rank {q.shape[1]}, "
                     f"reserve {float(reserve):.3g}")
        del block
    require(sum(size for _, _, size in earlier) == len(vacuum),
            "signed orbit blocks do not cover the full local magnetization-zero sector")
    q = np.column_stack(data)
    del data, earlier
    frame = make_spin_frame(q, bits, np.concatenate(labels), np.asarray(groups, dtype=np.int64),
                            n_local, len(shape.outer_l), vacuum, h, delta)
    del q
    n_modes = len(groups)
    if progress:
        progress(f"spin projection error {float(frame.local_projection_error):.3g}, "
                 f"effective shift {float(frame.effective_shift):.12g}, "
                 f"minimum diagonal slack {float(frame.minimum_slack):.3g}")
    cross, cross_error = cross_center(frame, shape, n_local, max_columns)
    involution = frame_involution(frame, n_local, len(shape.outer_l)) if split_parity else None
    h_eff, slack, spin_error = frame.effective_shift, frame.minimum_slack, frame.local_projection_error
    del frame
    width = len(cross)
    if progress:
        progress(f"normalized cross has {width} columns, error {float(cross_error):.3g}")
    parts = parity_centers(cross, cross_error, *involution) if involution is not None else [(0, cross, cross_error)]
    cross_upper = Fraction(0)
    for parity, part, part_error in parts:
        if progress:
            progress(f"Schur test, parity {parity:+d}, {len(part)} columns, error {float(part_error):.3g}")
        center, radius, threshold = schur_center(part, part_error, schur_cushion, cross_cap)
        try:
            reserve = prove_positive(center, radius, schur_cushion)
        except ValueError as error:
            raise ValueError(f"normalized cross Gram, parity {parity:+d}: {error}") from None
        cross_upper = max(cross_upper, sqrt_up(threshold ** 2 - reserve) + part_error)
        del center, part
    require(cross_upper < cross_cap, "outward-rounded normalized cross norm is not below its cap")
    return PairResult(delta, h_eff, min(reserves), slack, cross_upper, cross_error, spin_error, n_modes, width)


def triangular_plan(factor):
    plan = []
    for start in range(0, len(factor), 128):
        stop = min(start + 128, len(factor))
        plan.append((start, stop, np.linalg.inv(factor[start:stop, start:stop])))
    return plan


def apply_inverse(factor, plan, rhs):
    result = rhs.copy()
    for i, j, inverse in plan:
        result[i:j] = inverse @ (result[i:j] - factor[i:j, :i] @ result[:i])
    for i, j, inverse in reversed(plan):
        result[i:j] = inverse.T @ (result[i:j] - factor[j:, i:j].T @ result[j:])
    return result


def remove_vacuum(probe, vacuum):
    if np.any(vacuum):
        probe -= vacuum[:, None] * (vacuum @ probe)[None, :]
    return probe


def inverse_space(matrix, denominator, sizes, vacuum, rank, inverse_shift, iterations, seed):
    norm = np.sqrt(sizes.astype(np.float64))
    center = matrix.astype(np.float64)
    center /= denominator
    center /= norm[:, None]
    center /= norm[None, :]
    use = np.flatnonzero(vacuum)
    center[np.ix_(use, use)] += np.outer(vacuum[use], vacuum[use])
    previous = 0.
    for attempt in range(6):
        shift = inverse_shift * 2 ** attempt
        center.flat[::len(center) + 1] += shift - previous
        previous = shift
        try:
            factor = np.linalg.cholesky(center)
        except np.linalg.LinAlgError:
            continue
        break
    else:
        raise ValueError("could not propose an inverse factor for this patch")
    del center
    plan = triangular_plan(factor)
    rng = np.random.default_rng(seed)
    trial = remove_vacuum(rng.standard_normal((len(matrix), rank)), vacuum)
    for _ in range(iterations):
        trial = np.linalg.qr(remove_vacuum(apply_inverse(factor, plan, trial), vacuum), mode="reduced")[0]
    return trial


def casimir(w, spins):
    up_size, _, edges = ladder_edges(spins, spins // 2)
    upper = np.zeros((up_size, w.shape[1]))
    for rows, cols in edges:
        upper[rows] += w[cols]
    lower = np.zeros_like(w)
    for rows, cols in edges:
        lower[cols] += upper[rows]
    return lower


def split_spins(vectors, n_spins):
    """Label and purify the trial columns with a polynomial in the Casimir."""
    m = vectors.T @ casimir(vectors, n_spins)
    eigen, axes = np.linalg.eigh((m + m.T) * .5)
    labels = np.rint((np.sqrt(1 + 4 * np.maximum(0, eigen)) - 1) / 2).astype(np.int64)
    labels = np.clip(labels, 0, n_spins // 2)
    y = vectors @ axes
    for spin in range(n_spins // 2, -1, -1):
        select = labels != spin
        group = y[:, select]
        if group.shape[1]:
            x = spin * (spin + 1)
            y[:, select] = (casimir(group, n_spins) - x * group) / (labels[select] * (labels[select] + 1) - x)
    return y, labels


def projected_modes(matrix, den, basis, labels, sizes, row, phase, vacuum, cap):
    keep = row >= 0
    scale = np.sqrt(sizes.astype(np.float64))
    columns, values, spins = [], [], []
    for spin in np.unique(labels):
        group = basis[:, labels == spin]
        q = np.zeros((len(matrix), group.shape[1]))
        np.add.at(q, row[keep], phase[keep, None] * group[keep])
        q /= scale[:, None]
        q = remove_vacuum(q, vacuum)
        u, singular, _ = np.linalg.svd(q, full_matrices=False)
        keep_u = singular > 1e-8
        reps = u[:, keep_u] / scale[:, None]
        if not reps.shape[1]:
            continue
        # Apply the exact integer congruence as a floating proposal, one slab
        # at a time. This avoids a second dense floating copy of the block.
        applied = np.empty_like(reps)
        for i in range(0, len(matrix), 384):
            slab = matrix[i:i + 384].astype(np.float64) / den
            applied[i:i + 384] = slab @ reps
        m = reps.T @ applied
        eigen, vectors = np.linalg.eigh((m + m.T) * .5)
        chosen = eigen < cap
        columns.append((reps @ vectors[:, chosen]) * np.sqrt(cap - eigen[chosen])[None, :])
        values.extend(eigen[chosen])
        spins.extend([spin] * int(np.count_nonzero(chosen)))
    return (np.column_stack(columns) if columns else np.empty((len(matrix), 0)),
            np.asarray(values), np.asarray(spins, dtype=np.int64))


class RuntimeModes:
    def __init__(self, ranks, h, padding, *, inverse_shift=None, iterations=10, oversample=12, n_spins=18):
        self.ranks = ranks
        self.cap = float(h + padding)
        self.inverse_shift = float(inverse_shift) if inverse_shift is not None else max(.00025, float(h) / 10)
        self.iterations = iterations
        self.oversample = oversample
        self.n_spins = n_spins
        require(self.inverse_shift > 0 and iterations > 0 and oversample >= 0,
                "invalid inverse iteration parameters")

    def __call__(self, index, matrix, den, sizes, row, phase, overlap):
        rank = self.ranks[index]
        if not rank:
            return np.empty((len(matrix), 0)), np.empty(0, dtype=np.int64)
        scale = np.sqrt(sizes.astype(np.float64))
        vacuum = overlap / (np.sqrt(1 << (self.n_spins // 2)) * scale)
        width = min(len(matrix) - bool(np.any(vacuum)), rank + self.oversample)
        trial = inverse_space(matrix, den, sizes, vacuum, width, self.inverse_shift,
                              self.iterations, 20261212 + index)
        keep = row >= 0
        full = np.zeros((len(row), width))
        full[keep] = phase[keep, None] * trial[row[keep]] / scale[row[keep], None]
        basis, labels = split_spins(full, self.n_spins)
        reps, eigen, spins = projected_modes(matrix, den, basis, labels, sizes, row, phase, vacuum, self.cap)
        ids = np.argsort(eigen, kind="stable")[:rank]
        return reps[:, ids], spins[ids]


def exact_congruence(basis, matrix):
    """Multiply integer overlap tables exactly using bounded binary64 dot products."""
    row_sum = int(np.abs(basis).sum(axis=1).max())
    a = basis.astype(np.float64)

    def product(part):
        result = (a @ part.astype(np.float64)) @ a.T
        require(np.isfinite(result).all() and magnitude(result) < 2 ** 52 and
                np.array_equal(result, np.trunc(result)), "inexact integer congruence result")
        return result.astype(np.int64).astype(object)

    if row_sum ** 2 * magnitude(matrix) < 2 ** 52:
        return product(matrix)
    hi, lo = np.divmod(matrix, 1 << 12)
    values = []
    for part in (hi, lo):
        require(row_sum ** 2 * magnitude(part) < 2 ** 52, "integer congruence exceeds exact product range")
        values.append(product(part))
    return values[0] * (1 << 12) + values[1]


def build_tables(matrices, denominator):
    """Extend the integer overlap tables from highest weight to every magnetization."""
    common = lcm(*(comb(2 * s, k) for s in matrices for k in range(2 * s + 1)))
    require(common == 840, "overlap ladder normalization changed")
    tables = {m: np.zeros((comb(12, 6 + m),) * 2, dtype=object) for m in range(-6, 7)}
    for s, matrix in matrices.items():
        basis = spin_basis(s)
        require(matrix.shape == (basis.shape[1],) * 2, "invalid overlap congruence shape")
        for k in range(2 * s + 1):
            if k:
                basis, rem = np.divmod(ladder(basis, 12, 6 + s - k, adjoint=True), k)
                require(not np.any(rem), "inexact integer lowering of the overlap basis")
            tables[s - k] += exact_congruence(basis, matrix) * (common // comb(2 * s, k))
    bound = max(magnitude(table) for table in tables.values())
    # A signed-orbit entry sums at most 8*8 products from each placement.
    require(2 * 8 ** 2 * bound < 2 ** 62, "whole overlap assembly can overflow")
    return {m: table.astype(np.int64) for m, table in tables.items()}, common * denominator


def check_operator(tables):
    """Check exact commutation with total spin raising on all 13 overlap sectors."""
    for table in tables.values():
        require(np.array_equal(table, table.T), "whole-overlap integer table is asymmetric")
    for m in range(-6, 6):
        lhs = ladder(tables[m], 12, 6 + m)
        rhs = ladder(tables[m + 1].T, 12, 6 + m, adjoint=True).T
        require(np.array_equal(lhs, rhs), f"whole overlap does not commute with total spin at M={m}")


def spin_basis(spin):
    if spin or PATCH_PARAMETERS['spin_zero'] == 'classic':
        return classic_spin_basis(spin)
    return tree_basis()


def decode_integer_planes(data, count, nbytes, digest):
    """Decode signed integers stored as zigzag codes in little-endian byte planes."""
    reader = lzma.LZMADecompressor(memlimit=128 << 20)
    require(type(count) is int and 0 < count < 1 << 18 and type(nbytes) is int and 1 <= nbytes <= 8,
            "invalid integer payload dimensions")
    size = count * nbytes
    raw = reader.decompress(base64.b85decode(data.replace('\n', '')), max_length=size + 1)
    require(len(raw) == size and reader.eof and not reader.unused_data and sha256(raw).hexdigest() == digest,
            "integer payload is damaged")
    planes = np.frombuffer(raw, dtype=np.uint8).reshape(nbytes, count)
    packed = np.zeros(count, dtype=np.int64)
    for index, plane in enumerate(planes):
        packed |= plane.astype(np.int64) << (8 * index)
    require(np.all(packed >= 0), "integer payload representation exceeds signed range")
    return (packed >> 1) ^ -(packed & 1)


def unpack_patch():
    parameters = PATCH_PARAMETERS
    mask_limit = 1 << len(SITES)
    pauli = decode_integer_planes(PAULI_DATA, 3 * parameters['pauli_count'],
                                  parameters['pauli_bytes'], parameters['pauli_sha']).reshape(3, -1)
    require(np.all((0 <= pauli[:2]) & (pauli[:2] < mask_limit)), "invalid Pauli masks")
    poly = {(int(x), int(z)): int(n) for x, z, n in pauli.T}
    require(len(poly) == parameters['pauli_count'] and all(poly.values()), "invalid Pauli word list")
    orders = parameters['overlap_orders']
    require(orders == (131, 297, 275, 154, 54), "invalid highest-weight block sizes")
    packed = decode_integer_planes(OVERLAP_DATA, sum(n * (n + 1) // 2 for n in orders),
                                   parameters['overlap_bytes'], parameters['overlap_sha'])
    matrices, start = {}, 0
    for spin, dimension in enumerate(orders):
        rows, cols = np.triu_indices(dimension)
        end = start + len(rows)
        matrix = np.empty((dimension, dimension), dtype=np.int64)
        matrix[rows, cols] = matrix[cols, rows] = packed[start:end]
        matrices[spin] = matrix
        start = end
    return poly, matrices


def packet_blocks(poly, scale, perms, dims, singlet, places, tables, oden, runtime, bits):
    """Yield one exact signed-orbit congruence at a time."""
    states, images = states_and_images(perms)
    grouped, phase_full = by_flip(poly), phases()
    den = lcm(scale, oden)
    require(0 < den < 2 ** 53, "integer congruence denominator exceeds exact cast range")
    vacuum = dimer_signs(states, 18)
    for index, key in enumerate(SECTORS):
        reps, sizes, rows, signs, kept = character_basis(states, images, key)
        require(len(reps) == dims[key], f"incorrect dimension for character {key}")
        matrix = pauli_block(grouped, phase_full, reps, sizes, rows, signs, kept)
        extra = overlap_block(tables, places, rows, signs, len(reps))
        n = len(reps)
        for i, j in ((0, 0), (n // 3, n // 2), (n - 1, n // 3), (7, n - 5)):
            require(int(extra[i, j]) == entry_by_definition(tables, places, kept, signs, i, j),
                    f"integer overlap entry disagrees with its definition at {i},{j}")
        require(magnitude(matrix) * (den // scale) + magnitude(extra) * (den // oden) < 2 ** 62,
                f"integer block assembly can overflow for {key}")
        matrix *= den // scale
        extra *= den // oden
        matrix += extra
        del extra
        row, phase = rows[states], signs[states]
        overlap, _ = orbit_vacuum(row, phase, sizes, vacuum)
        require(bool(overlap.any()) == (key == singlet), f"incorrect vacuum character at {key}")
        proposals, spins = runtime(index, matrix, den, sizes, row, phase, overlap)
        dyadic = freeze_modes(proposals, row, phase, sizes, vacuum, bits)
        yield LocalBlock(key, matrix, den, row, phase, dyadic, spins)
        del matrix


def certified_lower_bound(audit_only=False):
    """Return an exact lower endpoint after every geometry and positivity check."""
    require(__debug__, "the exact assembly requires Python assertions")
    p = PATCH_PARAMETERS
    g, a, h, delta = map(Fraction, (p['square'], p['dimer'], p['h'], p['gap']))
    require(0 < g <= 1 and 0 <= delta / 2 < a and 0 < a <= 1, "invalid lattice coefficients")
    poly, matrices = unpack_patch()
    scale = p['pauli_denominator']
    require(type(scale) is int and scale > 0 and type(p['overlap_denominator']) is int and
            p['overlap_denominator'] > 0, "invalid operator denominator")
    perms = patch_permutations()
    dimensions, singlet = symmetry_dimensions(perms)
    places = overlap_sites()
    verify_pair_geometry(perms, places)
    check_symmetry(poly, perms)
    check_singlet(poly)
    check_wallpaper(poly, scale, g, a)
    tables, oden = build_tables(matrices, p['overlap_denominator'])
    check_operator(tables)
    overlap_vacuum = dimer_signs(kets(12, 6), 12)
    require(magnitude(tables[0]) * np.count_nonzero(overlap_vacuum) < 2 ** 62,
            "whole overlap vacuum dot can overflow")
    require(not np.any(tables[0] @ overlap_vacuum), "whole overlap does not kill the six-dimer vacuum")
    print(f"Exact geometry, spin and overlap checks passed. Square {g}, dimer {a}, h {h}, gap {delta}", flush=True)
    if audit_only:
        return None
    params = RuntimeModes(p['ranks'], h, Fraction(p['padding']), iterations=p['iterations'],
                          oversample=p['oversample'], inverse_shift=p['inverse_shift'])
    blocks = packet_blocks(poly, scale, perms, dimensions, singlet, places, tables, oden, params, p['bits'])
    result = certify_pair(SITES, blocks, h, delta, bits=p['bits'], max_columns=p['max_columns'],
                          local_cushion=Fraction(p['local_cushion']), schur_cushion=Fraction(p['schur_cushion']),
                          progress=lambda line: print(line, flush=True))
    endpoint = g / (a - delta / 2)
    require(0 < endpoint <= 1, "pair normalization yields an invalid enclosure")
    print(f"Normalized cross norm < {float(result.cross_norm_upper):.15g}. "
          f"Certified lower endpoint {endpoint} ({float(endpoint):.12f}).", flush=True)
    return endpoint


PATCH_PARAMETERS = {'square': '163/250',
 'dimer': '1',
 'h': '11/5000',
 'gap': '14/65207',
 'pauli_count': 11296,
 'pauli_denominator': 25165824000,
 'pauli_bytes': 5,
 'pauli_sha': '87d2e5a61ac9a8143e31709f08aa56d232966f64afa8c9f171c5b1aa3df8bd73',
 'overlap_orders': (131, 297, 275, 154, 54),
 'overlap_denominator': 19660800,
 'overlap_bytes': 4,
 'overlap_sha': '824bb775800773c3db80080ebe99c6f11613daef53aca7eedb9568fea0dfcbf2',
 'spin_zero': 'tree',
 'ranks': (24, 24, 24, 24, 24, 24, 24, 24),
 'padding': '1/65536',
 'bits': 44,
 'iterations': 12,
 'oversample': 12,
 'inverse_shift': 0.00035,
 'max_columns': 6000,
 'local_cushion': '1/2097152',
 'schur_cushion': '1/2097152'}


PAULI_DATA = """
{Wp48S^xk9=GL@E0stWa761SMbT8$j;+5Y`n_U0^Z~g!Oi7)!t?6_w#O3&A1eWAW!Cp~6~%av{xuw|_^g#+pK2pa9h{pYq;CuI<>;1Krg&jMjh&HH^xtMNy1kc@Dry<ccOp%$qmHjG$mJ-f4;`O0aA@~1!G8fV7=
Cf+)SXLa|D8EEHP(5-nvm<Fs-LVqWm50z7}E51n1Ay~r>*uOS&%fOJ$fDJ%BTtB4^z+mUJAaR2uEF0p4j#z@ConAw>gs*Fc+fJf{UA(d>HUldF^0>c4=x?4X17TLE6Ci7Qlq5*C@w{$Lz1+i!>Hm|;gk2GQ-qUbv
uOk$n_@bVg6-F;o5gd1HH3poI5w}LI2-mNYl=^x2n8Q@Y1VG<znz?UAyfkkA^)4I`R~AK7`Z8Q<2L-!bEjd;)3s1r0Y2{##a173S_zF=*XXpixxj}|XzNlyYO?;c&47nCz$8RwO6rZPsRMHYPw#dFz<C3O2dU;?%
CeP*iic=FMBFv9oh+x@8%vzQxvsaomIMy7BQK{ZC(%P^-97T4$<eyHw5ZELUojboA*^Xcifi2<6!bO?aBEaEN`(poOvzUf_M_%_#17+<O{i6J0JX{_t&wSyJEsnh?CDi165{ZMXzG<j9AY4CH_I62u_w=LJQ7d3f
g}eC0&ZxR0_;m)9;anE2OLABC88?fNx^9!3(kM&>=&bz9TeaXvM9$I<Rsh~k&Ex~|{nh=f-vBJ91p39t;rwIw1Jrbjk%ycumTFfl)J0{Y7AY+CrJICWstVU6E`HUWFPHh?|F%|<L&Hz}5lt4a%bcwQh|2jyVRt8<
wGf%(YoC@ak)lL6*zIU1CU1VyQ}N}Bs)MpIn76cxVjA2Rt~;!I0jlaSEbI~0Ejl<3)eyiu3x*A`#9voF$d(D6TYsPU<C9lh2|bD1`Fm+WxC_Ic_r_aZfQV_b!N_qpW<sVZ-m5-RhY0yyKXjqR`9yvKI^C<oNmYV;
=0T@5nL5kXyth^F7`!<TDyXwIu(O~ZT~3<m#gPS1O|zsIcU@=;a=PY3fuxx?vT}~Dn-VvAblt~qJQ=x~N|rI27F-D=M5VoA?3bk_sP;Xp*aNkE`X&m1IibK{sKxe$7MTXjq1r?W6<drdo(Fu&L`M)|TnX1+%p5fo
R(ANkM%D3|1~+OYt(|n}FkjOP)O_8ZJFB$hXwVLH6_ks4BG1ZUxlwp1y*hs&0>6*5MiO;O<UJ0bo3hag@(|qbnuK!0B8xnt(DhY|x`cO@1j&Ou)h=6yo%|ys7xMEt36VMaIUPvYGyG4(pTKaqilnd0$Tn#lDNYmM
+hNg=S=-flF|Gu=4eac3a>Limg5Z^lov!M)(IJ{Ibp>O?;EOSbq4hS-R}uu*E;It_+5u3`-jEjMBPzC~0@Ho{U(L#}0c5v);LeRn4w_R1a5zwhTH0#ghc}Jvx=-@c0Q5PJXU#C-YCR%1VcD`;agV-Z64yd!7afSI
780-8v@>o;kFPr<;XGc^3l_6J&+&E|!CA~SXqdKDTU}4d^WBD`DqPCN4K>=aE4qq-d!Vvk=L23Og_`sn?$3Mk3JNhN`w_3`U9(4zb|~n<0hQd%!^0wuCXe6MkFs|TkLEL;?<_l=^l@%Oy!Ci!0dE<tOsfG*Ol54k
S77$IF!o^R%ApM=Kdjvov<elQQ12qfR7>qj(N!c@CGXp#XsT`zIu1QOg|G}=XSig02FN)WZ3~SQRr1f_9-^&YqVwTcZDM(alXb+q5An+*Lx-u@s_&5HGW0#aU%x1KtrMcykSG$#|E?};X(;SW?J+s|?-oqYElQC@
MSF2Bl>|kZO9f&jHlEo*Mo3DYcz)YCz=)*s?ZRO_y1*P&Asau~j`A&4Ui8s*x<%0-IWipahw-ho<U9A$p=kLFFRVRW=CnE0rhHIMC{-3%7F_UpKZPPXg8lAT`8tk9dZy6S(k%G6iGLa<HR5&l`*)&G@cj|$$_uE*
i%X27bS$tAssWh+KfB+Ilqb8pXL#{pwQ@RULN>)xu;3R-j;iySFOi1}oB#`Ho^4we;0cg}^0+891BfvfS8G&Pib3tJJ0G#Jkx;MW|G<NLBGf5Yzv2AWanV()5HKKwojbjQPn+{C4C;M3<KkVFCxruxwFr7=&9b=d
!KY&M3^<Tu)5(=G4q38VGE{lyraLgnvi~*ddc8aiFYY#2Yd0yMYL70t8D$n3F=*}YccUJJYuO`T%$7ivyhZAUqN)j%4feN*9A_Lk``D6auNYP)YM?P3Z%?xdBSTcq&MGgvg+9Y8)dzo`heq<`xzeSJd0OOZNzVqU
Uk*|?u!Xhk&X)D?HaZ?MLoOK)YP17oxj4mb@M<2PF{Oe#NrMa=P@Y!(8ZNDvXNfk<KkLHTMmVd}O)~hhdg&ITEU6B-zwNLBbWJ!u&%G{lXS)drCoAH6#;F&F+Fk1~`*pkNkaQh6x88q`!irTsK?)TI=#zxZz33p`
`R%pVXA4GA&a>D&qs`n4_9=>bDpS+w@{3X|i$4z20g*QSaN;F;_`?q>^-Skpz(O6zxMh}@k<FnWK#AZd(Y0RIU8|ZcgW|tK=xj?-iCp;+Unb>3nKoh+U0=lz1ey|Eub=CovFF{Xa!f6Xor^;4jEg63`)?BLfB>(3
g{B}3vA;dCVt0K}#N#sMew9gD*2n$X<iyMxbdpmJ*U%lpp3n)Nw-{T1hexp{!Y`ufmi3}YmGqc`gqV|#;7PFbbkM9TP9zF{xC7lEPx{NywmRlPLJXYRLWk05Uvo0ukRuBIrROWu@BHq-xHoTuh3<e$EY6?^!fp#3
QDCu?r+px8PTAjSye_#e!hB`U^BA0DBf^8tN-m8c%HO2#1=<=RR5pK%rG+^stWyqV0QbY~=$S+prP{y$Rwt^gKU0@JClx5msHUj=552m7as9XI+D<FLS%QVsHHoXC>0mCT7ybI8$0S%jTv)_W$3Hx;*-SxlycC!T
RxG=Wpr=6-*2&mOYU{eU1arwbn9Js%8e(`BGvO7jFiA3(lp@!!Ve3Sxw3JVcZ2fqXuOhDXugM&a`;dY~Rz|l_HLm>!NZ(^E+X0LbfJ(+QTz~uQs;KtCyO49+jc-~DwraFa=1he+NqM;{HGhaq>u?Pv3+P?2cI?)^
tS)hGRHuNKJJ7nH;#f-jONM}eu%ndsjqOQzydUpt178n_D~&H~bk?X>-^bJmte#xtvc^6)BFp2Yfu}pFM;Nzpn{6rA@qT|~l38LIY!Nt4`A^BuRgJ!C*BAcUakOf(r-?iITaRW9#_fJq5_A%m4GJwX{e^uCpjf@-
XbtZaH3AZ|L#p)e6JJd<)DpEP(90oh69hil2MLS^;<7g2ag+Hz=PA>Z*Ds36_|-WFf&6pNW&09lfBT$j*sM*WTXO_quNV$Qz0&zVIWJoPUe<qa4EL_Nd&o6$>#c*YspWN2@REgQ0oB{;DJ7Y4VJ1_rblX38k^T3-
Wm56jPbA1%5i38zfKBS<x;Z^oX!smTi(y|WWdzV)2c+_1^t!Qhb!b$8oSfJ!eE;BM4^jQ6QH+~lm9%L!kDG&>EpE)b(N1x|jbR7lj%ZP|)Pys5-qOc%t$ovt;TV||sV)|=fy29$F;Rae$URI7fg{>12LqVH2U$6U
LpzvXkU=SPpjT`<vqt0ZUEy>EVzP2tGKvo3pgBp-&gby$))Ss^5NX3QRTd9zK9xLT3a9vG3gzb+&7EKHy4lxM*?3__-NZy+61FP9aeOmuQ{B^7>rf+Oylotd(0u5e`_igUTX{Vbj_2?{t!J6H*qnO0I{0irpj!#v
G6NL4Zs>eQCCm@@z`x^&j%fpJ94kAlRui_D69`*lg97oLc^$qeAi)H<b#JVw`8n{~`)xX~9^ffEUNLe$uz$rVmY!g82$)``TF)hezztuy_z*gqnJrL01ZOmVEmsuu{(Purs<ux%{XrSpne==GP(3`xoj3KR?l9&H
t$&2Hj3<MJGPd1?LAOafx&v5#%iJjg&pZc0=+-6@myIFjV*Aid;kaw<$EvNSu5s5^y9Rl8Y?t9{nVj*tgi8wC2XB7mp^4rfa%!{<kamNq9wYaTo;pndS;hg&LKbihFq&#0;-q&d@Mrc|`c`P6f8GU8)N=L|T&lUG
@=HiO|9z`wTG31kDq^Kcd(3#J=*b~xaN~<-GV{WbR%r0Vg*xqTu^fd-fg=2q76on`uKH1mN6OS6m=Gq;0FFmNCM~AoQD*D7Ehvr@?I+<}AaK_9l=I3RU{U8J@#8{@=eRWb)>qI;!%TF&H`OUwgO^?o`IR+Rt}<c3
?}w{q`G9#fd}>8;gQWv9dzS-St`uQe3uTbDI6Kfab$<psT}6G;$&N)vi7*4E36>g`ycu={M;rQn^G61lvDC{ZBZr5Mh#esAR8LyTc6wI0m(C}G^9en=<PfV6P%<W5%31(M5R*n7hoeOP)(?BtBvkuh*$WuVFp@|a
TWVdha6&aqJzzK5JPz)pjQIQo%~*}E8l($K1|^4y%5-`*dKQEVsxH;&uBJj49dR`S6rr9HP>8^vx#@bjk{cGX)8*q}%u!%9YQX-(GxQ)Spe0ko_II^1ewH!nmo=nj?C-F4aSb|i!7U|F;QjjA4nbF{3Cw1?0)b0D
CXM^Xa8G=um8anp{;?h{A^rjtj0}~DpzfFqsd%{)7LYgOk?EeEozMUjG_0NI%fr1<*aHN1yNc^8Dhkjn)z7@q_C$ZF^lTZKjxm6;(K<}7G)e>Z?#_(X8bD@uLe!>uQ?AV7Fov*i)!AibPAYA@cFn0u<<kiveo4H&
1TJlf%FIiJF2|e3kqfyzp~}Gu^Fu1yy70T@i)rtuAhn+8UMLXQ<OH%l@kGTIcVzQL)yCmuhLYo%HWcOPJBe@kG|<Om#JZEq-8BtYLz%zdN9D&kEbhsY35c})UYGbY5ZJEaGGhXiQdRlY;VZq+;Ktwd=3Sn>De7ZT
ubc<IA6>kCsZs`$v=*;kQ8AV`un0hqxF9q7E%gB2p+wQ#9$NqxE869RLUFB*pB+2wONI4K=<KBYyFdDN6QH#4TW#baa~2H8*__alN)bleJD}M>VINOao0>T*tZF{5t!Ja#gw%Q5P0i$fHm7>#DhU&4gAgaL-U9qh
I+X)lxgJH~*B-kEFYtcZ3t1S4gyIWY1{m~k6S2SHNjt7i-q2(jdux^}Xu4xgI`3~BxbkM}M_CBNEirrUKyPL`9+mmVR<V1*E160^o}1rtChqREw`W~a5=VhxeOinzx>kO=3_Y$wDS)#uE8-FrT`m5<^hrh<?rC~j
gAzfJ^!;Yik1^!?QCnMp60n%&03L_CHisss|NX%-&O^}EK%0lu?DSTe!V@1UL9O!m2s#xEYa12CL_IY|q~;`>DtiCk2|YWyKGp0ZoZ;G9*%}}#grp*~R1AFi9<Z`1Nsw5>7*?U-2^|X9WjbZd>&tou!^{slrhitS
ACU!B^`#%qmgKJl(rwhB5uX4&Kqp8y6UC!A<|06MH|4LUkglH6nsEfuX>dFF%4oA(^s|b=RV>)?*@;mKD;ee~4BcareU6)l+)>?Ik+^)3ZT)CRga<-k(5Ok#G0!1Cw_-Sh?2W)c`kom!vzExZ-;3Q&4H=e6wPJZ@
-UV0y%|gYlv-PkVJo_H1$c;Uo{0f*UjNz2dXQz^oW&s@IgT=M5rrs4-euW*0rDBJs*{idiE9i=xhKNq~u2;qxyVUf9?S*1=F=)}9mWr+FfHOz}gII!#ZAl+IHpWHe2**Cf$5m@&cyTD7mB^t1bK06gyTVZuVpIgo
Yj5v(b)kWIIS7yUi{m)yjc<T=x3`)M>VRM&y`nSGk*B-L?<`JEF^gs{=;b7b`1&6MyBo_r7ZwPn0bw}zb4{nwm)|;@TS7TrTw9RaBh2OgY8zwWes_79ei5iPkVE66+j#*ShaM;mr5^OZilh!JcXaiz_2biAXt)8;
)a_jD7I+Mkpnb~|Ak*t>#msPTed9_65~6tNNWS@&=uA2ZO)ASJNM=%g^X>MJr4`M7ga%puy_w5%+H_{0YgJURW4UC4IWM<zV9d+I)FWdnv{czhDT!aa)Ingc@=s$aKOQBroxLiZDCRZ_L@=f0(&l{OoMH^S?kUZ~
U8!!L52ydWd0oR)KtE_*FU{=lNnk0COv65IaK8bmlca^pCqBKfUt|(8){}sBZz0tAbfc7|;&SI)CzEa9)<19~WcItjA)+xX$Z=aH+mn`i==|8W%$}L=GvTA5@{BL$od$d@3FOV(znVc9XHD-D=}-}y)kxjVL4!R6
)l6mQ#jC5=^|ZRewC{$?6#!sq;Dsk6r+UJEYX+ekl2^>_B$thD88;LFGRae$e4{hvp?dh1TvjxV!V~t|U6cte<bX<&6s-5S<mLGno}s(`Kh{@8kI#01lK6T#Z^;qSTB%73mIDN2O?+=Z7dQa<Gdi~5c%@5{7L6u1
0bVBhY?nMk8aMc3u4D-!?fyiz<)bP0|6X2zfgpl0J9p%S-Eu5}7VgmSi2cve8_$)o4SG*N%58>VJWPlSx&fhWZ!jhrPk;+s*CpsASUAhE{;9zUrGB}HTU4-YdCMDGf2jcA+u`9_-xUZvXt-gR`(>{uhKi~cusz%U
=W^8aWx37_6-4h+lY#N)o1J>K%ORv3c@KkQZfGaaWrI7V$j;x@M{liZN<<Y~9)t$2iwPe1T65AIW45fo3nRylC4TN1tv{`8@s+Bo1ETDZ+7gdlunb2+^M*HT@<%L+1#MKo{OaITS-#9VO7?!S<e+g$4Y2BKhxM`1
B^0Wq)8rO2*mEa4ZQ1^N=a<#gIuPQCp5~3>5yCMl>6qdnW;{p>1N5Oz=zoRV0TPF4cWp^dclkwfD4+?b4loPr^0mkaLK`zW($fn4I=3vZ62B7TNysuLZ>~v-P_vS<%q&VO*|Ek8-;s@Td*0P)&9@!J%G;(gXA|4Q
?^kumPg&9V9~=B)ajZkklr87itM3tzQP9B<!aQniYJub3Vxb%=Bp&z<kJQb!aiV()j_75@6~MRarw-r0tkB#nG_3xV*~&2$06;&aA;V{e2Ijw#aWV{ha&ZCO3d5Br|F9ZOzCiDV;g!E=v`n0TpS5V@J9#hVY^m5y
sfL7MDqbfDh;pww+rk*s!fpWT^0^H7hkK}wC@mFHranhhjj!wG^Uxxb><btlhvl4xN4@N=bZTP;5U-Plk;U$|hMt_h5DE0u=?$%gb@$URp=@n=H~_qX){{wun)T_mjv2bCM}aL?CJx>Bd?PB7V`=M{dxh}>44;$z
LPH)}q*0I}cYG9Pwk*l;>0wXo03B~uPu7ful~|WJ^Fnk1J<zL%m!-SWTapJS<S1PeW$(We&oi6ooaOb~2K#339ZSmTo&(I(N8$bkS#9NTL&(KAjJX8S58R9!?y%^4))#ulasyu{Di)4J#)-t1DJ(ca4$c4sMy`cv
nmMni99G_yK*;0p-_&41*uNG$?yrG0?WBn`9wT2N1%8c{C*b*81^3O~$k`dSyJjePCc$%2YdA6@bgyHGjQ)&e7v1Mg5ds5k;0IQzDZ=V@Tz}_OEDAxmoLH_A!@=-%vOAuY5W-41>lS!K{0y=LFQa^C5vu1sTBx0X
uL){u?1hv|_JcOM+-K6Y4`#zAnaT$UNGDeJ7qB!nOyIhuI6aCq^$vM1?Si=khMoz&KeXNj&awIFpI!<d6jNvvTscaSPT~-t@O(GsP%*(1I?QIk(Ue}Krf1!*sv$f6apgLV0Uwy@2D(<zDq^pI&nmM`yg!E1xS3C3
raCU)kZ&+$45Uk|w(Ar}(|duNeCXQm2H*OIWO|UhY|I+It~FG{dGs{I<hnW%LRN2}P_KMBW)Ki!B!S|_g?`r_E1CIbqmG%E<$<;OXVDgRD2Kksp$C*hh3Pi>fsw};LMV!WM(PU`>7=^k`0G&Q%BW6jwo_5`QxEc5
n-e`j*?O24Y9kh{Ng_!r<mWb5M;<St{APXIw~Kt29M?Q6d8Y>K<8N?`Fi&1`@?oS;K2szLPM`CXpYO4`g7iUOkFxb-j-^xO=Vv&TIV>#S#^b+Ym71F@AQOh2B2(h@iKoPOC4r<AOMI4i={ia;*m0gI##&C(FBptM
pm#%m<0@K6I($?Z?G=d8FoPBfR+X&_cg?=Xao8#2qEr|(7V!h|G;$Tj87<e^)k?DZk65XQhWq?N=Ef<~P7%{?oUVZPFMrw#K0gIg`Dgd{>`!nQ;g?8M$?H0~Qzs4z*4ly+NM1pwt}6VM;*?r9d<EfO6)bKcn^oW(
o~~&ry}B1R%Wg-~I@&%e;IG9#wIbRKtO`(rOzZbbrYE+kA!AzQ?peEH*>DF{9b~JnU7)qj@s~Ow6@1!_GV9E5WUVE+({uc(`0cDO<s}ZoV|#AXdQjeQ%Rf+#x*yg^;8Uc2f`SAMNpJI@H;f^qqol(hC2Q`na;nTn
ZhI#`%j{9MerLe&eM}!-STOSpZ$UZQroX|+^><048U)c$dMIRyxQWj{xqNgX7(y6)cyHaCfeSIk$^0I8)4Kp4^u53{xiz$H+b{=eU_ftLCwvoQ5#qU2#PP-eHzqmTul$~a7UebFMJN~U@-9dTc{HPl^EJMCu?Z<j
er0-VeSY-IRQb|ha;?0h0%Bedoq%BbD|N662Beg(=mNhuVzz4kzLU%}!IY&hlby3YHcz6+c8M<onE$x>xLJGd*+qhPRj<5)N9hig9MXJ<pQm^KK(D6Yac>6`D9O2+FHIT)LJR<cJNKljG|KtAm^C${#*iEf%jK#?
Z0hM{QO-xw-t2CtSm{0*9b_jS(~r^9I9XIO@=MH#1iKoXE9O08Y@gAiGoXQqV&bae7mf-E0z27fl&}+^w-?K=rgq-}yfHr)fqM!4RsX|IU)A<}HFMs&R_u4^VFaU`W<4__PqRGIiC$}4mO($=kc>(3owbohwjMrI
I>w^oCw|LjwLUTzd&3?1^3OQ?nfXr=M27jy#+Gti&i~tJ(=eRQIf?uKOxHPtUNDomDPy=6{xopyym`C9MeFE~Ex^whl=|@Wx}-ECcKvNa553qEb;h*uXg1B};k)WUl&P*wx#5Zjt$wCvADohy1kI#isD`h9Au|b7
D`KkSehSUCCr4Wpm*Z28w~q=zYH~gQC@;8_ZmowFqaXq1unOzDcDEPCLz4_Gu5)5Z<YvW*A|ZkUW}B=LFA_6%Ml+{s7@?1!k(GSBY_rGp{fD{KB0DmMDT~-vQ<}(E4uBfh|ENklY|5TZXvNk3Vs%)y+n^KPh7yKB
N|r%B5_$@A6{h*zoo#l0pJgrpXqDrZDwBMzHO#L>an-wnNABN9QkV$a`_cH-d{~;n2LX0C5;g#T2W~oAaKjSv5P1_f?9ztE?FJI&c-qp1x$l5YM^_=52Ss3G^J`&ZAew2Vv*xRvv5Dl&NG+Z7tY@NTW35YdmXcDp
#8CokmRzs}zJ9o3zNZS+S`>)`-ORGF=NhUpj+XsF-ibwyHEu?s4pw`l=m{ZQL*kcwS-@zKoXZFjD52jL3rJE-ht0QwJQu2xoBsq*oO}BPQ$gw<_W~poNqw8;sPZ$daUA?*!_?q6M~y&r4<&dhD<)-J#CB{|aerOV
)quA@O5tmhMv(Kn(dW#{vDWVCc6oa+nM?#1wZV;s_tm<Qhyc)K=o1BEgp4|>7HsG2U|K!%oZhwc+wR*LyB0VrO!<ryY2b7gBSRo~GbYOkE|cvK<yNv+S_ralh^+6Q@a<9F+bww55jS%XmE2!qAWO?HHnw$?M)IYp
e7qrkt;C<RC<n<wQ4!+C>{jj>$DeTg#qWcr?3HL>bCe6WCAUw?`Qt*T8mew!A9$-=oQG|J$o0<4RcJ;_mHhoqwgJ<#;Pb^{_?NRyr-OTjS}4o5dg{Fu{-ygfBG<RWqv|}l3~+yxeX~$sI7TMjJL{s)d)t%{jabc}
xmlE}EE;Doa<<NM@H~ybrX!}!w+5`xWG>r+RwjD;boB?K!p|o0S24*8<C;3jnBCXJf<18?Jzyq4b_l5JND|}Xq}->xU{2z`r4&HUS*QJwYYmcFuTao)`icHq7BA00Qn1}dmggI$;#(k`1sdtnYnjyFqus!(>b?<&
+ctp*{65MhTS!Y}92MnkCi@y9k_eFP3PiCYwBGNVpunnQo!xphuBwZ{rdX}oxH-uD^J#BK41cI17Xc9k-rT}yD-B9GZ-k^#E;}cFbE1q33V@?SE9edQ0pJ9xV0cnZ$zGmhoy-iW=0Pb-w0Og!Z><VT{P6|YXg4@m
mLN5z`Q7+W2vWjI8)JtJboeVZWmL7+nijSH6y~Ao8-%2Q{))p$eaY?L#2^fBsO55A4HRmS@e6Wwy!4)}<MUwvHM9_Q-(JA)9%(C(;IRQXD+jbs60Cg_1u4OE-p!p5SaEjtT|eLr9WYKrF-KP@EAvWqg3X*v);2UN
)n)daF+ucCkYrQpH?%hBb}0d96tRAXs;lou;VOv$P0ne_do6lnuO|*IMI_pD&|nR}Sq9rzt2ZP>d`PB`ynfUKd|NlyB5q-A<}M6isK!B+NUa(WA~FiaPwsP>Y)yOb*0c;*5>g(fD?Cp`r*_y0qgt`J)^i?>l5%=t
AQiV^f@$bG(<%Oa3@<)552gtb7BGguJG2qz51T~EX%-o8WPcHRrvB;8XFfpZ0$!T$;MGVpL{C}%?Oz_un98sPKL&86A=3^DcUR+7?-Ww1YNlBV5=%m2F!($l5JN-TU(v6zyu#i$JuU?vtcY-o9}8;cw@+pk?x48e
*v}a-_N3+d*kP}JMI3pYY&99@KCf{C$?Lc)f$+Ly*ihsM%y-0#vZrt%idAB!huz8G3k?J|N72@8L$*~m2naaq`^QTn3FzJ43=#OERZ69_Em6|@W{%=M#+L@rziy}L;WV^<!94)pEO0;s?H{9}V5b)_3O$KxFjxP`
A*w%YYIlCNDR0U(f-6d>2Nc_KIDHQ~CC;}yyny#BolF8ewl?DYqEm9)_`pz?+F15aq=jR>S$BYiy!h_j8z<7P)5q~dZ1jm?$sYwW8*g*TQDPH3m#Xri4^q(+D1m1I2f~txZC`FT6e(RCs?kMf!qW29+$Er|`91{E
){H&G{z+Mraek@~yCVRoB*yejQIl>A4YJDfE3j_!;C^`E_AK`}tCbcS>DKW4{eO;#EF7&8`q@uZUqE)zCJF;h+PeY+F6?ZzsSnR%yZJ{3@Uf{LC<k+oc}~rUgtxW-*^T}wuBCyga6gU(Ek3kNH%CF!{4cLf9W~_W
C)@|cs30)#eruHWnHyL27{@=Es#%L+P}$K26|V=yKbyHOfWd1UL<Ya?+Ket0Qy~kcn(rZCH}d*N=sW)gjg5_s#yjF@VoAPR7a7t9(DJAI%asIp;JrD80XPJQF#q7}eEW^?uArI8XZTo+f#QsIz1TI7nURK}1<hWk
o;UV<5n?tFW~So8nM3vW>)^~-(d7&Go?U&cgSa%j6jS37)^3Guu+fSNT<SvJsh5GRCQl5W_uE>2&q5$U5Y1P%O+z8mEMmFo6DW|&!E~^SnHh_oJRs9C`%S03WmxjPJr35~Fnb`<x}ZUPTTb?q^}ZPEc(#WTYFgQ)
2#NCtPW~Dwb=Dpwml~VC41^f1P?-O3=Et7pF<f81$%%ros<;%atWNlWx$scv`&0xwfx!$<3TLAl4u`tot<i7{7y1r9gauc^Bl2EWt^z|wTKy-oNZki9V_&+&`WF-F(4sb5_nX$aXn=B*e5U*eFXE2Egx*-+K1{Wj
$6qimSVt0|0Vv^Z6n5y)@yp{mKG_EDe0N3dHnpIu2A(4Z#hvqd-j|4RKKxZ0#jNoq45BqC&GucRWID#=4p1R^!8|QD#^Vc@r?5@t6!vI2BfE+gd_fanIo<k`PzhsSgC5m05AogA7<jiGlAqaL#NHAQW$Qh2mv7bP
3S(nurn!Jr=rCJK$sO`q=J3nLpQ3qR<iwZ=0+Tj~DuSw}5jqZxvPeyKir-jd&b9VwJ(kH~p`)wfuBRU<#iGTIMqONtm}7703Yvsy!e5Vnz+hclK{s;e!Ek#+Lh%P}RebzoG&6xG_Sal{-z^c(>N&x|`z%wQTh^B$
V!}?-JE5B<?d>b5TTk`EkBI>f=Sm9ZM^G?UzCKmMB$~LIi>SDW**6O8Q3gS+DbKqMI@XO(sedqu+0Nf7e2SVmErq)!Sh4DT2o|+l6~`l_Cg?(d;FEyFJe2oS6P7k58>A*iPQ*0kQ5s&0M1p}K=zEqeMb1QeM%WRg
FAlQ&4l54gBHXt7em0wWPRJ$m;jCcahuw<qJzz{o>KDsnI>RvB2y9iMZ=c|sR98BOzA7yLT(y8r6e))&Ip3~2;mb2jv0cXFs|e&AHS<L`D$^=eZm+k`v`;O*^VfI=>OJ|)>Ubdg)9&zO{i{V4RcGIOLh9A;XZxJ%
kzWD-wu1P3VVRDA;WhM(&*G^_ZLS%rd>HT?(>RaL`S6j86;-ktx0!wI=l*GteJ@}-o(KuaPuomT!oTBkzYi@)lMF4q<H6ryEZjb13pX2YaY|z$u(A!3)qiaet}=+_>L>UnqBoKxVmQNd)LhMl{C40ochJ>lLDk2r
doKnO#GciQo+o>o&^U#gyNARqt-55(CKO3-P9a$3FR`A%xkQsB*(&}%^d=FZ>-|;atKMFjCf#40QZ5$%s~0_m@CS5jPHWGw;u%MmEZ-Y+*%#t`0(4K|)5wf1+-IB1?@6Q+RK?)mrZ`Anq;t9Nt$!sT6Eo85G!F(!
Ea#P&JXYq_kIv`Q*L#yY@}D@Z0YI^Ez+vlRZNjQBgq9a+@UtBoVi1@Y2fTMlJM80iDy_b1g`H-OoW8Y<)QKjM<p%EjrF@E@uvY7bpsZ~_BKptZDVxUbm@^t(*)Khua8xLul?dV?NdG1@_L3mC_31}!v5^EU@cWDR
Z<QS8;%|@EpLE2r676Bt?<4Cj{tLK;fF*9AKi;Y^*&Z`OxZU`6!BnEtYo=eO5{30gKYmyu>EM_L%v=$TjO!Ou3K^st??a4~VS>$dx75mwfETo<|3bwZ9O2DBLfDuYThvUoE%1lpAv`Z*I1;=fww%X31lV^HMhMs2
Y#jeq*qvsUc$npLQchEfl%Cd}DM3y9wf!GA!{S3f!eHX8iEfy^uCX`t^!UC07morx{GPv~!3tvw1-l%DWeBH^8FwMyHS1dCXgYqn#ZwepEnn4x2`9aHV>CIn5Z5c7KK{f;!QuY<SFd%0ofL#`#PHW0{L);z2Vo&)
TTMZ6Tj*}OWZ=d~eba^7#py2Ff!>D^U|iSjY%`m!@q=$v)z{YY5U=w^gaA|U;l&RX>iNz`C|gQfKWhcl11q|q>UFH>Cup{`oGX(-B~VhPi^Jq*vki_H`(WKBnhby)hf9YBNki8xc%d88%##jQs)I{V>vR?x4uE{G
=V??N`vu-(AHmc1K)4nRwD6(zQZ?%25^5ZYWDEDWLP%ndHJ6w^d^giUF%;Tnmb*iyowfY)IV0cvo+Vsq>g3AV6xnRFi;{lsPDB4pY4DTFGS5ExQfVETH~i|1Zd?d>52A|V;^qIxI1<0T9~C2V2`_Ad>L@|{m2VEk
H#~ux=zgB8Pq(1q;<BSmg)8s<wdS(%TE6lfE)nFT*B%`UK`Ts)8y&~ykr|lgP2Bg%+f*0_?1K!|QCu;v$F!Nsu@o~foeDXnx6cxQ)s#a<PH-v@xnBwt#TKJY1)LvtD6pUava0L=VgTTC6L!MZJl-%z93!04Wf7qK
J2C)DdbeiMw2wwS5z9ef@{&0AbtXx=CNEKmw0;bNp|0ERR<Sf5B)5*AIUGr<xBAoMw|bzPYy8x4mkhMOq?~*1y`5QWFt|CM|HzzSA5VWAS6K%d&K_L@1uJ=5JWIs{C<5=hAhO#b;A=U<iSN`-AYTUwbmpB=w4nFU
*#K$Xlt<Ccam>_qi~C3J*L3n$k`EO?H&3}2q7;#!wMItMQ;9q@-m3^xQc(u46e50Wh_&z{fd?8<9)9AA#R&ZbFMN}gDc=Z{5($o2(DmT$FP9v8PMRQ91z5t`W7YJpvHlf*aZC4k|Cn<|yZ-tAe!nEI)ifbV;KWlw
>H2A8<|A1iqbz68LGxmVIq8M$SdSWt&>)aWA(dCW+O8IAzs{cPAv|9Edv$>hM=8#l7VtpY`Fo}QOO4=1wDFEF-ND$1FaeosYHS%lU4}GfI}9gP5Lw#(M3ILC?V4n1Olrohw`*;0#<3qIYI9MM+*PbQtrmBi+ltl1
Z&R9u;XuDC`|O0@AQbWujsP^eq-rsRdBG=lp9-~*!g490e4mQPlu0DJ=+;oUon^Vl#D0(#*5J@9yQU*PXGlYc8jP}&Jhl{E@vYsv@B~>M301zRRDC|6*@ia=^GlMQ@-1zI)re~l!;|ti%cGfTjtey;Gx2rM-7}Z^
12aj8z|KkKlXXj?cFOCeTQ-vh`5%q9W~?!wT^M#=M!KXLUC!RA%EQV6B`DSlK#)XfF{Epq2PG&SJWV`Qo~378<Bb@i{NS7zE;({-ieFl}h1|g^3hD1Cpny|0Fn+DewT08#c3>3ewU#k^@BuQkRvjIp78fi_CV3eA
FdYMa9V*51p@}+m_IMoX98F7&Mvu2qJchKv82)hd%w?UVIG0_aK|7K8s?y#BC8t8crgf^~3^h~m+7aaX+g;g3f;LJ81!&wioeZXQJ|OcgJok{l51{*=;bp}}U~e&Kt-)|oQX^%09Q48MK@j_K$w0A~{ID$7xJy3O
Y!7u#P2(qy+g6dTze>0)QF~vcyK{t0t^V95ql(eN?x@%j!Pnog4VU+y$-KOT{}JBO`C0MSI~OxA7OXxl6LhZ0RW$%!RV3N{f!JmqXWxFf<AK+P*<O7im$p~U=bZ5V2>ry1L09`PFU-$m_i_l8dPQ|SFBb$H%z^=k
%Y9`cR*uu`mOi+~IDo+nS9Z>+VIcmU2GP6aSm=1IHsESdr-sZ;9N1oy;Xc(dfo1o%QfNRm41C2x=-Rhf)pEu*1<LA+%Iv)-SM$bguLHk&hH+Fgiz_^j>@lGu6b84|<d5ymbKp>Z=SVRHdPNWm#!or~rWKQG1ZM$h
quj=w33GkrR`cUEV1SUTj2m1Es<+`k-HP_*r7fVjQwe`o=&s2<%DFf$+g6U?llTTJsw9gpAXGQ20aJxDrox@8tmQl@wx&7BMQ3HGa@D&sLJ4zGF%gzKZKZJ5EIBMGcV|(Fh)mAM`p$w3VA9Rs7*A-~Qi~z%2f7f4
POdZ=I;G(a`X)=2r$i+;gS@C0YK<SPC*Ij_9Maqcu<wqauJ9s0ck5;%YHdl1Jj!1cR9Gn1gM6kDCFow?{n(S)oEebvC`9JhrcR6Wo(-pPPd%b70(C}!Phe$lrP34JIR^W(nNHgt0%6P%-eE*P*#F2cut+9<g0M%B
si8TWU6RI3uWucW7ji`=<~3G*<p4-@bD5mOaE8g!bZ!I;n46oTIAm;}lPxE0RzeLvt~rI`AWt4!T%j^=nnCy3v4M4E@!c(q++g3y9taaGA8ooSf?9^8vtUh7ec2>n|D23EB~}mcVlKoGX{%1;F>6~Ju`)^D7Ukc1
6GtHz(A5$7ivxx{N@bDa0e!3Rz^wI@wp!%7FVZc$*ch?(&iU%qe}NB_{57b7fXyEr$8kETXiR%1ncJ4TJ$lmC=w1A1+<~#n4-fGM%l>duB(LCZvI#i(1P_RVj78%n#sunxUL}9Ust5k#-Tys}imV>OQfzO{{=BTg
@JX(WCP-~CMB=`MAyBAdYjT7YGJvC|H4bCt+Er`Tnn&BIh)Kzq|7f@r-1bcBK=-fMD~SZ20UW_KAmeeCnE2pBuOq0trk$XEc|Ms|YS`x_pSWSK^CfG_vjcpPr6JnsMn<Ql7(xI<+bBh|?`n7x6Ssz?4*a0QDwELJ
()W2X5mCmYmaSO@q})z)S5<DQS#g!g3O`wdrZIc|eJoiFwh$EsBUis}JoEg(41-&N=`g%*yGBYbq8!!r^%IFYN^l93TKTaOC7=C%0oZ7_cTxqM6`jhmddXU^I5u<FFeJ&hl84b(4@@g$;zV!bPW>HfU`n>4@#SdA
y1Ky~cP<aAkYSob7HgID1zA2aUa!qOjv;1(=)w3UlT)#_d(2J&?k4ol!D{KxjbM_*0bDRXMuCc8t`-y{{-yW|Kb#cLpu`mYz_AK9A&ojjOkxz?aLpKOXaA@Op}^A8bM0oYJL|{V&<Tkls3x%0#vkWM4&2Z7R+U8h
Wy9hGU_*#~QBp-lcVl+Bx@NYN?at~A7OpH;wEcalLM-`oVghTiEOinvtN`v;ab!Q}=QtXjeNY0BALrU6mZD@K2N&yL1xG%Rn$F@B0vz30i?;bu2XT$|v45@uuZHB7W4g3zhg~*SmEM#*XhGWbwuTh|vA*Zf9ub>F
L8X2Y3F&veM^0~j^KE{t@u0@HY%%-+nnZ|4J3Rb>KkUFJ)h26g4l7p0s-Bw_au_AQb#vF0YwEUbj>$giJat3eBB~;b8#Hf`is7Y&5=(FKPQK%S|Cd&jd4kLw84yQiGX0IW%8@IoM5JzMX^{4e9Dk8Y7bG8H`=U%P
o@Q{W4TRbXU3~kDE!V&=sawb2hwR~O(H2V?_>LQVMUlAcUT+Ul64+(&K^BUe7e;B30D2*HBoli%%6i(55Kb>08IS(yWDmkwJYto%dEgAJk_DYmgeYyB^u+|M3$3E>i#l%AVdbQz*aIE3j0=xS@f_^-aq|waHx@O6
kOi}a2(r~+eEl>ieHpStQRuaIWRABsjE`yR3HexsWz#>QLkT8vQXOj#BP8n(oe*yYnEP?yC#e>VL^2-N*0!&gtf2fCN$i16*CaoBt{=vUp{0iG@1N(b$|{C6D%S|h@-9#VEL>!d*<(l1oWSM>?5QoCwv5t*jrl#J
Ah<U8ywOdiLNBC%;y_8xmTLBp<uQkv6Qiabunr&m+8zdvC<pEO6#$_u-P14~gqXW<?erQcpccnPQfzx)HsRg9^{jHY8qc+2lbl_}7l2<q9{D8tN2}Usz!=tuX>LS2#Q+!Bn?E<<s!mJ+q8AwfRGnZEX67fihNkZK
)^Z_)0X<Oj4D~1K(Pe}n*qP4=GbsIC(h*?@LT>*5gl-d|e;{#207Pcb7z47cDfL*qec5u=i^H>p+27`cZl=#6OT&|8_*suC=O^0^+6SO_naQk4P#*9!xsG-L|L~&N8aUw;uNUpp1cn>j`0tsvr!wcbeE!%XsU=He
e$$IMzqRf?b6sz51%wgvcb`b+fu2kREL6!v^es{Az*n{muENdEM@j6Hm!P=^n5Js|d#Bwlj*UXig>|M;ne1tTygy^y**o{4<8@@t-FluRL9FKTi+YpZwez=#r$|RsvD2n($Gk8F_E{)YWWw)Du4=!-KVpkSuOh^^
up-O+3!Rm-zmhZpf6cul+Fg{Dv3vXEQr2qju58g`*HL3+m9mPt-#|%nrueK%3b6lo8Zya3ZC*ahffinc9Juclc~4Sl+g}iopZ!-!#)I<Lg&*3*I2?&H3<A`fjMrr%i8;xZ)8-oYH#0hNOYMfO`THlqsR2)6Avo3y
Uv%!p|3tqrx_j-K;<cYddRs~(AwuxyL-o#vXt#F?4oQ%dXV;_^xq=J2Me%X0&S4%;v$t$AOWUc-+66w67sK!Nq(&Lp*w<7Y4wthn;|AfjidwlV^?yP#7YyiiYvW_0!UGOOX=n1?kU-X7SMaW>h`&-u^pSph|GV4I
w4ZywG|)jIOt5LRtjM6#xE;j7lk})=BQtYCf>Vi4=xdpyOlbPOc2SXc!k-xw4zs5-eceE#M`Nyg;C@y;W1+Bo5*$2R3x3GJU)_LoyC-OCBu|Y990~T2SljJg0FYBuTj*M^%C%#J`Q#&hQHM$4#{H@@rn5Kw;wvU3
Dp+6MPx<!>u|8fXTgsUP)*bk_l$&0=V<zt3Yhu-sXa?B7(ti>pu<pJhIh?G7KVcQpXj~M9w2`J))O)EGaZ2$>eSQEGp5*+SJ22GljU!Rgb`f>8Ui9~daq)A4;J^i$^l)2QY^y*aQEX;7O-&rJg2x*gRZ0SC;n|F?
Ro_ik0mjR|Nb4O6o9f=u`Uky{g751DPSM^jeBe+U@Zx2wTiyn?35EoJ6xONGgMdy?7xg}~5obP+qCm=k5GY?yB8rj=Qa@FQskTY{>?m9F-PhtJb$YX14(6Z<Z;f1mU}2E)O|DN3u{73TI)Xy}o>mIdPgZ<&(TOli
azj>ki^HJ8E`CdgGtFM@YAF|_1d$2@o_b-(QTspq&fi}|h31EV${M%$1HJPnHJM{D17PM|tknG)Xa(b`aaNnbP^Ij+6$$r8t@~wx#Ht|(;vD(zN@@pFl@-+1FJ)<fy_!9z^?kdZBP>8tv%UaD9#F_J(~;Cs!B+yL
+sPat_*F`e=gwR)65i*@&&%7!An)+qRB7Apb)w4<4>NaEpS2=wz;q+{TiRPNlI0{U*}n-3iR>UKI$fBT%IUb^EQC~zpwc(9FWJMj{nq%}r*p(a2r+JgpnYw)w+NJX^DA^JjtF1Z#4ThGmD&_bBbP^?tyFjdw__0L
pi5us+s@g{*@mpiQNzR_0ecNgAX+He?FlSG+KUfSghsv@b_K|p!f<Gw{*%>|Tt(n#M%mvt(ZxdpvHK&LZ37;1hXesTn6*m~$ma4<RSXN<9=UL6H)l^;wYm~|KLMgE8jviW#~m;_9oH+BpG_da^soPI9379$8~+VH
+G!iH&$&kqjUbr`<A@^`N_zWO>pNXx%AtoDjPkAD_dkNpCFhu?)m#;z*co!;WwiXy2}+Hch*`u%uJ)xlyAJTPm={0g&K4ypf(8^LqusDtO}&nm)^pK0!m)d;{gEj16CP+#$I70+yK2Yz5s7B>M(&(%wti+HZCZg3
ASanY`1~(P{)<kCxn)hMdKXpP8XwD(O<!X6l3Yw>T%8o0!FdCCL;{kz14&D9B#8aH!+F688fFhu3}W;QcEP*KAI$Luo;zYqQ`5;Q1PZlT*Sc=35?}u~<n_&gMMvV<mv1NSIs|Whl%#|CNXggh4A-Hm=0pyRF2Ms~
oiv%!;p;!RQ}e{8$hRt0In@>mk>Aw#=**@FIhw}ZXU8^*`{4POFj#$%aGq0Cwd&%I{>R-Tn>f7E*D6vYh~mTVm!;CBC(VP#@bm5sUrDvlzEY(7Gn0<#M;L9c!mj^bgh-J!f%8Cx#}De46rkQmnCS$yE)|_i*6G8q
xB=ONk5}Zz2`R=JynwQ%qzTurDz`C*kjII0_cby<{ae=rJu3R4*Ih-0bcs(N^64wCTwZxDF<6Rnd%Tf1@<yEroaa%-6eQiFE62$_q{NGWbe*I!IPyr-^`+hpNbT>lRTgh^9+7gEa{;v()MiUNL9ab(!n`&=;tL8k
eE@%>Jx%x}?wbgf?^o|TNM`DF4hjgS(00(p5iXk5Z#T$WO0wo3q=<m6m%9mcg4~q1w*o88p{~hhF_S&;Nktc`y((h2*!2I1?V>QzjeL=$m*vbRu?)r$wljWo$nfinV_vSu0I=kkyfYg@zAJztSh#*cwk)wmb?&u4
h%zmNEZdc5iVx`^*@L1F<t)0)#!w!{kys$bHEwSLt9xZtw)tW8jJ~lQ#)0b!cY`h4Ab6E*XIhTT=ci#1u(;4piP1W6D*Yo8_@>%qO!(_-z6n&1@YQ_^^V%XrQ?C%Id6ZiC>wE0xyPv7Qc?B+h(^rRMpo<MoN)@QF
bKOB&tXX1vPe^A@uDwiEDr`2QsVc-XzEeiwpU<43En~}QN<6i3e~aK&uW~V;mAFvrD)8EslHr<@m(5+di+`3ejnH5Pe17YvR{h+5?d8d`;G-DM&^<;5wks4saHIIPb#s|^_H*+}?hCOIJMiOMOi4=v^lBjxzU|g2
I;$#WfFjUGWg<aifkWSGt8tA8T7^yWjQLGS(nQODPbVL}B~bq&I**KFiBZL9MW)Hoh85j+TuRi6p|~j<Zn1F3u&^OLU8VpIpU!~ommTyBIwU-D%8ENP>I!g!^FZ|;MeGoV22;RLDshDzeGJt$Uw!=uDb61pKvL&o
x>Dc{J|v&?DUji}zr<A=&U$DEX(LmK&;(lv>f?`AxI$dmb-zL8#ic(tQA?1R!aj|Tb?I>LN-3!&k;~6dqTnSjMQ0tGdD}`&e%h#Zv&Zi!)aV9txMbnAzI3t8WE-L~)8)(}(`1asLYmA*jQr>*GEvtzd9^|Z$M|KH
?tZ5GgZ_+jlj5%3xvo*Z2YJP6u5w!|Fdk_GwYP_PuvL=-?ucKVZ1U$P-=yF4^P!xd(>`jUNQHPk(YtZ-=H!uY`Mm^@9I*3H3Eo>7!goaBY_FN%IzLs^_>9=8=g#0Rk6m`_>vmsDL1qaq{bwvA4MSo8s5?s{RB)_q
9w->YgP|o>D{Ot;40Y_>Nwd)2jgC|aL;h!fE$yWB|1xp7&;|Nx|7=(^bTnckHHETrLB58FR+TP9ce%HIDmyV{tGs&$H|xB?>BFwN5-*)mqHO1uomhoY2&lS3_q*Za#Bf@f58>yLyz{l8yq4v(ppFah#uRzzbbBRb
hSOr)a><>HhQ4w3*Lth~YiyjrYE`ctUxA|K1(tOW4Q`%r>+y<RCX|5Y9zo@0S(%`KBQt`0@!kkV0}>+oem0^jWb6h?pxsUwl0)fqC&CXIpP~Oa%gAALHRwe!ie9W4YV1O>V5k^dfaImnA0;As+D=E@F3ODuXjWcV
^mz?W24Oo(>zsqswTFteL}o68Cp4?Ng;4P4^FEVn%jq6VtVc=3{jm#ryy6f@OLZ;3v6Fo)ZJaO3r3g$UK^<mN&_ka5*iTb!U;k5VZYaM2%#UGi&%{S7s!K=yEx$}@%)V3B!jJn%6MXPKd4HK*+f?A7;SKzBltHSz
Q2b1if&nMOFvpF!ZZqMj;Ko^G^;M3pE^~FhZVUJ{4I8`?*Pgzr`S#DZX5%19Qcv1QuDRs!{RgbW9)k~!LiU2nUv?sePPtt@Nt+>BC>kbI4_3YTeNi+i?H|?h_>y!FpUNtl4^)@$`&CferH{Fb5Z3&_XCRRRJa~-0
6}ZjF1q<x2(%N${M1?$;3kz<n^%)9(Cw_+wPX*F58U`}8E~7y>aq6!fy0erd-sHS83i6`*8%6#8TzMmv(_INytk`s`{6MH5FkJ8SITitE{lq>HKLfM?Z?4ils4qj;B9HMAzJ3VUR)(%@57fe+*cQ9)x-QqLvtZVj
h(F~tqQ}v?#C`g`{-NNpM;qmG@#jB5#BT^m7n3w^GAyl|F9fZ_t#9X1kUh^{@E45U_GxF-MSjxTtU{zY`Y|+|7x6*b34wmcik9l4-78et=N;YwJs}1cU;X7MTv)$+e+LpH>Trp!chdag-w_}dIe!RO(spb0<_jS;
nH+q2jhg1Ec}l8rl)#CiptyrOEf|o#iw}2dZPQhjHN>4Rsqw(t)IN>39|}G1BCLCSw~v{q8B)}0&~>|rt{YzwpQ8djOPUd&T!B93piV?sYO_hSEKc=c`r+q{IIe+5aU<PM)dr96zbkKyshk!;&&$Bw&zB>>Z1rx$
h)y<(6lGm+1AnxhksBU1_<XY~WjfyU#XC&|v&jCDwvTk+z636rTVSh~*W#p+LE5M-uXyJC{2}zZx6@C0&&ox#a-M_Igwbc)7~02fixB#!gb9i)0AOa2A+KhoB$SQ@{n1_VT1P_0N;6;F&lWaufuqW>>;NY~vS)$6
nBO-Qlu)R#ai_6Fg#}{muePmyOGOm-;ZT@jC5BApWqGPFcBpY9c@B5nc`)n3taJ9}?l4bOU9;Z+eV0?i0cN&EZGZaDKYl54_a@ppJu1SSrag6}g^S8ud5AGvz@b6Ip!)J%q^Lee9d4R{^ntZsxH1aQA(YwD12dG&
{dE)hH8%@E>(3OgZK6bcof2kh1bC*#h_(SWlc1<>QXeb7FO?E;6T`G?H>?)VN0n1_XWEv+>4B-kk}wW?Hs`(9RpDsK?{;2qSbYhBcbf;R_s+T3{DEr-rr3Z3yzrS8RAcfM8bVZ!*`Ws0%Q|RiwK(`3VMP1fJrN8{
-=^F=1T8UDBpBr5U?&ZsQa{pjflC){FzJH{&aEBfae53mc)Bz5T}C;vy)aQWPX^lQ0CpzW$Z&*n1gSFe%%5emJ|_znj8l`uh#HGg%g+F9XK?_nI<^36h9r{=XK5?fZ=_P56o7ozRI?Vyd{2cnvGg%dGb;V%Tn7qB
f66Vfnmx>Bd5_xsXjz1245-YiKWY8UKD~e0)yS^$vFA+b;4$q8M{S7r(-kIG;_RTr_4%j<ZGQutj`*ao9^Aao^E~wFAlO^*Zk{t6BYbH6;+za@9du-l_iRH&DNR90Inqa8CT*mS;;3<BQ7O{{N|YQ#;CyLk;#dA*
PlQ&0LP3VFlF?Fbi9B2pzNQ&6Ql@;?AtJu1A9{}tnf_g1?6>yc<n4DsD>lNAG+{~uf;Kamvt`Orl|Mz*q4WI*U*y^4EtHpk`#X+Yb4t`4n~sF~13mx%z*3*_Slb^hk2*>cu4mMy{(W?Y&WdDT8HmGNypdZB+E245
yEkW+uVQ|dv&gXi_Vs{KK?(+Gg6JEq$4$6r-699A{5Hg!ndQsrETl>`ds~fPON~u{5I}x8flY+n({v_QkLlksScP+zX#(LbdJ=fd%UH0{1CYIrEnJ}4_GBUBeyTB!l|7v)i;2Pcn1SJ7i0Hx<<g9=yggZj3vKoay
4^mxiX4R=LA+y_!WUC!MYwP`qYZ3Bo#{Q+R3^^5%Kxqb9{^#~n_{GzuT7$6RR+H+OC4YMejL9y7(J;S!%1)>#BQ~*k$yY6mPia>`t_{CGKcs70S>!How^Pj}&*2gl7{3h7aW4*r;v~5rmE8ggisgxQ3UU1|;k+w?
4uI1T!V4ut$y5`5)59-04*s~fh9O;1{aHbw^Qom5C3f+j){oO(H)^^y!l}LL#Xj}p@@X#hvd`PAb=GCX_dw=+R|vM$oLBe%Fda$0W^>W5uScffu?Bep>zTC8T%q1tdcq5RcAoA<su|;iTvS3TwAp%f_+?-QB8T<B
q$E%5B6TJ&XQ$GOz=7`&)AN=iQr#^)aR43QwxXwfzeP+nh57N&0GTf!-HOTi<tYBsh8n(jOLv>onp1&O-yz_kzjA(jzpA`M#5+_KjV$hR7J%$PizOW|-TYX9dsrI^?$hGdRFEE=TIjdd`Pdhx$Ze4xF)f`7Ek@(a
BXoA0B8}IQ%1<uh$<4btC(TYY_(<mOx=&qKtIoETx17<?jRG0%e&hX)D4D7q5lKSFIs;gAVYR3*3px!10%@<h8H<}yY=Nh9@lF8tif<`Ceco_hanC}myksZT+sA?G$v=HmkMiVERveIN|KuFPwrKQz=d$z+4U6#1
b&I_qGpocx$k{zW^h6Akk%2}6|1VAV9W+lHO-{fCl2|jIgV-t*2KqqYmxSUW`rk(kT(ie-?4|xFn{2u8i<4h<z|Nz)jzc!AO+RDR6c3}UDKr`f7FWf-RnTT#tCWWvLn@r3-AnFWI-I08O%7pGAe2AK1LSz=Qg66b
r1EShhc-M~Q{D_S;SFjjrD&X5F%`fJL998k_yFo!-bMMLHVy1s-Lu8(HGOLn$v$R`GR?4}_zvV8p&l`>tE%bEj~D|YQ8;}*Y;&{5>S3T*Oo3CejA~t4p5_=fb{6Y)7S3a3E9;1h)>e(UXC{ocdtyDaj%jf-S%H(q
%31i!sk(-0{|5E&)1^`Wj9V9Z5koF(hjIu1QI{};AuzCa(Dom3M!&(QM%crS)8El3>%9+H7o>?MpZoKwrmVBe;qiN0{YC!QgEusy`CVAq%s{6YXV92%>%kiGy%bQtf#wP9L07VFfH)hdqHh7Oddft5J)UXG^EwCz
RPOrNkRTd^q>}@R&WoQZ>dAh>71ph4<U^ZT87nQ>RMNDHt6iK`PzQ&1^2P3TdgxLTfLn3-R!*7K*G!Y@-PsReB;iuvsAkV815qFE&v=#7L(rsDRg^kqHv_YY5IvlQ^eRKmAtUH$NTG}u?bnrVstwVr)26J}2w67t
!g;uGLzzl{asmw8&<9uxZ?Y*b_8V&j@T7~|3{%!DsSF&-aNqvE)wA%|#{k4KGxKrv(-QiMRcKdoCrwF-^w=;gjmX&xZ`JIwCCR-1t?{aa0+iOg83OpGGv;pnLC|KO#XXV?9<;<R)-+tEy)+Hyzlao0goo2%v6$S7
Y$$=kCPfdX^b5b1S>K}*dtT&pAP{($q(q^(XMYw3i$?v?R%6omXCX-jNZW}|a1ZZv6b!uHdM$<(KaF)<edhG2r11rh>nibSgyFW~J@-VRr<U?z^vG@;bEFz}N6g%1ei!^D|Kbx@MM{oll+wKzFh|*THR>0(h1jpb
T@1M0QsigX*d*I6f1B#`l9ma+_e~Qss<#tqD&00Cr(h|~JA`V1{d4~{lOD)4JB^;7LgkctNPh!g3XcwsJDu2il-Qz8Alt@{0bQ4e%?6|%tV1FqEtKDPWJ&Oq6m|MfqHM3d4Nw*kYlQS{!RwkI-E2}t%z;q!HnMfW
g?@m(p-!O0{Ty8}v#U_UxRL9qD{heFts*OipXpUO^udg>tG_qsF3L9D8REvpOn#NYC)MoLP7@$IIhzi3Tl20^T08r9x=ImAAEgF}A#jCRt%KGeu0<~%ShlQAWqJeiiY&qWB%2eVrTd)*0kIZ7b4&bSeE95(ReJ!1
SYz^j6#a(>QYXJKkhQcY8+z3j@<Ql|4T9wdjEi)d8x10Vw@C%0WPSEIhzMR4wTCy%8DFl#sU!(4rZu~%PWnP`fvRJP19XF3W)sE{?Yb)Y-z115nP<p*eN15lXKL=!1I8kZFz@RH=&yFTYHER0VS8Zjsq;WX`A`0h
$F`OPZ29;aueU`-P@gXiU2VBSU`Vp6AU*LQh7@BM;E=UzWKxVku;3<CdV5f2OMSShzMIH0`a;eK47=v~hkU!|hLYSedwa>@$pq0TXp@O1C`f)hH1{PldT8x%27Nbl=3q1Vcy+l$;RFg6REE?JKo<k3|I=?Ow6I)S
=3(`A$@%J&KDWa?<>RNUEnZWC3=z4-^g@Zp2aCWyHw-csqYuLoTQ3fLIFJlsAERgr&p>Nr5do7znxZW|@*I}_4&j^#u80jc+`sU={TN~CI>tEdmF&Dd2M@*sWlO2e9UMnU8ZeLU&Ir2k;ecdMJG)ac`d!dYYiFPX
{>ir!O9L+sAO_$WdN+{W<Vma~-5{-9S<DYtoSv%lkdj)@%6XsR1jY{;bHiFgbUVuhTo-Vt<BbzBO4>1**(0i7Q{W-~#bM+NxXMf$j6I$tmb+EortVy<W_^6&xioZ31x9`a^Gh`51US+J0l5-5)Y#p)-92Oz2mZh3
P^Upp0>@JFa@w;S`a&_TYUQ)dXw)0Ku6UJ`RmMeCc^H8-U7{)<PLNA8pH-jAty$~CuJ)KAFW<rfz@^WgC8!_nkn;qG$W)$V$u}k#J_-uLd6ow&*rnk(mq^zwOSWB$Bh%kmuADpvV745nZa1Y%m$Z$j2;~Re*!sHv
N40ywdG<1;VR;A+AesY_M|n*di45uLRaQp-4RXP<z!GpultCkRFg?+*W~Fuq?OgoLrl6F@jbcyPMbbfP1_PS9Qp$&L1|kfm3|>N+J&AEnAbm44ZEDE~>T5(15yHaja%whXwSWnWYSvMuA7x?W0XloO8mSO#6#0<#
*k-n-Hexom2r&A7^~$}q>WisI_u{7MhDP^ict))f0<3%iV?3HuJ9kb}1DSaPK^S8Dc<IEg8~^|SGFAI<D~zJ)00Fm~0pP0&=-M>ivBYQl0ssI200dcD
"""


OVERLAP_DATA = """
{Wp48S^xk9=GL@E0stWa761SMbT8$j;PNo<{#^iS2z{sqrdKmd$nhkuq3%JZe*s@a(cdzPi-mX@TLfQ(nj{bNQ&cU@isz(ocCR&h-<zorR(-;(nu^{5+l?K9>jI1>Zk<1>Ob0Z>+ajd<i)Amn8O0M^IsbQ4OgVnS
Qo!6SufPq`Byc<4F>C!FUdRMt?K+QoGyAVQNCf8xpX@vMmk7;RI`psx&4E;5vJNQQZ<-@mPvr^N4I*K8yuC~FA3hR6VZ)0h2*q$#TS|PrNrktneW0V5=aFp<#+M0$#x7wAv_4?LONI91yf2B<rBaem-{>3z3+&Pd
aHhG^8g2(Sjxe`Y%fS_8i*rKhn$7G<Qv!Qi18d)+UNlOdt}gTBz7fIEvS$1j9Lc02oXy$s!_qbyz1)kaAf(P^W?`*v)2OVk>84U@p@-tJzlg|Goy-|v)rC6(mRmqBfm6`M?%f~3Q8bFFSiN_N1^_l>GMLy%Li5Z_
_==pfD)R=EA))tCNU~Zd-$dZ%KDgUsWsm62+z6<rBa{qvBJeu^3jlu-pldT|8jg_f;PLRY7J=2VW{CMv)txM|QgUheZTjqv0)P}@pN!EGB#r`hgp@Qv>F*RjJ{BB8(r-4usydppsUE4EcG-@$o`3Cw&zwFp1slt7
_LjBL)0Y-Z3iAh&(qPHV@WbziBLA*5tGi++7h{N43)+Qc9w*7F9V@R~9Y5{Np@p)w1K^j{X>fwJ7>jx@`WL_0WYXUM5#Z0DQj;ADg(2GTAPcOYPrWQLQ|f%Gyh$D*Q;`sb_ck(7i(J`zJC>q3q5I)LD6<x$Gl?cL
B?lu+%bP;7s>f)tl>LoQX=c8s+~3ZLxV7}Wn{|Nr2kqPV`bO*mDkj^ZG{G!zN}taUtoEH!38P~x1>ls}#p{<CY?=agB6<J=)4wx1W<BjhW1amloi}~VspYGpNR@+!wuT=e>~<tBJ?K>hy|%d&ED3eEIACAkb}7a0
XL4O+#0k&?lv^>k+zBfPqlhuA#meb@An20%P3TDIKTwgl{No+Z04};_78o<xw95)vSMWd{_YY|<0ZyDN!;|q+E$)6uy^Ep%t00`-!a^Nxry1Y)Hfvi%0WZJg2htsicntp&^i$Uj5hEX@yMFv36R+A@`DJ6Sa|`Lq
V>?g#g!9th1yl`}4o(S6$SVaZsVt=w)I|mDiS;))N^C^~XR#A=9I~(<P$E;v`)2MrfS3RITnsky#9zv*m7(+rH<A^fS~6m(J97P}_Mb=u$(UzYmO)9LBV_&?fIc$mIr%&d5kkC*nuRm#yG!`J2QaRwK#Dc<p`%HP
j%=Dz4Z3UtJR+?Ry8TXmpfgth`z`zCAC2f$TST5;O>rWN3f%}Bu-P<Zv#P8^efa(?;VLxYcJ8}gfBwyhhprlH&EnUoveH06X{K$_cok!oQ{^6h6H8;*7Q7u<DmhQ)X}Bp#CVpKlE+mJ84l#E*g93RFU!CNGZ&IEN
DVN~?qOoKRl5%NjSxZPbk!XiU^Ut9v+<Ow}5dH9vGKbx^g3y<Fcp&?wsJ7$K@!&1udO_=o$?)!VEu)|&i!k2Wpvro!^H7>+BhLAX26LtE`jUPu?arY|aH9pmu^}x4jej~zcolp>yP1wkA&rY+33RMY(GPSuXIuLO
T)R*&y4bm!ui9CYfHU3f{s*3i_KYbM(r)E7Tahbj64;Sr2fF0Y13+o_yQ~=<I7n-+*JA}fAQgk?bZ&e)2Pu8~amioxyHfH;BCXlmCACTcqba|_L&B3@_u0nzTN879z69o(oEV|P73P1cvu#Ic`5zC@149PW(L+<j
!`NX2ITjb>0xI-@+?r+AX`EHKtgn_)UXwo<r=W!ub72qF7CcMPS?{w78{x#_+an3EGJJ7z0MV=!XgZI>`>Sa^tg^zF#55o?x?zBRjVv7T<gv^?z$y9dUQ@Vyw7`@;LdSM0jUh)VL~4=zPBvkhU+6vhl?>}_|I4MS
fjV%_t&M(<T20Ob0Fy2gG`Qov!~vjZa%R}wwE|r^vDLC(?dWBd5vsPbuu1AxRNt~~7da<~HOLG&U0@4~GkbWeB6p=?WBQ~$(L)+bARIlAcLIcElXca44#`5JREZ7uL|c0v`5=E;b2J1`LN*>KIxe`iA1F@azIa!7
ex62{1kipiCLSGmE=0eMLXt6VI(3eI2<nM5G#OW;dyKA)hSmdP+-#$sUzOS|-SjOnN(8Q_>~)!~JLg&y4_9>UEoTxXB-LkxoBzf)Ox_eg73~p5c%x_rQM+4Alt$Fle654<YrHgU9@vSz!mTk+l7Fi$C^K_ZRh^cz
hK(;l3L^4<GrG7N#yINWp&D;-k(U2lg=rRrG1R`y?syQWboy#CXV2S_KL(I(6Su-@N{6Q%w*2q0bt~d)jZ%alW~Lb!yA%1W)X%jclf|o6TmcEzN7tM#f}?mS$8K3s9s6<#P;raaK<X8DPy{cudOXZIA3g-?&WFf+
bgD-ZeUI}bV8PPVnOJ)HPA&Vr3pIHGGIvr?pyUza$gymek2x#=F~TA7_u4%Xi9Z}9&B#JcJRzSrnxkclLTc2cWH-{|Cy83EN36EgWMuRBH1LZ()+RQVEGb^}l1?m;s+3cIbJimfp_WK<>n0$u;SLAPNh54X34ZmV
R?H~ac=yGVjchp2AkXG{(llT?KmE0Qmti!GxE2L$3JEqDnZOEmer$;+1m88UxPI~yVZ!14aPi-!q%PZ0ctd@zxk1K=fe#5%H*kn6mV%;uVI3);5h|+0ES~Gn;@cEjseuV%MtsnwfR7r%55L^3!XTK|SIr2LyI5n-
gDxu+Ntna51*-xNwL>h|&_H+bHB>#>MF@uF7f_y72U!frM08N947mv=Ainq-OI!*(B!c&BPhm>TfVI&P*?BsD%fNx^lG{x)F;XUMBu>%1eg5UxdnX<$n7Jm?dJ?6Gtn1>=9HQyMQ?9vC_N7H~Z{*9g9g}eLE2ViW
@g_p+@dL)Bl**$_wod*j!v8`F$y0>NeJK-aKR`pacyQyDoLsqwigyga(gyQv^OmdUn@32&^D*)4R4~KR@EhPi5r;HUF}4iWhE$ONuVCW~fi;w3s<6Qn>Y9oU7zXv!A(Y`%%@sj2j~9fM5WR~(UbJI-(o+^;Wz$`h
xXyp!-p!l89psEg$#)l}@hk!Td3$BsYcm2XnB)&*Y?PoE6ep`os96{oXOKZEE)7zadf`gDM14h(;8_2ygN)!22DGz$3D7zvsMB!`$8v4FKAJG9|J3ekpQs6#6(@Vn<+dRmh8L+(*LS#mq$uH}QQArDnZJl&MU8&p
ttPXfD{Ja}*x!Ek#io;?^iEj9ebrhwn-7b-yc$X5H4~*Z1*5x-={Cl1EITr^<$k6%RV0fDwkT%)ADnK-b%R=UlnJRxL?`!iEn9@Vu-T*Ft-FLFdP8~l1&Tx{W83uuz{3`^L0j()>cpo1Hx3CG3W%ik3?rFiy`N<S
!aVJ<G7k8oNq+<d1WyM5eLnUVX4{-KItP~QZ(VT6@2HwKTRFIhyCD{sY!F3=6M!4#f+(ly_ch5~9d*6Q!Rk1}Zk!u@L?_4Nag%c@(fi#-{+i<x@TWf0wRE#ovFpnB<i1NZl1a{H?>h{x=SsPTR`cL2B*k#J(0PK7
ER$q{C-CKA&n{F&_q`wDr_RkcJNBzf;+`Dq#hXtT_YVG;EAs|E7nkqL?PoIHPhbdha=lY!h^I@jq<NjDehIey##9VcWe)dP(^vpXGa85A4InLv|0(}LrHyb@q0->nWo+nq^ZrMIB@|f70MRWl6sj+EmyVTuJR>V#
gv}^CLL^`9<PWKQayOXY@eb*bIyn;kt~sx5%FM+T-Pj^cIgm(i&@&Xozc?5Y(2r5urITxHwzY%vnMayz<IG)BKyAzLdREl*+n@#2XjeGKxf20^H8@C390mXEW@ZPa?@EM%OEG}M%DHbgmbS#m`kd2t>bX0<?lYKI
<QhSP#*f7!up>PBusYZd0A!5nQGGW{J3NcE74a&Cb%0+dBP~8-LkT4Ltf#cJf`Lrwj(ip@553!>PBcpo6AFVQe?Bm;H?*OwT9+(JCwnL;($<q==dF5ohz7bbB3O{Tw@fFziqw6*?afb-q?Ezb+u*9QDvW*=@Wxdw
rg>30fXu-&0>j<i+!3j0q{qxUIUiLFJV5-+XPo(jh+{uNV!4A5FJ~?d$=wYTWnbqSo>nOV7PPhtJ+E$)OoBx*cHeqD2ifFz@k=Y}OSE*Mb;o##WpQT2P_w3;(QaE64yt8O0ZZNu+0zA#+1ti+4O!p0OC}6Ai}+=*
VPzg^m!R9;OA7Wor(`7x9-l+6R!#px(Rz=YU(nEL(@18grd9rQZy{<3emCAvbE8rw5Wk~?d?e!&ahb=3F4g%?<tlk@1q}-9efjb0DOENt95!EWC-S1oP6chM6>xIy*To9*v(Pp|XSa(7yKDWjv#9J$2ZVw322$n{
z$kA9{g?tCQHknKIYsHFT8s_;&yHEhkas?692TFa_%qbNW`ZR!W89}7T_iKZdrA@Nf4Cx=6%oRO*4E{7e;X-hp{wgDX`IEdF|s%3=R$HdBiPZ`OKC>#GoTukEyeFDq$pAFhQGvdnEV4A;Chy!`J(yAyVo4>6vt0v
;(sMJW5y4TSnVV`qGC~<?db%j(*F3<r6Gt7zi%Xl2TKJ$KBfm?u>&;AP9pJPfzOk~X18&JzCgwhL|$+M$}OZyc56TA#hrPT>-Y?(`)6`<&MT=v7oAoCCSc~@t?SSy!U|_aroM}?O}o#`Yi`SpnE)iwqBXwX=ra%e
()pU~<i+Ddnd}X^&LcAdsc7F6p^_$__iH=X#|*<sro!1&$?fsbspGL7%Pps)F*zue4ES}#aO>#%zrqb6mL2S3ZjS+~r={7PysKB48BAqqhwl;Q1GxemZmP7=70#N3RR-G0ckEs16q+r}PcBt|YN3!f`VTton3%p;
)}`ZEewBjA9SETv{e#m6OCQzvfn+Zt59b<RxSrEN-13>IOi8fhX=s`cDI_cp9LDvOo~D^cBlI>|mt0?!aB`BiLV=vdUK8mj`Lf*YsM#LtXor9TybtTsx@!#oy!!Av^GVkR(?*1423Qqj!jn>0_VvW7S6$!(3GnTE
2ev`^$pVKrg^N!7Bt+dCKc{IZV~-b(CC<on_Oo)Mv)X_Bs}Zt~Bb28MPKc+T?&Iw}L*3z+Gq7+W=xb6Sb8A%-y!qd{Lht$eDgnndL`J74L6}0)lD7SfM!LBd;uyr*|NkL(e!g(OO}9v{fs8~h7qIPdkB@s{z1>U(
pf8mhttmUpVr8k&)$f{>K#rJi(-om2*_);m1_bIIf~Wn%7I8-@i#B)`9L0C7arx<Z`bZ1Fec20`6{5*iufJxv4Ma4w^PgZZM)<3Sn_Insuhg}7$r6kW>zK))B*M)I03xn_9K&iQ@#}7>+6M~@J;VrQKvglCheB9f
+w2!T765bs4aG5f^Hq%B<;HVKfR2B`ts^4<_iP_Gw@v^fWnyN*Q_{gO_>CK#KW9iHi#y(DJPwZXz{OJOWok;B(ASr3pWVl(q7D$vAob!gSlW=jbX%h<k5TR?>G%H&8udnBW1XtR8P?{J4`evMX1i_W?}X~wy<O+U
#$eoZJPBYg5iJ`|pY11ttM&6*Xue8?dG3@$Kch801#poZ{L0NxTE5VjeZ{&t5KUJ-yCtmpl@xHvu!6sznx!Out@-a^lcPNFcagIrt*&)VHjKZ@y838b;uM>b>VUy3=sqz?(uUJFVL3v@Zswu!HK#P7>Vt5++`{3u
)q01Bj$Jn+<tw+30G5bp<56PMMbWMKmcd)3UYO+KS;r}pFmX$GgXBfZ_wjYZFJ|9ACoxoi7qkU(=I{?}oCIG;3Lh);HJTCi4Pw+RO0hznv&qUjqo&!eV%0}QTnDrioEwL<8Nx)x>K6WwAX3E@xZ(kuO_;yC0X2+k
{o>V@1opBpXJ8*=?WSE0_%#n`HhQgW3;8hF<aMNzQ5Q-&e<x@JX9p^T`n6O7`;lg1<ZB$dSTv~6OCU8w;Uk7@19*YsPMgnAI(-TVj!Z_?wj_0N2#n&e4ZU@DX0p8#4Rd1Wv@Y=D3gCW1z@cKf6(`wAjBgDWYkHO0
{)@O~>b1{>wLcoEfW;1y`?yQ=$q8{P4Gat9B=@B3$}|h)ZB^9)*uBlzj`WYZKRw#*Y}R4E#<ge3va*X!r{z~QvY(KmOmPoY7vB1#>p;(ikoz%NfH0NzhDX)t9mB(FFhf@xXC+|f*Gh!Pc3&gw=x<h7D6S1Q7<oK#
_=o6=*>s_T7fK|S?vu)^*X$<nAyP!Ad~Hi=5}QsaX<=$G5M`V9l4z+&Tc%P8xin*wY;YqNwU4erm};!6ZL9i@KYT_YmtG1Z_)5sbG9r-wb&M#aDY(i?V$N5VSwT!x7KpJcCxg0)kZkA7t`+Mq$zbQ%#<7zLw5R^3
jgLeAj_^TQ2jGm3wT+o=7eHPqGY|<Y>4q<rZzl3Z4`|Ss31^42zaz@(TV%&nrUvYqb$wH3k}>|-%0Souc-cU2g1ZA%I15!0gwcg1T#PWqdF|q#cHvEQjcvPD#R_W{eP%fOV#3rYRl&=xXD08_O-ClvL}6N1DNV2H
_1||HKN`Rro88Y^>wG_`8|%@>8*+2^loLB9O~F3LYFfJ)WS}p=QMvjiAYqY{TCOr0I{AFNI%{mWE!6NPsX1iDE`w)>I_21R){aJ{b_;LL#O|a|9&8hie;7B~6RPhL)vcJ$p?F}Dcg1u^p5UQk%EbxwCXQGf1WFki
AQ?~A3k>!b(hdHfSFQ^lerPW#*qq?@VNv~%wFxfY5MrTZBm;L)sToDn-EF)~tOB&-99m3VlmavYj_q?U^2S>(3RZHJ*OEkBTra(~x<}$6vNxb%EnZK!><kc5qzP{E6szEAQA*)JWj-q)4y=LCZq>ws(@{U!u@O;|
*amfF)e<C7?#$mXc=Dz@ouc4L&=TK(IP~Bs0J-}~!JT%@rGMkvA%1NF0Ywa0OsQ<HtmiD0ELg9Yx=|y5FTffGw$y6k%}R<rWOTmuo%&o0ohr%#UfC#mQ}u((hkor#(K)O>DO4?I+@_si`0I26d2<t#*+~;9SLOuw
7HmlquDfUI5g@=>u*ov#*;K+q{zBuIma-#)c#aSmUrKf^pbcd3yU<^;qFjfC$N(V5<3+QH=9FiC_l_uCjMbFWMiT_vDvcTncq_Sa4z}fve-5JI(%Xf>bRL7o2$=-GVfT=}HIc)!iuv<1C-9CcVHgS>BhU6}WwuH7
ex86n6eAKPqh*yS$6Kd@=6Unn=G(eukOmmHo$rOjz=STpv7dp#Ds6h-zIc0eR1>}1|0c>)EgSa6R_1*I-H3Vj*rq0NzHc^9<t-W`UZwd1A!}gS8xu<5?&INe6|{xR*0h|6$Go7HK$DUpA{LGz%e#A4*D*0@;Anlw
Bpo)6WXY7#U#uLQ<j8mU9A*oNXWI0_aM{7yJf3)UJAb5#(?Y~(cHx~G^;<l-vFu5anOEMC=u76@XgruAeccdri9ZXlqE`i(;=>Mhh)_wRV)pGgNzJPx*?OF>Tg(p|-^s~7Q23+Q;C0Hn$(-^@8i6X@##&q9Rze?A
74j_}swv&ze1d#Mu`Fv#Pvr<Q647@O*UrGwXCbvfyMnmE`XlaxQ#pJqOZ=r_c%v^Em_yI<kY(e46lU3OgjVFLm7rp%-7d2Gk-ZlC?hUL;+6~)dI~m)u+zJ}v$<vr^uz3VZt68?vg>-#o1mnp#?d#lWk2{!g2ePWV
DE!<c;W3Ph=?v}6LP4tPN`7lEZf;upqcEEuP2|0ii1xJ@vl6g?o7y+9+W<$UR<!4Sh~pnFAu1<}YosWKct&48hGI9aw>esxP{Z!Nd{hK@fqd-}Ai+*ldW#a9dxRbLV~zE6!m`K@*m*TWg$l@h@$8eARfK?c$;QZm
fU22&JI9X|Mht5rtP}{MYLM9=R%1gJhyKQOC$8l1lR$?M@ryG#&a$K*D8bFd`O3fPFc~ModkFFi6_SoK{MfCbQjE%%CX??HAEJ=P&ObvPvWl|JaMhzQls<kRvr5Zhcd>m<&H8Fc^0K`jjuiU-ae~s(t;L=RI8kv_
rWjk7?)Ub0Qx_wyeb5jBkS&5c37ikr!N(!7^a`Y-FSZ(ztWs12DmUpy9npz*ttn+*Kr2BIJkgs?+WmZGbX@fBAmv<^$ESW)0aD(@Xz*uH7VPl&;Fc?VT>kby|5UhgnDOeohdzeI7LlH!=ty9Dq;%dG4gSM4R5jKr
+^SOkS_1aWqm?heEb=M7mLL(jX6+hNp@v$9#0!h#*F}(JLUad%DycxwAtP8+@~x_c0@m<M4ltHZXX4ftCWXjTAJ%e3`dC6%$^C1NnMu)Az9Uf?)ZXV@-O!&zM&c$-O@ON8b67x4TZht3QSpKFl!D)qncp<-M;~*w
Av9SIOJfWZ>FFR&?wOwJ>YIA0(F3}h`H<KY^5SCJMY=r8JT~oj!u{E>V#_nhOSM_fAM$*OH7{l=rLU~YZ${y6;&VI@1MU5=B>KE8lEsuH6yH^|5C%y!J)`(B>=-czR~9@dRhR|HN=aFybv8t%dBxX;nOd)y%M{%i
!-cHR<~ACg4^S4gC~cnGdnRVlTSOXtI}hJ0e{*s2HNKI_D?ybX!O@e3__bBfbUl(>U5&o{xj!7H>2W&38Y%`GXr?+pxL=8ihDN7!9-FuK>F=_;cXf_F0xj5BOAmQf$Bor^`*!`ty9r1$q{-IY@b{>crQm+7st5kY
UA>yU9EMBQZ4eUyo?F3|MYo<uVN)Sd5BKZK$7M>d5U(V0VF-284VKZ5EQCRq;yQ02;K+gobI%ClOmnKBT@37Lq&!qEyzx|PMuh5)M#bP<E@6SO{NJ;Wb3Jdku)JemyRiaI?H#s}Jx~pgJwEZZv`<v})MCgV<?t8K
x@!X(eWie#k5a%B!wUOtvU+gmQ#_nr2wPf$2Z^lpOi{l~c{0=+Sb{P^1#+B>L9;vSkpJd)O67lILO`jcdB|l;x_&Gu#dYM$qpqa~hm{2OC`;2=1YNki(C5@b8CfP)EVhJp#X`|~IDtV5-Z?)V`|-wp-I0V04=LQv
qx{u@$l5l-N))yYV0g?Hq77r8es*sRYfa1ER5edEl>d(4_X7hU@cwRiN$#0%fQ`p513ExeNb^8G)_wEmb7{iOiA$+;(S<4`PMa(sIPrj^4M^do&K0|OC<&F26!gA6y(kyLAsAbep-$?H*J=7==ZzYr{|P*4;_Re-
)qH0Y82T?1LRvyebY}zOI+J<_kZi%)<F^ns-XTaHrjUb*3s3=kfqz!<$6_B+-GTd@2sZJXR^bCg#i)r0%T>El<bO}XyKkMKjVcGm7vu>z!$*1vZ>HsnE<7}ubJQe+4lPC)Us`{@Llsp$eT3T&;+M&Vetzud?aZ1w
x3Jl)QaVZPi2Lg)D7Do{vIL0+`tNTw@T-i5%4*;%-D@u2A5cT?iX>FIT;sSm9Mg-H-Y4vVLR431a^E(ldbklsy~fkUfhP*&)Fe0or4Tw!vgZ?ipK=}szCeK;Qm1I%fq!wwN*KOPo`%6g@f7>{)@#iMp5v)XMUpfU
v7;~|x~s|QwG41fm|g0*O=_5+>CP4qg{AMgSOE1%luHJ`Z;y5S+fu?u2%B$8fkbW~`4sfsPCc#HkdFj3pL&R=C!qG0>3#Pq5DaoTx#$Y`^2^%MIPwW8Qmy=itARwo{7!GNchNdl97g|WO)G^h97n~f;<+(@nRI)S
D4$jOM!{Mx2g=Ljpai{ZwLbaa^di;^K9Q)xE*83toQv9@6r(jfX#uh14MwKHYCt`v@N62Jdrn#goz3mUYf~E9$QBz7@LwIcnt*t_c+>0l<-)983Y2zUc_z(;iS)X$@GDjMLbgNl{V~YzjzEHkOe@~E{miZ}>{a}0
Hf-EEVCpKFYmgRVTmOIN(51@OZWmJ7H?nJE+oPXtF`~0?&jj)c$|FBw?9o+MRn`a6?m^EGNsdJ67~uK#v`lS@VD=R|>Zm$PsyB~IfU_s~M=yZY<^idLKdmM|?)j|nalM2}Wt#q-y;;VmF0XKzMeZa%cvQo#t?3!9
GENIz`AaSu7QieUE;CYX6s}rzxiYJ7boVP)x#$+PlIJj|fSt*>bh#*gj*o97U5!v+g7Xp&)^(XxYHmIfwyKqd6)K?`_ULii+d_C_KLmVg%Z$mU@!RVai<_xy0&O#0?H<EFIX3w>uRg-z1BZdl*Uh49OCDt8l9=MX
AvvZBJdGX>)Qt4#nmhqhS}%HMuO{W$t#3t)D<DPw;lr;Rp18*9RX>Y-!hx!J$|kVG*skI2#J1MwQg4DXmcrryxgC!Wtl65<=e*5kDi;7}RpKvvLh_+%8`YHxbWny0G9n<;3&3e#g6%?B(i9Ni*;HHFlkx{y%7`x)
kg}|7RegYanC0+r8uH8-9uH=No``m6%i$|at|YHA>vugBsz78%1^a&GR;_6pEMf|~_?Z_{B~)(tG$n1+=S1jZ`TrF+xsO?7pA>S6fr{X{q)g&Pg9HyEd6IVzucCh|Krki}pK||fg;TG;-bVtJh?Q@!Okrnm1GMGz
o@XB&?y<Y&m*SYgs=6bx)*fg9>xWX}tazPgzR~$x67r1foiEV=%*-uYxC=h<1U|&IU7t$`e&E)ImXKaEi&YAd;;kyV-Z7n<k;5ppX)7S<ei}Y4tHXd#>f2>frQa-qf7KzS)mo{ltSnU!`U`LY_6m`xYt-Nm>bmdy
jkIdOk{@|GKI<jTOCkFqR)=r(g*nNMYD^lyiCXMd+Ay^xk5Pv3`48R;Q_|`p!r~o>bPO%B)Gl}%@coChy_;h#bhOC0&6a%CK7D~MR-rMp)#$C<0l~r!+-(YWh;sV#7dYIh<C44Lbs#%O1F&hzM<`<@TaqXs=xS6H
jhLqexM9T)>1Hstmnkv?@5md-^k%}3@Iv=+85XIVj5913))x6v1`vvxI<Sr^8^ATiPLUF;zp&y${vh`zM4(TY5cm@<fZatGmOdb=8RN@61{q_n*;4Or?7t&wS16k{gomM>Qzi4Jw|y8*8f?<7VhXdQxFqa*yt1V}
cOaLhhjTYKZ5p&s>E8FsH~UwFbejR^GB=|BXxa5ByNV4-WE+(UEprGbU{_vB#dgwicGim<A^B`mCRdu~31j(F#ilJbd~vOfkw8g3-C9)2YOag;h-@=bnRq#9wO<XK@!j$X%=Gu);aAZjN-b6?na?sV9mxNzYFKpi
moK6In{Ru76*49ePrac9>s1SK9@J#f`<facgcXZE4Mp;R*`6{JG9U)W^AkXN2CfK;<@gEmV$rFdltNtkRa3Dt2NW%B;1+P1Hv3zf4l^>Xu=Jw=YXR0}y^quC4u?)Jq5a>UhI7+e>_iu#3h*g^_w6Riv%FaOtZaB?
-CjbvEkSs{R&Q7Q_$w_RO|Hims!X4NLs~j3UAcsxFbZ-=RDaEc(m+|?hmUT8WAvwsZ!$NAYODW<9ZP`|)IS=pIcOGed?H9%H22e)OK1%V80+cvTkVzhdA8%DmJa2>KvLTWawFq)6t-|V#Z9nIC<?Xf2}9?7B*w`K
H=#KqhbT~akfMz{Vz6OqBvkfw$|+5So&)#JISw8(o5qnHcxB%@L(qbOW**{qu6@eS66;=x3nwZ5n|kxFE5Q~Ns=`&?BrYRmn@Jz{m;kCK99P0l=Pf4QQ>S|&Io(8h2jA)t=sCK4zGzXLO-RG5ahCGcVJEKG#h<I{
=3*bP!V{oQny&iGOK07R+ohcF9Hj!dle)BLujoqg^<yG;$D6F8f`MKm`PS3jZaIu1ZU3G31HT!w3qWEi!vhmt3hv^8c|{s#F*#P{p#t*{g}9irK=b{!cf9M}!r*zJ4k*Wv_QaL3g`1HjSsp2scYx#B#cX8K3t_-8
5e`Yq*7?OP9HIE_<1}){_#X(5h6L_5tcrcGVD4T53UUt?93rhO`*r!$*W9cQ@ID&bK)wozE_h#_sGLF{G*s_4O92CBOQ~SvXX@!nBaR!ep`dO$oBF63^5={-fq?Yr&*GGZHXvcNw8npfGJ^&dDb~oby<h43(@;oC
0=e_#gjp(49jB`;R{Xp-X_WgMrJfh=#WK`jx`Cytm~J*PxH>wrtwBd$)`J-e;4JCvoX#i{jEDtHTzP_m$bmL2@`ZM8(<-s3(@1r8Qj&+ksH&6mTH+`!SWu9BAp%G5t|3JO6JP`Jp^z|B3+c-4HL^JZCbpteiH0#D
->B{d6|P$Qhfg8GZ@1TPjLm8*AoxR~tM-KoDu+mtI+~s<YWADIkl}4pt)SqHEJ|jgc-nQW8E7qhL_?|B1e0~4q^7S>Xng}I*dnxcCzUb`<d+xsxcflYBeUa>Z@_<INpjhzN!TybU^k!DMazfW3ey7rP1-p{IngcF
6Dd;G?!7km$^z=@cRUaRYy$r*NkiWz`F1>!!k?cdabDoNW)=Q?wV>H)^H5i?Ze-3Zk=?Oy{zDkbVc6&ImAtri%rtGn1#k8A4EKUsZ3n9|<eVdg8w&~{dhmwEdk>6)vs*&<F+keDHZY>!jAcXwhoY@D{v352Kw$^L
xtNhS`gO9ei|+fb$mbfN(R-dqG+1g(V)kvCUJ!2@6OBxF6frK`)tTX<TT_kx$UL_G8s&Uq)`Vf{fIkE=|KB9CK&JYU@$VU$hU&8{O_!AD4hJHpwx4S?)lHAj?RpV%mIaMNeZG<bpZ^K3G+8_(Zv&Y6sg`SQc@W6%
i_3d1q!&!xA_P^ug(<sM2kxtaAN5DUkL#ZFK*j*b7tbMi7H-SL_5K9wNh)|)K*G3QjKgPD>i{-rDbRqIkuU?1g<?rJkWp>Fy;nfQ2-QP_8Emo2r#2ROvTn>7aEEk+zy=&Q@OozP)sh$t*T9E4H7c6LKAm+n&r`$~
ZHh`<Ih;bI6g=-dgaL)2J1f96PVm!48B7Sq<|*=-Oz@Y*W$NE;hK01JNcdjZh+%9!Z8x*`g?1t9YQoBSH$qCIUq9My7me_6GwuqRP#8G41fIRvO{e)&#QdX&x1|engeOc{PNA>3=l^SN&hU1^NOK&Yq=IAP{M5+a
){Y&m`P?^2(sp|M)*5-vy|SkO*)+i<|G8Xdl4Bu7=>8buRbB0dHy=Rb&6)os=P6v}v?Rt^n=XV8z5ZhRCe?V~37xwvg39PPPhrVrNzLhnVwtV7ZCAI?Fdp({;?nE1v(CfgExRtic711<0LA-Ozsd4K&{CH`COt9L
P}wE+GKf&;fh^I9X@$(8o1vLBAys)eZ)_q4AlQ!>>*NS~gT6-&=wrq5!zz{;R{nyBC*5+wMU%*+a!)FSQxTf-)yO8RSjvrtG;5o17^*krZ|xerdCOY2th=-Q_h*OF;g_HSk)6a0_=|Cb08@*;&Ri`jgGpoH1bOAf
!cN|QsIVHSd)V#61c*hgnDNmh%_9T(Fc5Q-V+<rN+PC`ez0%YR=sVe@v$^=e01k@(6?Lf+hf6qQ9X#{`yOx7V6Y}zBQ>kei78nwh%xfZ#E51ATjKz<K0%4Rt#6rXh=mU(s^i_voK|^4Cj#)c&rP!d*-Ku9R$f}A4
<)iXde{~KBZMD$Td`BPKYUeH{jjqu5lhkr6s0jdc@_QoH?vr1L8B=HEw3W{xf=9e2q0HY(en|NCz$--%g9Ijo9NO&PxsGOY%Ab%Dunn8%f~5*+$>DIL_jC|F&Yuj5V@?nqH~U1klJc(2t%jQN36Uf#u{;AqzJ}Cw
u?>ni6s(iFn0bPl$de&ML?QxtYJ3U+kGM}6eqiQl95)8@dSzI;&owy(wGqe&y10Nf#(Q}+YfOAD1hATN{!@0Z5b<4^jKiHj6C87(M<{Vo756=XfpV(tnes(J&{gWo;L105nD#@6x^1tqK`4>}4}pS}w5bfD#_f0?
Z?nKiFLcF!T`SE{WEiFrv6Fgbt80Ozjrw^h;@mod5gFG%bRXOP<%UkzX3(tsq*?U4bJfI&fq(9-{>-J$6&AyY=T|~UJNc7*JXIzvIZ7jiHdPdW<bhEONks17_oz@2k+B^8)cT^W%UsNJkJueN!L;VU{e7D^Ay4Y(
7Qyf?=gVo|aqQ^+iU;!X1&=LQZx%UH_w-#ryx%2&`3zrk{9p#jD2HT;tD9%j>{Y{M8z`|g{2Qa7<y2~zXx!jmV{k5O@w~WIomLB4|6cBZp;$6<j5}Z9+HMdAJ}0!V<)gi~9poFDtgK{Nf~dH8EE2ZhU^QaXjFBu7
#j<H02rCldregQkbuA^Yf?!NMG@p|qtH22PzNF<syV*aFr!fWlpc|ZoItqOF{tY3`;BSnpoZ1Oy*BJPM7m3-Y95eJBoa}EPXRbDi3vn#IxcaVbBXJy8Ny`&>`x_{iA{qqi+Qaj=X8R{nO(J#QptqpHpH~_eO-YQe
jjGXUp=4lF{&z713Zo1I!9EN38YP`IwT9bavprh1;<iQN_08G8wBJAw)NB3;QadcLI@EHgrwzT;6_dLn#Rt@4hc;I(29~W~43wTe@UoA>T?T+WLzeJ!HQcS?as2ckbjngL#R~#H%bTtL{KSqD{={K;5wXbhdajPj
6!|NBfM9eNi*TVT{LjN)csc$r=9RkMK!fL7=O{Q&qo#PNK|@g9TZ&93J?W?>wSnco;fqeqySZ}dw#)0a@+a1eq_Q&vMO?B)=6rV#yOIj?LZpoeVUWwtHUFIR42b=xWcJwj%Z7^raNF3z3{}CbsXP1a?F}dsY8aQ1
emqaQ_QzrZ_(Av`Egaeg-y5MZNn?QTcKgmz)e=C=sCE=CBHr=-r0WtqpI9=r$cNethjmzU5353>=9#n(2j?0P|E)kEQIUC&qNEdz1~FE?@cJAq_7xuBD%)@ZLKk{eD)&f?1NBl3<SufI5ul<Bd<Z9|-rsAs5$i&d
TU6)wnq(XK2lL3D?b(i(Jct+$_Z;&`S*jX&OtO1^I*?gE_Ty6kR=lj841Pw{%8DC|lRD#!iQ_kgr(OX;h4iy4@)ZrDJI<;vw0xjO_UBn<rgbvVmVU)45cApONT2A0hUBWU9eY~RPPAm&RH!vvJ)TuJHn!NbbLoxr
@4s6&L$i}r(?|fv^o$z)j_wcaxPO!wll7I+Wc1va9T_Vpcf@9}IdEyjm59F-;eRzt_P+m+8P2TcePwYUTJ;}#(aBRpOcESDB)y8nUJP)p+bG*Hm$i0wdEaP;1Uzf2e*I$-E$B%P;*|CeXKp-)Xs0;p>prAD6yxRw
LrQ5eWmAX1SYPTk=U%H}b?#ZZ5wuNLi~!&pPrS);nW0gEp3mx-(<}6%+_fA8Y30R^dd2!pGbslJde%`q%)45u<zE87qoG##4#fkPjE|yQY^guqO$IHF;|a63{mZ2IlLCNKmqRGN5A`l}Y8cel1}j)etYfMfazXwc
Jct)*?RAk7HtqjqK3Xo*Q8&oS=As3E*A%E9a~Jb?f@+#dG5`SwpE%NhAkGUu21^zLey!+Sy=Im0LHL?2L|3&!$WQ;Bqzu>Yxq^a+p0}?Awhu(h&k(@}#rt)!R_M__d5@QIFp%A)&r?0e(`q(p0nz55F6+OQ7jxzc
FD)*fO2Ck=>F=rp<CWP#Rwm=qKsBLeIo6-Za*nBnCCJ=Kua|8DT0+<y_XL4@vPK=ZTStrT7?!Su4a%tDj(RxWlnJpGjfS~|Y<oi{<?x6T|Gx;6-X&Y-&*v<xLTv*ch7w5cbQB&5V>dLg1O7CecO5M$ZMPwBP91YT
X!IrG7~|oVd_4Asj^UJy>l&pKFiWN0TR4#4!r_;i;Em+5V&k<|4@w*iub7?<xZ7jxIHa&P-#NvZK6WVb2O53V%&mni977qT1g4<Ff0G!t7t7!HW56jiQk#TT>KPQ~;u%Kz_7MPC0gg}x{Y(Msk4;metQ8O0gpJEu
7`iP(J#(?d!E_iz+48InG~t@#PDn0viB+&9mtQ7r<N2A+N2Jp9`Z1DrbCDbE;E1@;^nU7S3zQPqIWuSmN4h#b7!Fig`H@cAx<BA_epp<!d+?ZqCZ4ViElI6gOZx^@3fkd<P@3y$mZ7vV$j=Tgj9}<Q3UAFl_rQf*
7fcLxuYCA~WpH~5-?|M_6eP~+5>ZX-mi@8o%p9t)2qqP>#kS_3JJzQ$!~g}4HhV?tWi<eVKf*cc=qWVc31Hj5;T9l${b=_fmUTQ)h`b<$Wl5n@1KyV<@GUV=3n9>qJI*BSI2ON{uU?~s|1hK>6?6RZJ*3$c(9{t!
F}+?s;!DG=UuC`&fGS2GmM>ab$~CUFmc%Q;eqTc<GRCu41kDY)b+8mV!-fU%`%@`5o7t1UEL)(KQ|+eR5{^{h%XR`O@gZx<-7~CwR{;5odno8tqaLI>kbR3o`ojq~h>60WBoTSKtov@Y7}e&QSk5u4ZX)buvFkaG
1Br5A2XJHEv*B$gvd{fP7jISRxmcc(AEHm`UG0Z6)YqcOH*3twIoTLc|F*A)F9u?#b2ZgIfQ3lYhlin#IjbF;<}Q#KQ~8cLbFf~_8G%MFeMPqRw@NdroergJ(Acr@6QTm?6%E{ASTz6Ay3p_vdX}DG;c5@$77fi~
H&tIvtuY;Rk<jsvPEzW979CY}sHe~fNrSEoP3mxWYYYZZ;n+OQRFuCi<x1sd0%&DO+U7;rpPT?Xi_c7hG`H@g4O^*;Fa|5PnqhieTtWyTV)9(YoI+vHq5zC%MwX-7C1Ca~DCiC>`PK>p5Dh-iAqGp`Yp%xh$F;xk
Zc>`lL>dnaU^K8On)${n<tcIot>z)-zsg&>r*rdsD>WpFcLeQk1m0n#vw~V8qN;+9iTk*3)0t#~Vq|Qv-owlPEi34gvHe{ybg+7$1NR6d8F2%XsMj1z{5BYswJHgyrE;(o+XFb~eh!+#9~=Q}6d9Uud{EzN-iazo
M-^IYC*~<Ht6=5Tx-Uwk<~gu6BIO+_HdQyVA)^vbXOF1@*XbNbTDiLnWAP0n_^&E->N==4W_Wo;w?{NDQ2hFQyUxN~$P_O~(fuDMm86wY_${#U%{<e*scQ3o{B;=C^aJ^1utMx;Juu&>9JloMYfh%-!8boZ09nb_
0y;uLi9tL+c@(#&T0|cAAiozto(|R`JMC$roYW$@$B`yEB8Q8M&!Bt&E#F6k133SOVaOKZ0CW;ve-d0F!GRU3pN)1vpX%QIejdpuNiv@@%PPI8U)q0JA+pOWr}o2fU8_Tel=tUa*Q8IR;+|=W!;6VUJw|=cBB4>G
PBz%0!{e~G9IyjK{xv^=e4^gn7F8||<(H!xKXdUwiN(?|YSvopj2;}hBrA>sqIgQLM(J@aP0bq$P&1q-Ry#4?hUR5gYYW~Ej;V^^955W0Cg($KL?GyH9AgEJGSjHMN1nLCh%4lT-xYMeOO(`$Bt;={Ly}_O8hu-C
Ut@62vyI2Ajyl<xo?6!wI&r8yiQ#0m5}m}L2T=vL#Csg_tbZ`Vd1KHKEy=)n9J?<<_b#;$>5SmhlVV6$Yf<cyJv?Q;YajYMz|CH38W!%!h0`+^P>)bCRD1pDA*+huDaO8^LVMDctoPgb&U`}iL&+7oN;x@9n>~4l
>-N&$$hs1su5O(JOdW}X=2b0cIe9YLR>(_aZzGFmXtKv%l6Wq@S*_!kW`S~8IPu|7gkx?8n8rd32^K<TI`h%SNfz_BLGCKQVmVQ>{_hxR&|{_=*^uRXuH>ia`bJE+>u=g5O^aKFP$AZjF?PJtyUGLC&zuW+>Lqj5
xLDoI@Y=Gg95b=E$=rKk3tZii(WGdFbt0in(b1Q)p^_n<3*%>F;9=)RZ48?pY*i&rr=^%?I|$;H@I4OdYUBQrs^b%#(}??$`1a;d3<;r$RdiqR0$eJF>Id3sTW)MWBr!wa0U5iFlsv=t8X7dI?P>4<aLCr0^(od8
`qT~zzI6>vIJ6Zqk1)rfpaz#}7t}MPh2J|jXoLI1Bb$b>$@(IbR1Zn}3dd$PmwoTBHiMNRg`BXiC!>h}ZNlb(m)yYEv-Z(`q!BiytcXWz(L{=&$8lB<#o|c<b`jDxnHHhZ;Q)5*L>`U&>U95DP{52+);jzF?I0ly
c;W6!Kdh4dIvP<HEm-I)v9|e$;DZTE_a1?|m`dq)82lYtg=y#p`uJ(y<6dxWsz-^hDt+Q`*YZCPqj4#t#K_Xup@a_r54vGN8IY=E$Yn>*y1nMZT**Y>Ww~wZKG)n(=5X6?g++nhj?+?K2>qCI3RgO?qAWu~>3vs1
=f)zuri~1fPlW4zSbpAu_Xl%?I~wb2(s_}qH`HU*uf7vz^fbxPIfiB&>U{&7BrXlVt>_XqX?N$1as@ucS>`)<InVhUE#XwJCzsn>e)IA-08NJJlmjL?$TG(FdM1N=oL2B2wT{t-93W1|Yaovyoy&Bo@$W$T5UtJF
1yONSqdU{;yAFz|$ReQ>RFRdQQ&5oE$s-A#eetC}!Jk8HWCSOu>_mQB9NRT>a*}5RGz^{plX}S<BH?KUd>yF7Ce?O?`9W>uP8Pou!33YV>B?jZwHdWq&5U&J{rIo_f+l)8P|{70!3DANLaZUcVrs$BZ`!}Taq@9E
2z3ye$JU<C-jYd*h*diq<NaX;`4BCJ08U~fwM?Cj7}QKnbfNGdR(045DpQre1Z7K@sSE_e*ZWF3{8cHZo~Vzj#h?hUzG2g%0zw0b3-kM9uZC|RGc2lKG0{zy`LP@Jo;1gq4yq9X_Z@R%c10Q)FlWlVySz56kWb2u
)l$iZE;Qj~VJy&4QT4KM<F1Hd6*{YUQFHDH7RxYiyNP3BzVh)ppRi^B0f3c;FwL}oRPZ~6j*xZe%OaNAa$0>Hh)j7^qw^X}h189-dT9~|X+ZYYLe-4Q{(&~+(Xb0A=UWwDbT)u*2XbJN|1b|Cv+l^s;i%_e<y_9m
hPM{9;GBv2p*ktZ2r5^0+L=7+4V!NL5Q5=v<?oTj8B&9)y##$<*A|WdDzEHs40<0+h+hXI7<^8@;-x<6Z>x~txbm9d<G0sl9LYblZQe$joE_pG#j|61Dkj~pFbEoC^u&-_1T#+6CojFan?M+(l>!q`*?DWuor@K;
k!8^uR>PnUQPbVBmDxARNIu;;5&;}1Po#!uz)BTlIkJ?x_K`Mfmt0<dqz|h;Wip4mje~-uYs(ueowJPGEZ%_MA~TbH_LCF%B0<wbrkFr5`eBVZRv-va83L)Xpkz{ko>mBNH4CVhw<3$N#mCsaxqwLwoOR?Qw?1wV
ju$WaS93jp>*n6ZEu>=KT3j0-I9Wr)gj-o$g>rih>QWtbU0|^yaFwSny_hWF(E?P5cffGFF+!et7vPO{h-ko9JIBQ9jqHTMjKzmlV5L|jBTD;4U6z_*!?0^3Q*L^O5n6N4B<=EcMWtS$Ue$YJi??xSofyuhOgXU5
)WoPC48&cd_?g>pph*PGR_E$F2euVhY*$6yYk%YCEA-dMj*z~r*cqF5!=Yu7wWAWvok%SL7<i`<p`kVYnsGi=tsLcOvh5l;08X5>P#|2)I+z|T29U5#zC2h%s*n;Y@j~ifSuP~+J2jcc(*l_71Vv7ll<$vfyf%&)
>ph^xC$k$TyqUypUuL{;H969>uz}t!^zmMkG5|t~G`|g$L%t2{ig5~cy>f;;f;N*ykWYH;(Mg$t0|x6_V72`h(0U_(VfE1RznH}0(%{xV%5<mRTyd@~2=f0b_r1top}x6Oz9B-!12!F%LwdSr%hw?Va?@;JYRm+2
D{*yPHjyR+>9&OUAvN<5BCxR$H=9uh2g>Y_Ej+S>i?Zv+N|S8za!#D|;GM@dlGpyJ?1{Fue*f2YbvZ`&$iV<D=F@Jwn~m=Lq*Dq?5f24J8<|N;F?{(Pw4=*We|Fi;t`KrA`NIm@UNi&t8dP~5u*ygUmC>gupUgoo
Mx>-jQgmMO6DWAXn9Z`<&eEg`K%}|udCP%=C3v(n`P`>8Bh%1(z_IfPzIP_dj>rjIp@M*uC{5i<L&MwhBTm;685wy|!1$RiNt8v?rkt_D`>Mu7`Q5Gj?t%C2+IcD;a`v+D$2s{^<nRu7vr|hgfHDg!ds}h=d``^5
E!hg?SmBaVF7F|fX#wThJ1K&P^Qn?IxY~6jo{+Obhk|uQjX5)%Kf6)llXPv<02i<}NBjY6x!7#H@8pMC1C((^?#Yy;TtW9ojrz|ups!dF*lc7g->*;!$94;1EHj~oJg8aq{gCSl(E*v;+=?m5A?}%ZA6XkH;<|M$
oz{RZWDzJN{C?JiYRA=h+16xeFq;NGm_gyYi+_ARLBTWwsZXXBCVAezt1>50Hx%@PTcmi(mCVkBkNNWRVajSk(xBP4^hJkYlM7!d7j?!MJzZ1>jcz55s%3>MX~en6_m#MvPVs7B=!lD?W#sm4-fXG~bg}N4@4ET#
R2W-O>C<-kf+kw_(<U=~a~0!8Q^(3Uys`Q})DkqfObEjZ()2IJT;~FZ&R{RGUpY)$+LUqyjB^i+Y<XeJfBKG1+qF#eTE1d%-&`pvGknVTa~?yOj$s=LdiE;g2I4Wc;V&!J?yV7p84<0>*%DoRab^SPF2FAP;~v%_
K~~wBFi92tjmL}BUWT3<)4+3@HZCgp=(WGIQiA6wd=6hb_-G&Zs@S$Qfi;ZhEsg)>pdn`6KOHP!LLM?jOb)fA*TgsBx_%>Or$1Hz^A}S>HT^=jg@7Ys!*x`+kzTP#Jg9%pTwWBRO+*7$(|`V*-w5&nuvvscW#>B|
e}-_$p$}wM!F{0PxW1%Ae6H1|_eRB`CS2zmgi5vnVo5B(AFPu_@KhzQ(;7Q1DQg-K>@|f^Zj8qD_5)UR|9P1l=AY*{Cn4HWG0s6hcUK-^-HT-f6p6?(+bYgbp&{Q9NDVk=y4P*vGm)+z%3~p;Jy8f_7r4BpOoKO8
^yRUJ{=e&@1N@!*pXj3PUoWRsg{>yPn~jNT@ZFDNdmIJQzO{7TT04xUeJ@en14+Xo^zU;ps8yHYHu2ew4I<+@ku4}=UT4<+F{E9(T~cwbICM7PKGd^s!$(&y43+SQOWiG)hYU#~GsVOzjoWsyS<Q(pkvsQmyvV&l
Vv;%Wu}aQ17j(*5Wfb+u$nSSdm}?bNTNQplc!8k?dxQW{d(P>Jxf7KaVy{FDwXF{Jagw!7a;)bHNycXD<k9;!m<6p6$ngkq73jE6_+{*c@{3l$32Y)2C`lvFL%rR{II*hrIqGL6dSr<MB=?}jE6qEgQ>LiUR=ytK
48{lMd;XgoOx4M}Gz+qj(pZVEs+}gh1XYK8fDwJy^Y$i3$b#$~jUug(%*=o~*DsJztU_UR5Ll33wSY~k<%E_Dv=4M0TbSlX6ZbGla5L{F51;3{<d*{c#oSlqpB}Vq`1M^K77Y0>*X#aKXbu9fRtFxYgg~D1sT`5>
n_x~a5=dZ<W9CkhyE6`<b(muBmF^fyy15`kg&J%kSo(+PMui)NSn??J;4&hV2tzm%;5t7|(CmQK6v@I7a+3>GazUXH=lqC9#7_l5L4uRLx`+~v8x)U$#`rPoXIFYO*6=_C#0+`V{7k3Qi#cXEohA|w-?vAsC-u_r
M4)_Rbh+E0JXHi+PrkD1IXR;pHKic*sx0poZJ?(X$kLEY_d!kUJaWrnxigNx%SCCwKLA+LJUF+OXM*z>>1rcP{=V`Wr3_4eH_S=)mtcAx+q6T^MB#7Ru-$p<Sr9Q_jL}QJ_~K%rEuY&XvPj_<tyP;58zJPWRfD9K
G&q8>^zblMOAT%&=^<YrrxZ3A1DXh7t}8S$I?~&RU8ET`tg`7Qc}X?KXLWhW+!C2fDja4G#u9~KQtotM_t`KmNe;gI$}nbMOBM`Ue0>S>G-4c242tg(a~Y`66L8<Zo#%PN?RRq;oI!E&Gu0w>$(oPidPrLs3+y7B
^la=+XEJ%Mb&U`E^^k_xJc<xm9+MB4ud1uLnf@=9q5uu^w+CkX79x~<2N4trBJfkK_>w;@Q>I1b_nWo6w`ru}5}T_cC%l6WT%i+IZ(z|uJ{|KqO*F#HYEZ(e9i>7er2{6jk4?vgfVdt+^Wfrw^+kR2=5>^tE*KtH
A6MeoJgzpdoflrfez+sYOR8^gjB|$LL4RIcT-a~yan9k697FIDzpLkxe4KnS929MGet*8O<`bR!sEOmZRQTVxrwJ1u3x=U?D^s@B+!f7`&d=Wr^R%hLjYs*bg=@U$n_lG}V(+8{CL;K@<-<iXW_`F0;BmEc30U>V
+MkWMW5(!efxKBSo~4djWUHOPP&n3>2JXXH=_qBVC>opL7qE?3|B%dgf2F%5Y-lffRZ)pS?qu>Z3oe*hzpYTyTQt)INRSf-r3_)^J``ER$gsa6%`)Q1S=OL%P{7V4K&p;IX}QDd^^K$db)y`feTnrcX|A*YUr&(p
4D;XC=l_n48s__-`k(R6hFHkHRR6OtDk*+c{md)T-yVW0H!{S@HRNL>4}KSA>*t_xz{qj4CW66)4Q&`@pRJgX03QSRnnN~uyj$*Wc;rUNfFSQ^U5+uY<N8NborJ62qaV?oWWBizTV6nkZp~ZZ1lWWSO1Z}jy8C*G
UA*Q|D`o?4@ompJk07Zk7=H));=sR(scoPfe!BXHiTOK_>;Q_vb@WWo&%Oj!3P4os;6Qg|HtudpaQCT*WeuJS3poemj6IDADI0q{q)QU&k11`rS+!i9e$W4ISg9M^y}fotao~;THZ$J7X6Gu?##45V=7|MWSFdCC
uszJ@fh$+mcS=(y{J7}TBnS*uF<W>&HR~HRxiJc_&-A4?JFEm=2~+Nd!PRJV5>efWR#R&K5DHv(nr-*uf5FA8C8Y(E)M2M3wFYz>xmraTT8VeO6m|vm^FcBMyNg5_^K8m<Nnn^pw1WO%4Gz5FmZP`V{^mlBY=@HX
A}am@EyHR)ed-nc@h-vDy?cBfpmym9Vf3wjALJdm%TgQh*G>%~pa4-bAlInFxOue9q-6r`uDa6Y-bX>dVX!XoWRG-zMn(=j{9Qz^X*<@zXWOB~)qFDf=;EY6;c|5!X*WLqbYnu|CEyK9R%xeoBZa_U9O7KZUvRR3
!`h(GEGb`$rTJBHS)mzte5`-2GDgEgIS3X2{BEx|iAS}JfR=IG)T+*MP3*y&m@QY+khJ3?G?ewQmp6lnc3Iw~QoE_i^<5FUb<vP|1S@a*n=>RLUBy3_H<b{Z(zezk$w+_WiAJF|e2l@OXRdvgi)^ZcN2$cYEI{;7
qE7Vv(k}l1gB5+`l8qIM^}s&u&}AM+U(hgX1Xq&^i+*4gb!?>pI}+9lu81*tN;B>z-!gBQH3A{FENTcff@Da3xNjX7i#Y&R+x~;kw#li@00_lg>TYF<6acM>n&pvpT9XdP0MK;T^)u5^+VZeqk*a~PY*G?|dqA+a
amjulQ-EN1-$1W>BXKFBQ7swgfVT3;L9D&?8%eEB!v09dfu^BziokRqDU@Opb~QZ6ts9}Cgq2b?iVBouvO`N<KJF@Meq$D3Ec;kgAT>M*yh0(HUSm%q^~-%SD<B?mgJ(tUm*9jv1Yu?K$@~S2f-gk+adAjlWV|ra
Pq!-uKCb`!Q@tyuaf7?2`Uoui6t(I%|IrF_Z{R{=<g}C(UEMh~xx~pX7=U20N6v#epz4_i!w}s?G=y6$f|dD!XevU~uNygQTS6QtF^yjtfqgcOnBUH7^8;W#w)xI>(j{!U?z)-s-q_OTY-%6kETKLPmp#0_+k-E=
tqRKUVVX++h}=3DKp0l&MI7k7<yvfjC%SJW?wnPsJ|SvgyuRsNg#`jmT*!$kn=E68Gjt8z!>hxGC5G(+%f+<f5d{@lOTw<k7wI)j(T^BNP$&r8G|Mvv9Y5p2heja#d;jHMy}|23CUunY<;kn|rh^td8HcKQ;T*dP
kbb<6{3z-7hYCk{$cz&IkF&-;!Ug9Owc#J=@iGf{TxXGSys$5SkOadZ7fl*%tj1$kDI5RFYy-x14v;WVq)y<Mu<~eHu9_M0xYf(pVs=RJd;X7JW+!u|-E77_518lV;`z;VK;AYL9g}MU0u!zfSgo20)f|qXTX=33
$jB7<bUnX^j=gs-`xguZMj#=4yQABTD1A1G@|1}X5?6!F5+bA)h(Omrq)*c=f31lDg3~B{SKuqiS#)p)Kk+RY_BOx>=z_K>Ca^h&J$!){b=;m9RQ?YEv)3Li7YCUGZ}*NmTT_AS-#Uc{#^C33%B^ZVA=oF{yEh^6
;nr9oKS_(M+XSSq#O%UKnEu~hYDg>%WJksP2UGqM3twhW7g=;#nlM6}B)VE&0n+0)O&H;6wO~<A12Uy@%3g&%L<MKRanL3b$^0$KF&9{r{x=%1YDSt|!Y=yCy6+9_D{V!RPYv^`qn1u^f|T`|=8NIstC1rHc;F+}
>hp$8Wc+Q#YzWoVB!qLe!Hit@_QvC|RzcWqS(kTOO20&i)g<Cz<H5GwbDg4W(YOJtU`tLk6+z1ftsbU$>T3otC8yp(JS<EzS7>^SiL%>xIB>MURrH^SvrP4i2=`(mwHNl1tC|elKb5g-N64;FWgX^O%5V@;+Fo?<
E6(w4a#)*7$x>l=8IKi)AJBLbW-m$F!}L*XlP@^E!u1z9kS1C_<|Kfv_Wh^jIQHdn=l8Bpul%8W4)F@Qt>#R(3)xq1i7w5HUOH0IqgJ-WH;749e;SxMwAJsMh!_=UX?Qw)&Mv(<M-8i~dtfl<%kaM>zemfQAnE}_
dm`<pqL@&J20&=la!^tp;tKg(YsL^?{b2vdZ`aK7tkPp-g2crH<{*4OxYP%zMtjHN57(7&`X#{{i4}LO)_+~G5~XIWJmKS1+%BWX2EF-ZBKvyL+gPUxA-qNg4fF1ukh#YXXbdU&>Am2o`FS>l07~sjU%{k0zjM$W
L$J9glFl9QN`KvI<z8HhT?}<y%=x@hOy-(<ngxz#)a-rZ5*zB{bkr1U4czq2B|s(~p1htfQyNo4=S{?V!NaN@9LQL2fr~3RSa`zEX=S<if6UJZ&K#7VrEd`QpW3&QOsdqF;YA_jlTjoab?_@!R$l}s8^!mZQNVga
6)5q7Y4Cz==269tG0YE2An9R1$r9POCUKH0Cs^r}xAFMgfFI;3RMSHLL&Fe@YZn>#c_5=)L}=V349IM0%+!I3f~n}F-aJItM4iQ<gm7DU?k&u03<iCs=k+(xl8Xb(Q0k(6lX)!>sO^RRaixWMKNsn5{T2y2DZx5C
AtX`^(m0^1*+aCiISAzb3^ymSj2ttm>+{ijpTkJSXa|(Vq`LElX!PEUd-FJdR{iQp=(@6ZnhgyMq%o>f5tl|g1BxlbN$!+Gge${UcR3|?zjlcERR<VivEb+f3mGZ#G4+Wu<H|~-U2-7wg95V4!GF0uq?(A&UijC2
QP%22Y{m!@+#eX9Ls*PT?8~|Ow=w|+=CO&c=NkG_>A}wu7nRaS$gB@U4VVr|BOS2CVf9V}B|&>0Y+jxA+3zpW$v1PxOY-vD<T0Y9t;CXMM@i5--jDWOgSGUjX6tGbf0k`PT^=F$Dw$Q+Y;;V6PCa8l5U09UpE0yJ
{KwLL(w4*=lmTqZ`Q}~El3W1Wn!H@EYTbo`sD@ObpG|Vn25$DAr*PBRDIcbA_)I7A&;-rTnVHyJyy#83;+$^j;SRW}3N1-$?d@-c4J=QbCB6M1Z6#tElkTc^BRG1r@*#qTe$Bq4uil-~>Mz9eoY3UbFTzm4(cbaz
jLSk2%E%3!C_edQ%e=ZPTnxbBPD^O}-5uC36UIMZQ$zCykwFUF!xPfPKYpwcPLr`3NtiZ5_^Svacb@paVp7>2P7jH0G+oTpC(7V<&<qMzucjF+l>7@m$&yOx-4N$o*n^}d0_(9D6i9bF*-U&;YW`ZAV4{Cx<upv+
hxfl;5L^s*@jEtb2a2ba@g&GSn|yK$^JJ0jjMZ=7jEo@rJKHP@ltrbAje1L;n&}4x5%n1e>yFrSCB?x9wb4|*V{t<IIVV9dR_g)UZ8p;;j&gnuEV(QVk0{Su!u3tkw#q9#=tI8)<O^U2Ls}yb;0aFw6;B&AwCMlE
q6>)(3abH7U5x2e%$3J;f>7$pp&{XHis%abe#`sg@*?Lseli_2pw*bqnSguLn)@LIgRilwppxFc3C1s?GI?-8C-a>+KcO@#X!62Zjb^K*K&!wCV;g;e3j@lh-j{m&5p1i_c;})a2?AHrNUNOz+S}4cTuH03`B7o9
Q4^b!fh-@CCw){m8(_?R1%V5h%^jYC&noaYq1vz$A-I8`uUX9{qf#2u5}PTCG_mq_Qlc`?9xB#i1)+s=2KC%fG_akFcEn{ZKo~P*A04Q{@`--p2&R2ZyrJbW^p)O_rmLYzp0Ofs+MChzu@tDb4^Qxx7(HJ0RW)!Q
UbUmQS4Uh2RI$HNoKKX{y9iCuoCQ~p&(O4qfb=s>3kSbQ;=VbUMbBd<GvWF;Y2t<1A>9sl<S->C;(iu<KW&{qSL6#z4-=DR%s)NQ-E6&HZ+cyA?C}D<Rp*!wk#&sm7w0lh1jHL`ZQbFThVnlYxxBJFhrEpJFC|gS
HkNCC^B>)v{28G8^65%`Bvl!0nbf1jP-HCJP24*MeM*4EZamW#fbiUb?pdU9AwjEc+<f=JjksE*NP}?9^e&Pe^LrBWhIio#zU^l|y*W9t6<E^~XNV052+FH_cKgmlS2bQ=1x+dAmtctrWUF##c7Id!p=bKH+@3@~
+BHMS%G~m%3#MZREOx;X6w)!mQN19;QwAtpwNqyr412Db46V)tRfn?dY*0%p4A~Qo)=;z@Ik5X300w)0s|F{`+jFHdTDr1$tvStKm;p)ks9XtRhOpwxPEb7)t!R345etT`!m!ChZ2iS}?(^7PZDb;2!s(EOEEf^8
{OFSF^i({Pg4OaM-*_(h{^a;0XFYw$^!fh<h(NByIleCZFiwabx|NegTzkCPM5-9_NTZD`k3U$Zf9L$3T3@!R*zR$D0d)#ooWQEoC4l;jt(Z5_OB90TKEt|EDiw!rDD{XttSK62Qfy$)c%TiFKsEuJJ+gv!O0?il
m_3H>n9MJ_0%SgNY8H=ZNT-cK&Y~G_udflnVY~N5-qQegU$C%=_OavYuJ}@0;HcJGn^aWOxLtYSO?&zNd6Cs<!S^>}$~kI$SAO3l0fZp?%Y=cfGMFc{-CJ*SnR4l<CA{AYClnC3+W6V0*T+KS<@n28tj=gkKZ^_b
Sa*yO(uGFu;{tWyW>`@`^5)PK(vcDZm$|DxHA_szyNRjA1Pu`WXVx`qr_KEup1Y+I>*!8{I5M8rK>U_<^w<*feyLjK?(Vn>b=pRN6q#g(?M|}w%W@ptEY`+6FBQi9qMKBNs^|EDzXLkG*x|j#qVAEjT5`q1W3lqu
8uac%VGS_N#`J!ri<*q?!K7Hh1Y9Wn8h0Gp%z-0ZE2FXNsFv0Ug`-vdi7{z!)bJ{)2Q7dNX3-&Or5P$rvLtK+L;<Lq&f3h8dK*csg8%`Zq8C@lilB(FOjta|@UW@#TpIJ|D3=I@{8}Q&4|q_S8GRYVM9{jP+&2;=
GaVFl1}0nEMMS`sK!W`LL?mdjkZd@KF4)1@MZqU|ogpNld^qN`eL^LtjerfZT+qZPEe1kG2>+@$0=%O7oiJT78WCEqB4|A)Cw4D*mYz7#+q!+$%o^mu&kAPp*#4&v_)^pZX@RC>lg_M~UI;JKsW8}8eSAXju%zR-
-Jd+B+81@%H4!Ih!mU>d*HzNiL`R~CJUtHNZ4Prdc6S+}cl3?W;0i6WA}c*-5WEly11!AOwZgNlB|E$kGS}bpWZPj~j!lrsQD}yrvrswzml}ZGCbR*NTPZa#?GcT*5Dag)4s)?DSq~bP{TXM?5H4feAMY1gu^~Uu
Jqy3JbqcV<n>94FAa=ts&VZ7oGDY#LWsxu;PgERipZJ$YdDkf3Z-P}zI}aj^3P5VS8_EttiOKGRFi_2A_O0+QE<tmV3?rke{oZvvQN9gw#Us5!Q?9&7i>_86?DlvnSg--Yuqfc$<Ym}}KDUN9*g+Q|Z#Az%C-?;C
TE-q>WqQ-$p{F7nD{KFcTDSL7R$~`-t-P_Pzl|Yr-jT<6*y>@4OYo<8O<0N{3MSC8Yw4;6zvBA&ME-$F3HY^2wYJ7h<t@?~+tSrB*ZiI_p{Q~%*N1v#N2e~g;~~ucqM*0aD?W9Yj|!Y}P&$9y2AK}^1Hz1e_Z&<-
M&U_Nqzbe7WKXoG)}VxGb0k)k*1o`TygyBrw~4vYz)Cs-&}*QE7Xt7l6z%A?A#O#EkEP;(`b%ZPR>GWh;ALRSP5pYCwlNEcSCX0D<YLJ^P=L$HAB9kHK%2_l5|n;eIvS=6yO1!lfwBAx<nrpN`M;-&7V9x!YG|mB
!2}x-0lGg`H@wr236|1kDz%lzZ}qLvTM0*_J7=*2ZOaMC6BV~NUiW3tl35MRu6>{aGTvO4@bIVX&yFIb{#vkM>8c}J-t)Q;S1cklo%aG*zX5=n-iJ)rOu&$+GTCjkquCSj8j|SkApg9!cEZ(Exl1)z%1r0B>$APJ
<;5{C5PAg#xr`)DL;aXb;wX+*@6VN~6|;|Hg25oXNk2jB;PJfM;lXof_t+{g`UNQ`Q`=;U$gcF7>LM|owCe$n%RY;qtL+T5b&XJi*-I@F8zw$4>Nj9P>^(q4XG%s@G5WEUr!KxQUn3aRf;`C<wExkk&G_EtmW|=M
`kQQt+(X4RJD%}0si;@#8$7(!RQs18We6rbi?h>V(HWyVD>pUrqo}&22Kgi^=2wX(<y`!SfADxcxCu!)3A}Uv9kMe=b7%rV1=)Pze7TKKX}X;$h0WF3<K2<SWc~<nuxY}`)WF{lJk?~~;_B4uWosHU_$Bt5n{t8n
SykQYt!Zq*U1K`q$og~Ne4w{K4gfJI*t*LAsDD7vx$nin4HYRV6ErfYVyx8(@27JSce+{qqPR3UE&N$CF4+)NjSPm_@iAG)I$Ud&XW-|6Tv7P=5lCgpdE*&5;#3F0nXu_H@9K<l1gD5;-GgbU5C5#PjK(|NT5<mL
K5Q@PE&ju_?Z(w*Ij>ASKqG^)uTxP+uz3W^D{p;C<QOpqKc(K&Pn=24!%CxC;W{4z^lO|OTJ=RFkM5N+aVLEA^X#jsns^~627xXH#0xk@fJ||Bj()$<^XLp}q5t)XV~jGtim6SoXLU&W`V6i;g2+AOz$o^ez;jdY
cWt<R$_uJTY9F=spY-AF2vR!>%%E#^@a{ulb(1aQrbZ_5&a1wSg^n=3*W21Q__KN8bwVtu30_H}VV+~Xli_;BU9*6Qw|FKac;ugBV9Hx@V3Ar0og%#EQz8r1%@P_AW<R~>+l>CM^r$H(VXv<qNWMSq8*Yx)f&5xh
+hO8^PxxZOGMP%O-gS4tfZ)2puW;xe6HNuOpq#kv6|#8|ZIUfmAKa!vY9965y7;9lAi2+i`$@En;jjIF7Rt$#H49Ye1m&E{F^D<vv`raGWJDNfNk{8%yUF1vc^<n-!8<=^)5i~MaPtp;9^xPQ8*b!um<~JzSp@No
(LvLYPQzWdR2;Iv+Z{GJ$eVOBQ*VQLQflg268nqzI~VWCj7_Ttcw68O9OrNhfZg7WWB=>Akc|7$Ntf$p%qOuNZch14A#eYh5~uyXL@l9JMtVtjTAr<&-vdNcQZ>*=(dtv0B(|m^ctZN7;x1Lc5hZm~>k&5fDEnPt
N)Pb1D>b|d^$lS9+L`qOjBc`9M!j4JfuFQb-Wlkdc~j=@^PeadS%g(!1Y~WYBt5zhTx*JPFXeo8Da5pkMFq{z8MrpRSo$e|CQD>_=OGXHGR`_{%ld$%tNknb=&hM<S`BuVHMuZC+w;d<W*ZoxHSog5J5`37^uk|p
B!-vcd1s6;`ll)fpoJDAkdw_iGzNOTOeA8M<YL(oXj7i&7WvN|#x$U30}f|vm8;2qM!TE72VYt))wLnE4JQmN@+4yOL&FNSd(T0_eP6ac*vQ60@)a^5L}MfayARZiOwB*gc2Us(%7bQx^ooM%gY8mFo}_Ldnf_Sd
mVCH2UHH@RyvY*#SWZ(faKN9vj2%~S_dJRQ0<jMHls&jlygc^q4b-wmKVE2R-ByzUw2D)T-%j2Tp_1*t+OgMyF6Sin30+~(-^?TWjud)(#TWODU!gyc$|`F@DKqfcN;EQ-I6`I5Byb2Po8go;E<oz;Y9?!(PdJzv
(B3%K3R|n#J#YkB&-711wFpJiNZhd-8qGYPRB>aRTXRgl<&ROPVbo1_RrL3t6Cx?FJK@G<ZhC1`45?+%ox3ryS%3$dE9%uu9ZDL=2CA{7{z%vP=72ccV-|m&2)y7%F57XRo4Iu-T&SW1O(?wCQ6BQ<)5U?xHuWuI
YH-yL*tG4S7F2H`;|mh<v&c#?bm!)7KIw_Y3R7?*Joz4+rH1s5Yg^45HB)2BZ=7w#JCNuNCy(f%RW*iRe}RzbJAv45@s`f5S70w292Fg7arjGVf`}<l?^`>p(yov}0Icw)F~Rs{yg&Xmi`h3k>@>?5DBin-%(j!j
S9DA8wb$)v*~|eD;PipJrMMQfb!Po0DX|qgKFxLfPyU-KiY4x4I3q7&tRsJt^^OZcz&S<Cp4~kX;F-ulT>8sq0H{wajaClxGy3&>l>>WiK(crIOK=sP_p%{}6Y@P$Z`UqI$BZmUDbW6yix<&YJT2aDT#~RFP?xP}
A=+iJigMFCc~F0xUY)dx_(HcS{FApq*}F0gcy4kXK0MCzOg5oy*-oo3<OJ?m&$=YXsT%&rzGb%)MrTyL$R^f%gYUDy^=LSM{-t$&@}A}XEx)!?=EC=$11iB%-IW$xJnxIGo~Lp~I}#(XEDoKYju)-)z(5^97G6kR
2SIBWd0JVJ1j`^lTGQtW{{E{%h5|3_CDZWX_}}#9hh!4YjmwjHiu2C!GIBD^==H!HBnkg)gm{<aCkF*|dAwzuK;O1x-+k<RNxAboJj@r5lg&^g^^6n^p9+k>GuG896F4vERXuCS_l0FFx^c%D?NKn2!$e!*`zeMB
h3|6Jf;D#d|BV*aRvos+8b7Kl!u~^Z5OiSK7$~8hn!0Q~i~CYZ-``(@+OTZ;Vxr`W<`}kQeYe}6quO?3=1Y{s6-$S}WTgr%sK}v0K`K?#O!L^u6MacyWs#~m7xLKT7_P>jQc`WE*YB>{0+mSqWD41Yj5sdTkw;@-
%H>5G8E<=P)91<I_|y2N@bmnRDOt<H1xF;nDP#nM;9M%GB=6D<SawL-8iH$MWk;Bz%jsK6WCqQX)rmM`aP>7F_>&kZdRMgS0%A<c`T1W|+@2>WH$s!q7f6%h#xkcBU2JbCz9l|y0}gZmd<@J`S2k|Z&`<G3=Ap2{
HY!(qbp@EzWZLu+F03ahMtX3_@XjgLK&gE-$9OlZ5_0~@bg9}X_RM7KjQxbDw9^<$r~kx-dL;ufp*5gUI?qvrH{e^`$km!#N7(TPDVoMGN(%Nteavz;Kx(zhpPy3@D1gc507(bAumODoAft^5{vHt#yuqPW2Ds1b
|J>$-I5j=gWULvDx@?$2?G4MXl<mwew_r@|^7&8J7Di|6_Wa=7Ipps^L3)j^HPJPt8<bx!O`#Z2rm9U*!Sdosg<ovfPmfOEmX)liaHVdC?Wr6jj(55Ka!+H0)_2>Iu;J<lH^~!Axm4r(=sNFc*65dHz~^)>wLp_7
A8GV;1@sn->gss0f3*ET4Hpvw#KMaC?Rq?M+gdeuUz)~SnCuEc1dh~s39IcS>hKIS+7`7L59?BNL!x)FZDn)=lYl;pv5Qrmb2beXVoQSuPM=+OP?OXUG2EQ^=z@ec0qT6k|5`kEYH!D6Q1#IwP;uqf3nOG8*5L#I
P~&jf@zej|9vOuK!ew>C)?!dg076du%MHpFznra7*U`gF=XJ?EY>2_6l7g4#Q43NQCIV1S=Q`c~t`dSy#{s~ojpf`#TpMmmxDAt?%xRJ07k#<`o1454MD**xSa6<csPlX!zWV!iWwdJ$07|08QHI>pnZX1&zS)+)
W>P;2^*5DXo{7T3b9w6>90H<mcC-PqUfK_Q?MI9+ML`H%u_&_qjoRnFh8h)L)<0O~G}=y<4J@`$xlzT}60XM{w0rLmm{NS!K!2T4vpd}|uNMjJ0r&;M(!7%EAoPWuw_h%{Zr^!X%tu}&k_%X3^(GyVX2jg!eYOY=
L1pz~95TS^Xxi3Q45H4l0l{p$p?WY+WQ_QJ`|b{jD1Mus{CdyHfWd|N!bcEZrVO19!IbWC$}jCKGWq%r3Y3F7oJ%iatc==jK-|g`adM3Nfd|GNb}+oM$iOSlD|w!q-qHx0DO`_86}kj!5x2sVXpN>OI)(foWRlNq
BNyTE&-bRrm&<*5Ly?Szub!4}a0E6`|Ggn`i~NwlAG&O6Ev63I&z-8Q<Z}L^%NT>6=#~5nIDnUcB&n$fct`@G3=#Q<8e1b-jjuvp8=rF0Vi{?|V}B9QBqVA)^=0r@SX|OtBc2IN(s@n(|7j`RTy{U0T2uW&7DqwE
x=%V8antl}@bRRifxagAnSX2Zx;zckHFKPaoaqLK^gUy{tf9%N30Su&-N%(EczPdmA5`ipjnKjvd6Vb16o!zkiu{<H4JI5*E6#Pw@`X;5QF-BtUA)tNhQ9+z55v<tPxqP05dM6cT@w=Xsgur=tSxkp^Jxp7AbTZZ
j+qBFtJW6}n@Zf}&k_FBnfvcI6jB=v%ULI#4`U7EPyI^z%1Z9b^U~oVq;G2j{1l><7G&;2c$4MaIO`?nd!32(kY$1rr4@K7NShM@$Qfnfov6)FmulPR(!*vlJtXwX?gMhT;f$j8tYa%#;6vZTKH`WcD}aJY(46mr
>R^ccuLr?EXi^SDiX&ge#p}i!3^(N=ftt1y9QFh<V#FdBtUa;n3X(2Ov1r9;P%HnlyHeSLQj%#@(oRFgyi?5VyGVS>=lo@pf-E!FlBX&}n$EFIV80MVWm_Z(;kl7n9DIPH!h=X?tuttG{kM8*+r?8HvTt>lU8ANw
B|kDqV3DJ;xlNd@GVq*pQ$!-^dm=NH2<7GWd1ZWC9Sn2PheMy!`C}fc0NvM$l8d5PP$1$|@^tCn&3ze`{jkO0D>jH6nHGTsQ{Rix#s9jtT?MNQFt4$S-SX#F85mn&jbG<%X{*y@&Pw(;av!OM1$mAZO=QCz06xKI
Ehze(Vyh)2(H;uY%f>0~)|}OaPRuvd2kwJv96o=y@kZ$u==PKHMib$0ZbArQ!+Vh3UPU{f<eoU4-^yZI0L5ADFFq`J2kRhBvhYR9mERuwbK@FuPEDJjS!X+ld~k(_$*O?s8sCJamJ<$Xxdukvw31f}H`PWK-S8-*
2=y@&E*X$Fmo$hxKEMJ_wc)^4G`tRuM;e<9!?p6d(6}IUzQ6x{JxF_P@_)=9Dp%h>hh$SCE#@^mY_DWS{`zYPz~I*vI^rAf81Z2Z?5GvTDy-{U0no^p;No6V!S<nUQcJ}idS8etM$8CeV)jay6^AwaNl+7F=}>6B
=q_s>K>T%-5(0TyN?;Fb1q1K1k>t9|Ad<1(KS_Hr0&)Ia1g~>Wehjm1@naJ(B5Xyf?2IWt-yh`MFZoLj@)+3PY&}$yJJt8$pQ<7f^>9KBCO{lcicKrll_47GY$-wHQF1=2SHl;~jXY3PevbZ@-kR4QC>NeZwN#o<
#_!-8W8-{`aeMaD%_D#N{i#LNF4o0`MjkN(l!piZL~w;M+8FlqLbZhE_iNeCnH>fph2ASuMpw--ef)?G7Lv4w`0s0H(5k<V#D$xxZ<$u_Jpl4xxjY!u#*=)=ED}do!kYBR`<@YBq(|!vO|gmT8Usb4K8G3s&o*nZ
bmO!FV?W=O_5uDytFE)i$hLE_v=dW8!53{1bXL%xwUv(3|0G+szSEKjRtsJCuNDM)@@YOLuD$M=*r*c^Gq$Kq#pSXXCSD=jRcU*h2Q4I2I3r>i$fa!TGErG;#7<AG-oFy*S3bZqD%M<dpH)M@i-qt=6~z1zI>W1N
x8ctR#i|f~k;hML7FF(cXi%72W7z+8F(VQf>-AyFsqh643Nm}!dotL*v`6ft^GxX2+-GF+;fL<C=vil_f!-|^ZCmf&Ugvj>5!+RBassPNFdU;~GAXDA_y60~wfaWi$*Cr$O!bYDW;?w;qdR6@_(gmHIxuGuZeSu{
ZvtF>t4O!9y!K|u4|J7Gu>nf;g&STTCevckG_G^_1R$X~44c;ryy3^r3^EpW!K|^d;B28-`<Ww;Ns|%p&ZUvf=U5T2cYo(D{OYxWkyh*on=1|&kRsXzE!ok<!s{LRq94wA$_rs9u~~WPV&2xZ(%_lWKPXzQ*~Z{6
7WSg(>usl6DA&=ljmbzllp=t`JVHeTjv2O$F%ivQ*0-<;Hso@g?PZ%6YP&3^`N)Zt5bqqINc)gAO(bc{gqBzvDl=19iU9Y0C+X25d>^Fty^ZiY*GbS?w&P5vC1$>~D>p$YnJvMOrA{mkzn<lxS@X!l=^v(A{4~fb
_pr!E#Q9G2K}84+LSOCT()o4H0T^xyrc6gErUkwSh%q~b%r4h(PcAHuJNX%PAQ7b~OC%HTcvogB%s9z3FcSD2*khbP$3~$wC)gmGYLMyMNq93de1Q6DBy;gnOF;9;jlb51srL_`js$_XAe*v4f<LdfAH6PvH>EoP
K_X5Ds;)cUvdJ87VWly}ObdjZ*A1?(YVxtN5OR6rM=iTQUEUr@lbP%+v-h)AL>WucoRDvyb6`}9nrM@uv!QH$QL%Bd?>8d=V=_f?W;nJm7b&c<l1++kCieIhm`0)Mj&1a}y_pHOX0$xUN9UxL=M~#bgP&>*qac;?
g!HpQiwi`l%)>$0d+I$J($(m}zwZ==is0_8#VZ>nT&Xo4a#2_&PjpxMM04HfKs%mgVKWo@N<EK>21pMtx~$tH%>JW6n5?1zWJnYDIq-AY<GIiw(MSVfMmlj0VZB71C+l<8T{il9z#?AxG}X@nQa~_T7AhBiOqU8I
3Jb#1)8l(xB(JSLlK5gCwrxaxVh%gz@uNNkq7>@UT|O#E0^>dDU{UakdI>HXA0NJ&Ga0M72bu}P#5sXWb|TAcFM>uO4t8M3EK^RVGm%}^U_6W^m%YXT9c!gCga-or8dd+<4j`+v-=fYxGE9amZzx<ofvx$o=WH5n
)jk~%$SBYf2k`J1+73iXgdT_*zs&5v&sMLi64w_RrEYw~-e|b5_|NDvi}Q^XWdm3qi9f%kpxZBAy7X-(PH`JS4e5jpvMS(N9dOF&iZTff*<blt>YKJ_MGDcb5A&$abHcMjJ#i!j<{ckcrrLTwy{L(m)vlALBd+3W
jtGQD1(yBX3t%ZKI@k-i;eFp(F;Yts|70%=wC8N#K@jYXF#ywVAT<ZTJ5XuP#BK2noC6(43;nNT-C$8iM$uVg(>wu!g-Y+n`}(psF_N^>K?ws1Cv;&~K?(vGHxI<l)#|VFNR7pw7U3KqwVpVj&)kW_7+oi1qWvRX
kQ6f34o#!joXLGtRMr;FKL&T+NxdcvkMVAeo8$u*AbKmg4A3&}c@Wq{<3OeHz_*ENP$Hy`T>;tJ;O1vD);k1V-KNh#{<GMa$R7%riy%;Lz^k0Oz-0Tz6x@2beUrviWL%4R3Cx$j*C-{T<^OsHF0EPF!j8qZc#PIX
>5E@u2R)s@F9zn}9K*DhUYGl~`UYFiwcZj?D?}IlgCIil<c5KrUa@2fQv0c~Tbml2EeCG4z36I)0a80~5l$y})R2G0L9$9405_pzMygW}Yq!AU-Ks9sB@-zoJcHf8ob9;Q%S@a&{6aXWoL6SV78CZS-vX3#5Af_O
*~#nZC3J2qG~xvzc->4L_Rb;2hstI64AA6ou@?Se<@M5QJRUvJe-lOI8^Nq*$i}T6U2|n3<<s3Uf<Mq4c?A=Zj-HZ^<H16YETVC?ZnQ1Q7CHl*gz3HZ2dZ}Ls5|LQHdNV*AKyL!JQoQ8$Q;a|EAcjg7U1yC4X7i7
uC+~y;Ipx57;AMAB37=-EOu2JrT0^w9BSS3z_|wO3igu*v`m*@Q`cc4bPG*9%sTm3#?umMN=W~KfI*mN=0FhKl>F1~$5W~>%_!)YH;ih{@4Zj-&FD(NoW;ll`Tgmr!4>!Z*9j^AMf6tHH0EijzrV(D_l=@*#lew=
250R*qe)&HhErc_Id1%>96z>z;3;SpUfMncFyk7Z?JeI5>n=O_U@|JXQKe9GZfW+^Q97eMnp4tOTp`ing3}u~a9#S)jF3j6=O0ASZ;`4FY+!>BHJH^xHqxfLOmfDzHDk02?5%m~Cvwi1HJXU~E3edSGYJFrXp*j!
-5Y6S3x#B>|HlU4N95fERf@Ue+Ka#N212_Yhr`&xvO#M*l_zCdWK$z}#N|l)xiq81@ujl46(ETqD$+COPO0E)oQkmo1r31S<)V<pV2LnpQ#d8Zj4$B#)W!60-My*--wou9Df9<fpDM~g8b&5CncC=Lv8FTvB>t}j
df?f_vVH*6KPCtU@-~wW<XIX&f2%X*tE|+dP^ZvY!n2CXI*K}4ekG-cIt^C-&gFBeQbuC1B?8eg&|4Lx+L`s~;Io1&eLVR*`gIi^uQz(216Vc4zG9+fGmK<2_M$YCH%5p~(PylH9^u96afZp)roQ>r`52enI0<Y$
VuX*ri6VAH$KiG9Xa4`+L9s>+Dao8_?Fta1G@0cr!QE{|S_4?Lm6#>m4AZrUQ^Vf|13T=kqW`Papa6FL9%oNiU5~nB`m%!V-iQOpoe~E5SB<*yh_XWy0J$*Aihhnu84O<1vpWDP#6v7UH9cN}2<E5Un!sn3SnV!u
JEeWL9BA?SmPxvC0kJn;HSE*DLMiQK`*or6exq?A*bOl~3%V!HUlVBXHM;Ux7@1KDvMM{eK17xF3m9Z1Q=h?G%$BjEBq#WE2wl7Q42D#_fm*MbO2n<+A-cvqDRp$ZnoQugBpL<~m4h7&TOVP2LbJ{CTS3*+-N-|c
hD5@d*D`=&+@mQM6gsvwjo=ST{}cWp;V}4n?4A*dc;R0`;CUv*bEJCGfW2U5l=Xpg-lu8Cf|kPa3^SBA!*ZZRts3>>R<;DFAmG~_N!Qn~5$U1@9vr!jMC2c(%D7Dmev^~hiM(SO4ss8AiBF}O*V<gb5Sf|oB;uvx
0oFumj&XuUQfff2T!(~+RORVIx?5=c8xHH}wv|7T)aTW=P)4z(3eK!MVYy8fpsN$)2j6~7yB$S;oroRDlo7{truFm>RYw<~)iHMI&ri#E<*BAI8%m^zH6uDPT^NU}>1EG?5xr7mG~i5Y(3x~rHXkZo;<MR1QFHFx
q}e&rQb1=|_}R}Dz%LR7!GYk-t*tQ>eiS7uQ^(R}GMtjj`zSUd*q!V&dEsx^fwzuaD%0C@@5<(p563N^&M8)#5oF<xCE>O`n#-fIr6vnr6-fJ(u2Cbgdxg^5FAP)Y!w!Cp0<z8;)%L`|Pe1tVb}R#^be5`0b;*lR
q!st}h;bR1lcjLX3WbHk*)bQR^|vCT&(j=m)q*BSub(z)iCSdpa81`f*w4`HOc|W<Fo$r^y<uQQPIwY6+*=^~VnW@v_h{;DaD_+YKX*1@X4dq3+}0DhRzi_BCyI!7B6(jC&9LZ$3?Pa512fWY?}U&U2AMW`5J?(u
2UbKa?x+BGtWr{D>k3XC86uI9_D^tY?81#3G;tpil_dwMkEK>*>(jnST9~&~{auD=bmnRw&-!2P<qwzKdL6hAi=DpO+A$Zabg)D;Q#`$;+;iK~esGw8<o`tNeA)pSX3SdK3VE9Oz~k_Nj)Do%*<WF;7Qe@p@RB;Q
0Xx2FNnp(zscq$hIp~<W^CYf;@9|BdYL-DQK9+%Cy8Vtc+`w{x-r{oISE5dvYJ$Ykjeee`Ta9Iu^sG)h+&2LfhcWclVy%f;_ieX-%^p6unHAf$Zz0KX{sr`-0z4B+6$efQQ{Tq5K8r7(pxFv$twDEtkh>*u+aIwv
@4H6)HmBlDC>JF!M*>X;L-Bjpgc4MFe6xt&nX~1TGWZ%z5IN4H=jwASP{jQjHwKcMNXB$7wHm4Juh>OgXV4j*@+yo!Rr=299t1#gth6=<fe^6IF@-#T@aA>JD^^|C*s)ESPeOgFl+C|80n*P$UJyAUB2il|4yCMI
AL}@aidwt^Y5~t$5bj`?m(~x=|1Ha$Cx^H}MjUNgR#8g)0v8>>H<6Enx-yfOUp}jyb_)C}8V-1sT(YQOMcmV}t>clo>uxw_EzX<w1`hkZTh%ub)J%@YYV=N8V6tOB<MGE$noh{Li8Rv0MhTNE`ie(6k>8BLEzUOQ
`$ccfwp9dZiX1X@$)g;fuzgQPc~#3JRCdm4Zfm|UjS=0`2>kA!gSFPv{tw&Avz(wo98=&X%c}!YZR||E&rpOZqTe}Emq=af54zmyNfHOqU-r(({ht;XBsKWWg=1)E9m?BiGzsMX7+hh<oUm4#G|6Vq#biWWN>U+Q
7Z5EMRKL{d>@fP*G5lh+n1-H@G%qNPHpDSe0)T*);;T%`BSn6N0m_~$UJd-4oARGxq)ppg2!np&X2I1|W?GwCo9;3VqBC|Zs^2|c#(ZZlO4>rQ6Lvh97sJ2$1sy-#*6BqUyLV^kfHkr%Bk?=jVGyt{iKVjv0yIwB
+kUREEi6Vn3rF5O1%$$e9|ZTM>!nbpBND^?dPi!xPf?xe#J^dilTUZMGF<BJ0HG)$znMX~^-Q+X$25Da=@W|8cCo<=1JRL3qqpplVD^H_93Ks~<?MQu*~V<N1k{cRKEB^L$dST2Pc|q{h8Qk)_NBb{lWmHF`gu~b
C{%1KkR=Ojd46Y;?~N0J*4m^xnSPvDiM=~HX^*v6pG!xN_hTq@@G`=;bd*ix{#CqLtH%<j*H7r(Ptq{4&6fjecCjoxp5)L1Mdi`7PsyJ)2SdX6&f6`KUiH>K8(LUDy)%2Qw$b*4bJ3M|4Xz^!mMy$jP|UcT9W05%
u?1aO*^~oHk!^BDg^JoZPltalD&pvbtcv&yv7R?PN$V6~Hh5$tlji1dgeQ+b>NAXD5!+z4hOqucR$30qx61u$P-@&KD6Amb96a%9Fr?UV9dKO326oOZfcCq)k-SH(%CmM6)@}QD=<k2pl%crnR?=KH_^q<kS<ZLB
1o}tH27g~9{!x||7wIg;QvQTD_R3jTUuA*^>)RJyWQ)I6TcZM7b|8S9pUv;@1LG^yPtaO?aw7jfS+2>^D*QobkK(LfEomyg`U>4I1hzl2CLzQ^e|EHDcDK3QfiT5S*7#+{nL?_|lk2<)EV2i#29Lg9#WznLe2pa6
lh$T3^9lBb)ydy_>~+SBkmr~k#7B36mA5$EAuZpL>UDU<!=n;4KFVdCANdKhikO6Dd_-%YIOD!C2KV|*C9X=q;*9k8H)#_WK}57yn+oz=9B8G`FSR)JSWRTTeJewm%y?F5zC;mMCclZut-~{ZBZ+O9r4vg^!s)h0
-XU7e@#gRRd1!VUj#$K>BRB^^y$ZXHQHO4hPfioxO_rzjx-W!r_KAbAxcQ+1QZS%jH8GHhn*8&8V`d_+i~ekXHh2qh6TzR$9g{qSzaDK?gWY*eUJU1nr&^JD7dDLH?uymE@}cPt&;j-@aAPzuARzG5TomjxK+cnQ
FFzYy@$pMHIWC1pyy<;`iHr;?jE*#`lQzrd4naq9RjZ(;D0nH<dVtkaJN2{(mrL$OMM0r<d3`p{SE9l54zM+VA9RmzB`icT89pSAro6q{zouLxm{T;%5}>{XKT|9b%22jcd=`5ABn45AQE3e}e*TfTDD!xxh2dth
fFlB;t@m8%hR;V-w(XWt^`sWqcfZ;el<H@JJ~02Rj}d`S!EW#>Fo5_aFHv@a0k{N%?QSCk@VxkfEo-E1K-=xqxKj<WGXvAn>MEWP6qze%T+%1A1|!D2%$FLx=qi{>PTF0FzWa!+O$0f|8XARFU~m+Pdh;&Eoucjx
y7ZJ*^4)1)ayeUNPR($Xi5W@uULQOB!!%C&;^1r_6DwAkyIY5h-#)*A45MG%yd0+$K3@aViAzQz31wF8STj`Lek32$os@{uAoxr>e8|=Bgj<$r5i~pT0Y7~GoQB+<AVqg}%KxXy(v?){e)ehD5-8?17bS;UrxbP4
{@WkBU&l{013yT5k2gEA^pz}J@rvmVY6JkB?ioi~ZkApsCd)WK8Vq-k-MB)UL%-7v<=+AyHJxa*G#}(4m%+S`Lyr+0BJH`&GRf#9Mdx)40cbEWBH9Q>J=poD(CDxK{TE4zZY-|-h&vf#)sdVX$Dr#!5lWL9mPRhn
nk}e`YGEPRnYI3q(@2K&BE5JM901~98DC#WOw&qt9lvL3jbv%ug{Dz;c`zzUuD7lG#0$X}|31!+Nid9{H9gsyFjCD~bQ+I`yk#}CDgS!M2`0)12KApEU@|Gh{w4|MvIUl8^XN48)1m%bM$}W8!xOMc$VkDssBZ}w
&Zkl_j^YXhwzB@WeYOr2j}+>;@ZqT&yaOV*P4m$+BozzV4Drq(*y8LwKSQ=;FTtAq)L4jUC}q#rIgXDICztEV5~}X~=sL|(6@B|a>`B6`?RtAJztZ6oZv$3;brjMm$UNE;W@sqMEn`l?z&Y8GcZ%c3yq3GE3~F@W
)v@Q<%GcAIOZ&lu6E3Z8YL*Iu#ma?)DYy8qolL20sl0;X?0kQesi`LU4E2#%3bg?_Jc3`8!WgmYv!fmO{%-lkmABOKaAGV4>QeoW>Wh070yMxxskN&Dx@$eIrL=$0I7yW@cU!IwOE3QXXQ1{HSzh@Na<<eLRd(F9
)`uxIwr?HZlmuy4izg2sya3`1T*gC*fx1tKmM~jSZdyqjKqto<Uo;m0{f)FZHl4bN1GUM&R-?(N1v-2S=U2d_yygQAT>!^u(Y%FbsS@z#HhyPMtWPY9svQdu-o+YiA99h;b$K#Pv$ds-C>gRLo{hYVpvKbgRk+hI
QTsT@6Fn4^V^ABx&Z8<4{HvQAzT^mh>(HJTyER9BY63p6Zn*rF3IHXCDm?n_&}}fO_V>?Pj9>|k^%vtTT}dO-x5{<dD0@E}wy%a{g^L~b4;2bb(Ryaa8qj29gAsMf_JH4zf&jp26%Up2_^ny4kTLvNgF*Ec9ay)v
1m3lvh9tk15@{4_{DboVBuZ%Lq9iomfaO<@-`(8hl^J4OC0QE-63{DIrVaRKgl9weL2PMFZ-kewl;fa9BTJHOSKB=d3XO(!17d*B+hXkvS=0}>+uC6Yw?i5dgXsPGTnW-bz538+@MIlG1}=za|K<N&!%HM#(KmRw
;Fc$gU<95o@UwV&b4S!z+`gJZG3o>-l$_SP8o-^}dP2*qk`#a$StFBRtL{4;_fh1|B*^K9HHu_QsoN0A76c&^a=P->7I5yWs<L{T|Jtg0LVE#8)Ibr&byxp=yI3S4ypx~F{m6ffn-{oX>(Zsn+Uyv6bSBlCX|$9V
3(_}rT&j8v_(A`d`T)3cEF2m>@0b(~!ge=7c@pw-m&8Ssh_{i5>vz%WC0%JqP*pE-r+4DqAQdueS-B1&?)=O=r`iMgIO5;gtDf-UIq&ch-Mlpmfw*f`fSv+bM@+>?ReBxCVW?+BRRtRH5WSNc|Kgat|I<kF*t8I5
=M6xEIfXYoptM=#q)3_JdlY<#WU`}vduv;KTRx*#^LD7o^emsZEQ7F;0=FX0-FLqXE;7HHI-bJ}GQ=KNfbXGI|2iZMJC=FQuQLpS6(t7-$1kvt^TTIe0OYPhrX;qL_48Pq7ir>l^1zxv1X=y;m0SN1#U1?`p>bBi
-6e!kRe6Fpz93uY;<x2pQPhb^X)KS^MLFQRdsfKG0gH>A$!5ED2MS1zD+&{o@oQ56uoVz;$elSl@4<u7d`DI0lwimh;*c4S#rEa{+8dUZg+l8WW3G)I9jZS|%pDX*D1g+E@3O(sFf`ghJ?dQcg*P%0botyJ&B{oy
)1Qbew+V6dvHb5J$wOe}&M}nqVJMCFS?Xs;d~Ql6)m~mBK_N0}P28Rgh>8W)Z%7q;uKEp&tNyzkV%xCJGubvpUcO(dJ(S}Z(djjMik9lV+X2yEgs2LkU-2?AtC-?lOX-s}e|afD@?J8=pV-w#I8SO0P-wRxzeR&O
16n#F5sWn*`UHaXHL*CiYr-cEsq;VfVB&E$p4;7UQWU-aYl)>*i&bx|K_gdDC?%SI6{~G7uka~~9z;p<hQ_AB2Y8LUR9n%VhM;u&wJ$mNN%C>bzEKh)D+jH0aK+vs*8xum1WRK6)C1B5hCxm;Ya<632!ZuYmBzr|
x+Y!%&Zn?*y7goSm!KvE(EZ!Y^m_aZm0y%F9`5eIq1N>Mf-93%=qaZEqd{w@XwQIeX};>C5zbHS1Hx;_0*OsG_#X;>3~Z);obF8cPahlI4WS1tun#T1K};ZA%g+f}md^SWoy|J(Y27e%ftyzPTImcI6cAcwEmV}B
qjlxa<fWK#pgL>ueSF<d`tKtu@2nm!5tGl^I|_Ml`EVD^VXBA}ZM$AEWVDwXr!df@Wast^-#C9Nz6(sMaeWGsflXHWom+=Yb5HjWbKf9cz)>??Dp;=`I}-Q6X|T%}$2vG-sI4l8Yj|!((o{3QI#v}RzqR!C=mz-+
w|f{ICT3%7A3=}VkGc>nl02!<@Uw*AMgmZeP8?1=fVcVyL;~J}A#%B~O!Fk{$zP=#;4~ItAgG45k0@x&dT(m*(zpQ#NXM>b0tBfx?hrgtq8d)W;ftI_!E#}JH7SAnMD$*|Z;0>44p|fc6XD&FUBC&-oOqh5-pkyw
9N2GJ5dwUrQ9v9pB)8<ZrJDpVjdePy3B+$Q|MiN6u+A~*m^|sxdzQH$=!VQ?(R|;UMIUEts-trHhgbYQP<Vwjrkc1^IZV99f#?QBhSL=-lR3P?={({3!yn(I77;1{F?UxD@vQM^Gh5p6ZfS{>H?p8xK9PauzCY)e
04FB|bjPpf{Xc6sNMh`E9n<utW2P{ZyCQj1(laqoc>C|)v7cSH20K-bvu8~guI@`*mkh~g@EzF}udpPDQ5_n#%e9;9m%)DX{<m(XBWWJ+#@wn(_6He)Z9O}=NK;`d$3?EHn<`h@F>GZt;onFr-yxVjX%fa*j6Jh=
hGURM{4O4=b<u)rRUH2HLWom(r&QCwxajoj$oe**b??Y?rJkBl6=~b3lIVVYOI_I0M->sbc@l7Y09l{>!PXN|o)NMnqE>IK(9=r^8CPHWZf7Q6VbXX&sEGhqE&aK{&RtV0V>+q_t*{sTUDhx1Z##lGZZQzv)zE3=
q7!HaB=yq<S05%}qdM-=bs*R`$rY}=&3?SnV)zJp0C7!vZM2i;4*|?t1o@ZALxnWK;Pc;QSdFXh(EYXU<_`c*;I1NjsZimbfnfbr{QuWcQRRHeeM+V|E=a!cf$}mS%kW%$aIqsU+8Iv;gY|_{>ZIo66&V>1yGG+K
T!Q!hpK}{m<tL}|JJ$C9Eie{F2`B82B#TB{dO!F_5UK7)dtHy(YsT;M7aexUZR+ChOBCy^^ft!5gmJuBcnD)CgpX2^6Z1x0{9^rq>>@TtEA6FxACXGKj;zssW}eS(!yIQNIV8MBdc``=Mj}nVv4odV<p70J*xGjg
#F8-)#0bBsLp3JoQj>CWPZ^JuQt~WQRU0TbWl><p?9;EN^Mn8T%ed2nX=NpKL|qShTn#vaf)c4U?VBQ@EZ;8rF>Q|RpYPiV5VH7qLvkTWQ61$>MLkff(}HMXZL>lBky~@Or;}DA7jd*M8N2byLDF?k9nX?D_wkn0
GwsB~ZnDUsk*Wl@4ZuYS0i9ae7k<`?)1RnOm3hT$uZG44JbVE!LO_=N*%jSd?fBDj55vHmwJ$MjniBw9jED!dT5<9RVgc>wKTQ=l1A=jlLJ!hna0s5x0B&*Be-A6u&OW^~?~6q#l1bmE)ckWl1pU5zTswB>wAtgX
4ZP5$dg&R)4TVPftP&*({JZD_4)sMbs-#}`v6i-l6tG`0n%x_i#T-up97=@ZJK$>G@=V}|8+9!|uY{?x8g2ISlj{YOU^OKS(O~`X<2bd-$eMqNXEhI9L+$u`A4Eznac#AScw}~y4({%Uu@K?y?t7jD@~{x@T}b%i
2f4ytZ0IzAY_drvrvrPq2N8<bxHIpz<hBC^5JD6i8`6Xi9wH=EF*YY^Zwu*_uG~O0wI#6>@50`@%NcNaY;EYLBj7rx{4JX*WqY)vz?*UHBb<#6{pvzuysaRiK`A}f=>>p`l&}YmIXd#rGI?CGBO^`PN4=tE)3|{~
1$}hVg7Z2$8}~+tw<K*W`!39!@;kkxzy1#EX`E2M6f>~ASB}9I0y~h`uLrq@_6auhLRIKv|EE`vWjP)*diuaKDBf}*8L0~bB$xG3RmZQr&^-|gXpStA<4BNYf|Z7vyYzK$b=538+_02~u@xDZ0rMxVnNv*Xxgbj?
W9(TOF>9xTQP1%ieOI<P%6vxkh+u`Fl@&Ql7M_KhBQkioXf}dE)glisf!D{==wh7fA@|c2O<DVBg_bE@OMwW)P@)q#gvHHLhX-c!pM-}-#y-x|%6+67G8xZ$xj38qLz~&O!s)U_aO;<=&;gsts0V)yFNP;NC!ozZ
mT$gBqO=z+v!`<#w_85^;Tv$5+IB7A3YxG;Lix0T98sXoEGe)bezK<}QG@F}iPd2rj>5TD!IPq414rfiZ<gf`vIRcg<Wi4C4Y57+0ih64IV5Z*KOadWy<i^L;PU+XGK*D#LQ*b)$Q?tCON5aVVPQDk%D<KlCgQc&
obvsH^N(Nlqz#?=zxCSv4M;;H{Qr#Yf+|_`L@lXjl9-mpwf2m|t9jwuxt>h@WZ>r#tg_y`lugE0hUxWYfSxmX{mP7LO;z~WR@``NF(1Vy>=}d}#Uf(nLION)O-Q-Quyx0ukKnSF0IFp94n}bzj>EJO#<D5kqJBX7
g(5#StWKbcG+yq-F@YQAQmaM6jcJ`up3(lnsaXDl$tQTQ>t!^}8JS0#e3;np5{wA{J>o4V=yn`@fRu{>n9=<9OuYSi7b6(9kUHdBaL^M@Z^M}cVt5<x56G}w#@k<mm**EWhJf>0$o~L)QbLi|nXyofU<yTxobK6f
r|34vbu+b+rK~c(2^xM8OF6oC8YNEPGP+Rxzuc_ZCa?{NMh&U<Pr3S509sp0;e34fe*^~PQdSrv@5g+>u{mH(rmM(i?mjc8X~FTq+jyBDSHqXh)ac&}4uYtP5!xj2^3cMyU%eG#6i#dEBod0Jsqc-?wnl>2=7_@+
u@iZ<je8r!mkK*H9>%|-dGqrB?NUk0Ux-i<5fxPmJ(D7|*s(L#`^fpe7$RbIC)Jf}V-O=#@2XF$UFLS#TOlB&1ko6F2C?b=d7DD=JW>CYXBJcVTOQR6bpC1H8onnW&Kc491-NsBze1|j)*V%=laB*mi5&`6Qohc?
z6j1Xc}Ac-{5U_(qL9MzkqdUGnev5bLeAgPf67PUyn9*?1Wvz?%Nk&UDAAOLhHP8|*W690X0&#Y6&-=y30mBIe6KJZ?bbKHHNLkYWMgM(V87)<*9GgoKMhlq_+;hJT{{JGwyILw+LJ~H8Qg8kLGj#od&q51(&p(N
BeB-j4A)efR`R;*zow~Q2btXKdt3J8Ra4R6VGJ($z0dTbVwMY`(d5+YD(ij#QCu|&vv2s!vj;3i;=U5iVqVg|BHiY~IO|;=;U>*y)J^W0TBv@0e!GZyVYTR>QBo65*$$Js09J6n_>zJAO;~W+tsrNPlZmA&{Q4~r
?1A(zn#_D<c2@~7lre0q@??S%<n^DPcu_{nZ^iZDG|+uwmt^R(*toE*@7WrB!tdwkH3(G^Eh2c$(u|!w_5pR3Ym$;QQF{<e?M%)lVnN-m^|mKe9Bt-p`|z(Gk#kZD<iXJ{6vK4Uf>uKccuf@ws%k6U%tIM~;8}2s
qbdz=-jF$td-lfqgCRn8#|T1MM2;juxMjDhA*hBkUIT6G`AsP$`5BSDM^cXj2L5n9*qpz!60Ee5^ppeZCXiL`HQIsnt>hEZ73K;<%<q+}#MV46HwZdsyVgRn{QyJ##TSvk7m88-8LXf%>bTws(@P*2W8$=Mp>5tn
km;Bf*vMbX7PBDMAb~H{_+acM;D<Qr;%H%BG$`s9gMZ+yB_I>lJdi;lh|vefwk_Q{e{t;z(2vPU07zW%h2;NWWnMq>2R8TpHGdNqmO<*3#cB?F-HYEHedf$**<l7BW3g6Ic1H7FmT<CPH-5@F4M@h(tCx(Bvt(7i
_>1HiOV0JwJJXAl4PhE&)W;ND0vG^grx<zS)KsX$B%;$Vxiq4!Pv8J8YPR`t5Yg?dd!Kupmo6jJ*P5J!g6-oNq$msL7Dt5-8$<)lccL`Ed))ZP$78Kg9EjaEAoxc};`H-gU47zvF+c?g;rU%Fbr|t~gfG3DcTh6$
G#|um-myS#zhu<7Hj~u4@=gwCGzEaAACO_!wyR{2b8N<AG2a;T!%t~SSfirt`-!Gt5P!E|hG0kHNue^Y)E7@V2y_8P(iNM;3NyJMGy9wZ&2t=kc0Y~K=;-4Cy*TxAl2W#Q&CmrTHvL5N3%;j0F4KTOT5Z6Y5c_>1
3-T1We(6GxT1_l3(a46f*ZM92R=mBCaX7C8Q0%p2n9ylSSkyNX!?f-ihu47!k!>is{h>P^@e7k9OntQqm8A%2?B&|uv!_E3(}l6o`oGui5)M^r;O?!5`TU;$zkxKEs*hYAtQ~vfuck>l)zmw1Kj=0Il<m2O0oE@g
PT-D(gb+^=AheKl<&-=7(8Xehnc5|*Eo5V{6$Bs50meqoorDs!8kpOofZK^u5Dvw=bjX*`4SrA$N@1l@1=U&2j`!WnTM?@n!Jq?JQX7k`z9!Hvf%#d2Szx!)52k#Rn~tv=E01Jj*9T7`ZCfRqr!1(iU7NZhIK=MQ
g*PDehrzx4;D)4^gM=PcpDH2=yF6baJ<yqv!nr7J5Gl|;6Z&E4e?Te5ugOyFDzhW;56ga$^^A*qm}yR*8)gG|;%^xH?K{zul8`INORSCDlQWFar6uUe81hFIH&^;O`tP$TpK0tD(%DSK$|LT389&sXHTFZu=ZfPA
7?6=bc~<L*HvHO02(*7k6hPmo;UatfL3dG+{~$EAL~Hj29L#2NK1y8KK`8*ql5?&q@U|2Y{@=<ppnx~pC)0DX^kk+GCsuq3eFo3F=QT;GHg<Stk)gPvx|;lG0s^`_4Tu^IGO8Ls1~#8OId6c*mF|nUnLHH7UkKp{
R&b=0s28B|_%-cB={z*((U`?Q0wLsOaB~=8L~1+6DY*-R++$03-PVQ)HsNy>Na^Aw8fb=V?aKvMW+!dQw~*qeze4Kq=h^||;*twKndl{KRK$F>W$?8iz6aJEok#}*??Q$IGU_*+wYY}$j5NuVBW4OZb>i%DKP_`s
(~8?F6K{1^&e$UBDNowqY3`B{s+<rW!&TRdaf#b*qMU9h&f~RWw%Ph^{snKAgpaihgiQXVNK4L{Ty?C$nwVoiQ+-tJO5blm{UINkbY4RM%GNmVk3MS$D4@7D?`F7}1`E-%_jOE!UVgS{VR(zv<w2nSq^gACL_GR&
E<2n@Qts9zBB?*<$u>9|9ar#=&naxsh`R?zfmDu(p=)ARoB2U}T*Iiy(PYoWmy{6JiGDXz@&3k)?vn*ZJMknEjRQ#6ZuhJh?G2qIHYv&}X4UKGQ}o7^5Wn>dN)4@~7mS4AM*DIX(Zpf70ef7eFb_AMenj*g<xn}L
MV&ZzC_&e{_9(=mzz`Bg&2_7$UjS2Q5xQz}?nDTh%<`-W^2HOm&4sZZYM9p>1rzaT!RKYl0V7y4YD`KL$51ANW19M><GkhMUb+?XDElbm5-4*0)mQ!0Nr5@W6Gmp;3LT7Rd@({X8E1jNgFUVEgCt6<zN=V>@v1jz
#VCl0i7Novy4whUgby1>?$^{})GnW23x&PTwMB#4=pa4W&gq<6@b-iKGrM7<5~s?#cBeyG*mCI-9HS(eGoSO&7{%9oL*RI|LJsKir&FPTEz-I{#G}^#(PwRS7288$hRxSilKd@}MF=#=fu7CUjau_T+ZiTvqFjrL
Ve&Ksip_}cTHCQkNGISl3eq0~@x3|Kh{pYx)EnnHRynb!RV#*i`n`*-La>-<*dgS-^D+}PQ{6D6)4ldP6Fw+dL`RLT7}A&HQ(Sz)cauE`8yg=tjC-8mJXwEx(rT#hyJ{FSZR)&Yqnhm99xfE~f71ZFKQ|TV5&&SO
xDxx8A!2subR6d|tvk7awhkpu<86g}&Pe^w5YjK-$Y46(u>nUPw1WM!l&x1GMb&tzLv2r~ldR*f&+h=_X#2B^6=e(G+E59=_F&~kK;vi7^Pu-l;DeWW38i2W5%bq=ADID}X!5UglwI^n38RtV6k|;YXP;7M(7VBw
gF;H}Lqw`41gg~<U~a}PscF@i1n}fTfh2S}y0@uUq;k6YmdVN=ROgA_uicQJj3*0_gB)5YBIzga)uM?stN2#e0#U_N^j$PG`T<6n{7@G>Kq%e4;N;uA6L?PRZqW@zhr~3QJP1*C!YeE=?O^h@)R%}OcLb<i0&u0<
r53Ql5RWRx`t+%$2|6aq>?FZP5gnz@&g=9|1gnKN+O99kEDLhNTDUu%s?j|EmT6Etxr}zmz)v;v$>Qj&*fHn2Mp8tsB!?ltn$OW?$$hKi8E%@@76F>ONAM@L$5|S^<?fj}OJoLSt&}V-Qwv<1b}u6{@e#RM9`s?U
S8v#)eT$C5ltbLsxC`Sub3Q1^<s@+ugkQFXnH+&<9#gFp<(gudkq}$|=)$zD>3=ArbZ7PwB2}`G(MdicLGIyF@7b$qxt_!1L!j9BmVp^&F0QzwTYfacac?1<w`<{hho?vn-*X2!i7@eUyzyj7wv5u`bZ+3-QN^;B
ZFqJPO6!U!f)<CtOy%q8oFwpKZ0dk%pNW1p6w;B0(sQT_$!F?0CbTko=Y(fv=>T36pm#@!O3<0wK4-PD4tdvJiBEM-Pm7ip^%NK4W2(s?a2gf%6e>9e9!A~8nQv(R66#-3_=l=mtee|BwfH^OFghoU@1Jr~Z!RmC
U@T^K_I^Kx7b}w>+*8?ZUAF%yOr{CKGvk-O2j~=X^;5x+eg?-1Pdc@cFnOY@jsrEuveQoVu91H~gO??YXiD0_EEkd4iPtPNn4cvQQS_gJAI~LcX$obTy-@&XL?mPiK}dh}F0flQM3jhgUxKc~OdE<4rYo`n!hOOk
csbN9=fadwn7BQwDQN4?poyX(i>ZF+R@77IZa69`ZHrO`q|R#OIJ|*HRhoC*C<J%wb}-gIMFNEQiE<Ocs&3yHB(qMK*<wgjv&3zD3*ql)YAB(AxzsMFK<U7>c6CS4RK2RwY&iL0BmSB5BtRq?HOtO0m4M&V-s*=c
LW(d1J+vNPQRLIzXtihSf&n~L!LbOJTt%GOT;OQRxm!TQ!)t?y<>aXLAhcinDS8>cZ8|W?swaws?EShpd+h>wdkN8L=jq#|>;<q^2?yQ2<enO<LKj9vPUozHXaOYc$ar{90*4;>$=_%qY|NWFw?NaTN+>{)2$Df!
$V~drt7~tC^{MzX*xTtFX&;R4hcXy=%}c`E*^63HiMppxZ9BV7_`Rt2lmb9_biN~`W{hJ2AzZmSt#LL^kGOlK^3^GrE7-f^u5dtXjTW5<Vvcn+?1N>jzLpxTrPEKvaalg<)Icoo3Us|>?Qqk`qx&{}lE{{QQ&(*g
0z56D12oP}uj3vq>3DzHU8L&z!0l1BzJR{W$F{m<wK3-;+E#1AN(_q8-`jnn)9SMN<F^h7^hXCrk+P?8&|Ch@vRg_H?)+i~^a8U23a=^w>YFUC=kLArv}e*TH-oO_hH~{@R~5ynH%CADDR9RT7V=kV79o#~ql{Fw
AE%Q7Do3_O2F-tiUOSZ$HqtGSht}q_O=4Ai+>3DngH%AnW#p-Dw4Oo7{{-)-(`?ZDEHfy)Gj0l5Nn%Mg>{uV$-8drs;k`sr*=ROetAu7hR)b88f-KfXQ+pujrIWr!Cv!DQ>o!h_ON)VH?Mn{J`5T<EHU|dpW(-r5
Gmu~9)hRah$pYEE<5zE9$_}Gp0~u7yW3~Es;pwW%l^_(zC5$9Jt?d>UolPrph7km<XO^o)gRpitJKQdR)bpH5lOmWhZpH!NsrUi|pcc8HnQ^o+vWR0vbdw&SHa)S)`?sYvYK&Sl)y}wn-G*dBZN*5!9FZ4N*aUKK
MUzNlIX19$Urn;t#|kh~*8*~?T$fTWKiKiCTyTWSVo0B+5~UTUcd}t<=>3CZd;X9kX`_lmBw91x^ZtZ|<#S-}w#t8lsRPwheRBBY$xw~fQh;WaTPg&vu>6taG`507GJr9lqgr$yXrsl{n&^ILra8kOxdFHCze67>
%#^j<rAC-e%>@37K>`M|&AOLxk1hQo|Kpk}6<2aU{@=41zhnh=wB;#jHBU}l`Fp&aOSH)IR4EkOYqdLYe$a+8XedncE}Ssq=v9j=LXI8}69wo2kW-R=^~k8x3({B1zcANDPMhreVA;1e3#4DB0$gbeFc+3R0c$<L
SN%JVFPhG6bhv;OY*N<r#cAUqP1C43RzdtvJ{@h3rx_>;f#pj9%jY<-*1qQfq8BSF=ENg#_>mt4-+QJzlp+>f-KRf7*TUW~i_l-T3Xv)oFFjUTC_V%6^oy?kjStmyaKx_<nAR&uN(+^WP?RiHy?^ns2h2Jg&|n+5
^m^_!B~VL}*ZFoTt<$NRRb<|Bbv62t5Fc$mkgv3D!eHpz=n(moYRN08g6Lbe45%w`>0Rnx1KX)p>2^&%vI}e9W>B~;h3m;Xf)N;Xo~gFh)JXb4lecQ)fQfabL_)BF>~vLRM|>^=Uf#n7%!b^`EvYa6%H6~N|9SEs
QQfOudIPiG$boX82q9*qhLWjMN9CYkxnSsWR~wh+(!`HK4I@HHt@yQ2v?EIOSAMBJFM7{>O3PJN^FlEC4Qd5hujY^$wBy(T9e?{qZJ66^R}X_M8ZwHUI$z(haISxQ9A8Sv+?~o~g<n1GQ`(3%m8_QjI_K4*{y?R1
UW%rDYDEx#lg810t`h?Zt1t`QMsfp(o~UAebx*!SkcmkT)Gm%f89aKLqV>EyBci`g<HauPTFye!1mxmfZZ}}g0Zm6IUI+uTmX%&^--JPa#44h~71a3@H9jX&yo@FBqn_o#b@#JaMm7@o>u}P0=3sETEYu3xO}S@+
1pv|CD)FOdLfh>?Gsd{xRb9aZ?a$}r%*}(FH3=@5P%IJU3U2n+VC9mksb=vW-8Yz|2Hc;_m>c|x6^(oz>1Lx~G&W_w7u@lc(n1}=Ax0i~uM7a&BmnrcmhbHg<934THtnRM1HT&vrpGf<vlWG0%~;PSE+t@4_{@bc
&JcS10oh``_$;$`@x!rVLrN5|C!<ez5-<FZ5YPl3_LAtNZ8f|RC8Ou*o~sKT5s^vz@M{<~aD*ahrIz&S!6e}<yq740fsT0nCvD}}W2afCt$cyyZ{nQlZMoDhmu~pWTA4{pxNpo8YE+ZjofsoV1Fgl|rT}IZdP`rH
3kpcF@hLNsXof?7(^Bi`^UinNezttQOq}QePxw;N$?jFJw?r{+nfC=;xGe@7%|=p!?JVTwtAs^LR1Yi(lF>n5bD(e5y%u$Z4hsWWd(FD$EXmCWOz?O58~;#__7Jqm4kWxVs8ge1TwxPtp5g;-I}9REa^=vq72ZSD
_{|#HXt1wXa$hZ$3u~?gPtBi~!BFVED-LXxJ%MJu-y`JHX5qyINAxk~?5~mtBZ}<}j3?6Zp6?ZGRz0=vojB0X#|1IRn7ASgr5gY#Uow_1Ec0=m953<a0+9^G{t@0{{uHQL*CHi5b*Pd#%~45Y)rNfJIgqCK;JFi1
MuW$&7U$C-ZGB=APn6e5sNJm{)8A}KUrt(~QjjzeT(e4(IaVuCdE#uLv)x-|9AJdJV%ECw4=6d}IlWWfw6hT=ix`#!BTUBocRd@<31;?=@rny{D5iHeW55}BhQ!V&i_%qqr3qB2Pk+wzLN9Nrvn~Qz9ex~|VC3CO
7Ru?}t;R>cBdK>)E11=5nLi8)Y0hB}D#<=DyPHSaU9VtlJFmKOr}=%PII^wpMPM-Kua8aFG8;t{$#$yN$l7&;9$Q!cX6`EInX1a=wo`;4n}c>U{4N_cZ`Nr-${N)?OV#Xr>f>|iXJ}HAfjs=c_jr8xixYiFhQUR;
eHlg2{4(~xD(M96kF@EH53$%Ph#;h2PntwHk1uxa)heO%>;CE>$7u+vqw;1~sg$4+^B$<s5OP3lQ`aepfCkcN?)cawNeSzPAFX#mv`I#FcJ(_5-naXW%}WCb^U`=LZ>McTsr<#a6H8xZT5hrja4tg?g7+NX!5|w-
4q*0!Y(N`!crsfM%Dq$;!G41{_Qay&p(844P>nGwfsT*-Lc<SK4qfO;nOEmFr0ExlSxRjiq(9RtICEFC-E=L>F(6ZEf-F9~AI3$`XsJyY3g2qfYNCX%y{34s=ho>Qp!}ci2e>Kdq=h=)V<(|3%5E1xuO4XY?|4FB
1rJ6!X*IUz{l86XT_PNo%&~}44b5wx8KlQ#kUZdCs@ei$9_gY~ZP1c;Py;E?djny%PE(!u#mhIr7l7?x6TW?3{18hxz7Ve|eFDB{fVLWIICdgk^p#>Ao_Vv6kR?yr|5QKKz<NwqG%uz=>G05X#^Z6wuLE4)ae0il
-CV+NP>B#l0M;dZJJbVIOteRWcM4HPA|S-pXM-a(=KI}HwJa3W#JDZB1|Zq+WkM^PK*T^v{wRf9nuJ$(jro^PESozKlufYO6Z@g7HgSQ$R%}Qc)<UXuva2dgResr_w1Gd%;0%UW(l!sZm}(+oDSp>j@#&%_*T)|$
z#|*C)h$eKky&nZAsI2AmIZDz+$f6>Zw$hP2wE9F*Yhrr{c8KNCA%)v)or%1JzO8S)LwCdp+G7pHP)M_Gw+SMA=qc}tfEk&L_HWE^-V0CS%YR=WOH~wU&3NsN;R|xl)u%M|9z4-a)p0S69kWt-#6Y2mC+l2!%_*T
PZ1h_#XaKk+Dnp!-hwCK-rH)9IYecOT&!QTN#&BV9y3a5MmrI+Evwv%Pn&Cb`<4Te!!Z7ZTo@!$6h#Hr$?}tTRa0dT`_l0beRh&hgyLInPw}~4<UH2(w#CvnBj-p?XKL`gZ~XIHA_PM~VrFy~u#<r5VW?P^xB8$g
q_Uw8#~}qRnPu0ycXIn61`Q9ybh%#pdCJC}%_KfvWPM2(y$zTWsFq>R+mf5F>dT_dSba<#=nN^)t&UUbJj61n_PXHMGjF>D=}Q|Rh||9bq_`SgMc~@$-`WU_2%?>gGsO(0xZh-a?R6?FFDYn(*AXFp4eJ~k!iKuD
k6M~w^34vVawtDuax?GHP7AE$rtss{S-r=HFw#+7g@o-7I|eY>)Z*uds<yi)Na9%PwM=AJ(uF&TiNPbD5?fK;%#QPpP*SN04{o!H)27EJd|d(T<A5m1wE4ncwn*>b`H(+%<yx$T92dbYeD^lNu~j04oqz}BTnj^h
=E9{hkg6uTbXnWxISIMl2O^P6ho4`yGqvQ|MYS-&0XSpKI}m{yHf&P$Iuo&rhtHWJFB2YIR7P4rynR)8yoMmWcjyyb)`*fM=tk7F0@Y!2@#Y^Qg^UDv6ZAhxhFjk6hjR=+upz`Y5Enn$O2r*Tz<RzXP&a9*@i&M;
Ll@f4Z;0tL-UAukoWn6!4~zVuyfXqauivUGMzw)%?R87XQGS3p-~73i9%O}_(DNQPrp8u=jkJT0Qb|xe!qtZ!aloVYs->3Wlkd+oCu2K1aT0Q-)5}tXyb9#qFrFL*&2LaN>lmRp9<kvGE!j#zBYSA=DKv{YXk9UM
(^zRQ7;Vq?r0ZN<=XoCAl={~Pd@E3pt=4h$?z8GN<ySHR`Na8<DMuK?%Rn3hUNRNA>H%)*^Y3bS%stvQ<STUA?4bcmfwu&OvY>3cSy6HcTF>0M5fobjAdj!Lk~CMzjF5crc^%>vy2U)y0QldGj6DS}o^>8>{9tJ~
pBfaMn6ohQ(I*_fTuGny)S9oC4Yd&p__x;bt<7>f9SCU;;4Nw`$c%&c60pZ+_|Odh6U>ee1U>514@2Dk=wB3g+dZ%L)75;2ICgt`k?eGMJmIu53OW*;4BZfGc%(`s(#h4Y#u(I;2a9p1EqRVPZfKe(Q!q*n#Qwz6
@=<ke^3{t3c*7xM3q0SBjKC8aUx&LF8vN@4Yvrg#y{udcv96I}R?aaHWhe<Zc@IOamf_)FPFI8eNxk@Kme<3bTNL6F+qk-;PBkyX9*hdte*MWyrDB|<r-xzAwlXJT=y+Y=uH(_%1yF1Viy&*Fltv~~_WC5^tH)Mx
6(po7dR8tbd%kio5|MB2{Q7^0QVz&iaHB7AEicG4b6Q{8Ue9&uDZ5?(pUm_Ukk@JW-C27sCjUcmMV2$z%xd$S&6&7nj*odRz@YoX^b=4Lm74dRSL|?VtRhdqCgB)8FB+8CTrf(ksG`<qIHQYB^Pu3$*aQLS!ditm
04}oWhDGu3)mK_!)%9Eit8Ig`2`7B1>J5zU9SHv7*JsH;&Jx2KG(U!-I==RL<A%wE1u!u9iY`0YPXNn*Ut)e`eJ5J3i}HDKzBlF$t4xzhjDP;;utjx_5leCah}_P?XQg=!DZ1ov(Fdoj#SUvinW$wFKNfP&-%4AA
0f#eVO@H;s&r}rL2|#C8^ZwQlLW7N5^fg^cHHil=t1kbgvD@PQy+~D?ilYVutT;U1sS_L^!E1G=1F3zub;?MxGT-CIfjXQEm|#``1CcKV?oRN*EdyhUj>K30-84qA?a}8W_(f=WY<AW`12^mE^r{$$hw{%n`V#s7
AIg*9!7yu=rdRy*%o;)DA<S+jHxdF-U;78VP3h~3fjn2uuYk@1X`9iJVDQp#Nk+$M84l?iWJ^J*N>W8PqkIU5?%+@xyS$$b#Acmvy~xH)2L-gpW*McI3+#;MjTOwgaLy`SPtJOqK}mM5Et!$B54#AM)FxIELIgVF
vD`UtC=!~2PkhX;zixq>?nS7F@f7BPod~z_E45t&tOhXu;{!T_yjvucx4;LDv$NXj8L&#a$8JQAFwX$ItoS$m=56_8eQJJ56P^-pn_5dw4}vPwk6S%l*Ml2!y472mmwsx6M{MgADF=yWO1@Lpb#8-U(ZW0$RnVE3
0uajm)DK{NUMlAl;Uo7{@v$om;*TSSV&$%g*ZaRCS<4U0cUX(A(@C?QYO`1Pn^4_4Th#B3#J1+q&x)d7C<r<{5UeY|#-4L{rJrajTF^BB-1ZH%C|~+(+bp<&-MNXN-@)^#0wQq0w+(tv!=w+3?_$Qdax@S!InipQ
*dY;F^_31!`mDz-hD&;7c$4jPc<!->nK{z1FRKGXeoAt4{&s9u)pC3eYEjI2-}Pb*Klpt)AoLna1GAu+z&h!21<V}%a1|lkVpDy?@gC5b6S|N_ju!QAbdh-<Vk7`m>Uq=P!a{O2dIk&2O0S{euK)5Co*JJtYxq|M
CjHKx{J1?QEpg?u8g<nNSOGZi%6}ZBTW=N9>OWV*BuTjLPB#kTT3+LY^aAOV1RmzG+tj4+P^gApuis2|oFH^+#a(xozKwFEf-HV>Lo6brqg|$>hU^jNd9ycUH-3*Le;TW*haGhocEV1TbiMRXBZh8?zMj3dkVMiC
=#;${E0nH%#Ov}EB14r$i7*NbC=u>yxChWBFdl#>#Rq2?1|@FM`2RuU@8}JuqXM6*p1>Ezk^9U|9GX0l<3(JYB%NNyEwcPo@S3)gcX5BXd1qQ~MXObo*7*0JA$yR&9IA{yBn^k#q5knU8X2h;)+OtCesfBL!}tie
8J{6bLB+bobJ8?T<JWy^kIAlj3;6UY=gu~xE9Cl|?;^J@5^9I>s>@%diFw!0<rnC(!NrHu^V0cg07&FAn@9TI61?HVIB>B4^;$5en^m3oOxyM050pk{r!>Q1x!4GTZ^rk<+_z{K4WqmO8XR%j=6sZJUGw5Af%iH?
@K7U{1s4%S-plJV49m)oXC*SnVqX>@%HoYeo0GLEN`mp9@evnCb<krj3fp3ymG#?{iN0MB{U%VN&&@q3%*SGcA-ua+{$5az8ZKEbk6_6Rm2U@JuImIw`A=&}%#K~9P3_k4Bf@;A(gSde2BM-pui$0GJ{>yH;lY}{
1U|k8WB?v83<Y$BwZmND!rfWHx_4&7T&>f=_!k60p<H~urT3>A5G%BozEPB_OGS`SvDmj~SW^RL&2H`?A>ui%rDp8cW3;3heK)aR@{qbKgDJDK@U)uGZAR;uDi~KiK6ZfGCPT+fS+(ow82qQ`Efe1Yp!wOrj0(D{
(#o>n^ZKA>;h@8%v}k2{OKCON0i9xN(adLGM*9BSuQ6Nt)W@xFlh;&r(2+m~jhEEIgRt;d#z1y?Bq*@#jmE$$J}sHJSGjwv!*?09D>t<4Y_MO32iO^$rTuilaV8t{XHBBd)-H=}hQ72Oz^%om$>gWxXG!;p_KI{{
o_-={O_q+nnAQ=nB%{57a9Lh)FMiSy<T?(Qn`}&b5(l`3W8iRC3kMzOvy-~2gljiGb4>vLu%9zAzTBXkEKWy9C4r)j-A_(mZrv3Ru&`N*y0YtuCXWvsJB+I!v);KA@JO^O3sc9kUu@AV$cJ8!`bVOJo`{Wx-Kn(j
BE-;?H!rqk0FUuPC^4#_H~XmFZtS@mkbA2O4c9zYXVJc*AE|^_%VA|OSm4@CB2w&f2}q50k;W8#qw8}oEM^@)k2#TNb_OAI*l3sT$|Z%oqk}>z*x3kAY*#spub%o32ypyBXPz?t7sugj4U0o_*>-%|Tt%9(=4LT|
bCZSd&MFIsJM5;#PmJ|pB_YVBro!?lK%`X4`qrBiDcbU}PW;kFDOEeN5u@s%S2i#LTGO04<ARYXGKyA|)i6WtTSe6fkBXIGIe%6Xn^LzzZ#es>0<#^49~5AdSv3apDga`+X^LSqx=rv48eg0sR@z4v{mmNBL*hD8
HuhEM{9@UhE+tkywA6ZpSPqMcMvR2u=usDWT9O5KK~(;h?*8~gSw>HmB543ld1!Slri2FCfu(G8N~E8uNl!?(yZPd)^fmt^5Hr>)jem1ih}91H>wd{V`2?4Mxf(4^ZehA8&(LUtIo%b4LLVO8f3Unl)?%LAJ6*xC
r+$0B4KpJG%N?n<FQ48wF{%9yhfhL0m?~t!W|-Hyxc4k}k9z_f;Fr3#X7RR!Le;O0G=qb+tXwrsn9h@K(>KPF<s4F5JoBHYBKTq|bTb>{fpdK8K>s+bf8LFzmu!FFxbpV&$R5#%7k}k@gH)?oh#Ac?h6R}9fQ=dm
^E}C?^wDt{4wq&B8e1digp+~vhK{szf`QD`a5yMwv_k`o-YU;r>2{US;eu$JxOK;p4P7A|VfNATJw+ioE4Pt5d63Ih2D3NM<3}8;(~8d-f<swXnXg9Zenx^cl6xSxU#4QkEn=#Jgy^#+M|GD$ySWuEtudJbo9#xL
-ZjpKlhalkZ}*kFHZ9w@@s}fw5t1Q&xuBs({08f*LXp7c8?_6H@;K5bzJb`9l(g0oFQ7?%{NCF~W7imXCMWb*$G5)Gm_GG-+b{RcF^{ppdYU)+*pNkQWwoo<fw-SpQgHHPbmGdm(kVtQR~Dmpj-`mcbHEQiV1iUu
(0%X=yq4=a?h#X-DtlIQz2a`N`^0|_(-MU9Uai7)9<fc}OSLE$;-}<8NL;vV6$0sC1gmI3_O2K)mHM$zzkVv$d=VK3;x8obmYR@iOS_T2mzhTxh3pfM{cU#NpUC6IcaD6i(PG3*eb*Z14Ny_i4+k^_vF<Roocegw
M>}2yrBsxT4QsN;LP!>poUPO#>ateSvgw(m89Fog%@)_qz><n__Z;`IrLLNRe2T-Ni|Oy7TRNx|zB&f$h~d&S`sOdP)bZ5`K&i=c4tWp^DyhB67yMB9@Il+hZD-ocshx$PS2zF`MWp}?=|h?FjIfm!I3-(3NyVJi
YQk3DIaDz6Zjp6xiWaiJ^n%n7cg{0UF(w!<7_iZt3@{bIh3$C|$c^WKH9TFC!h6_S7%uTjN%l$wy|3GN;K;ivmh#Oz0^hW4X)yE{Hs7Td=Ddax%jAWIy5o<nPo&*Sk%9McOFUy*0YXkNe`vB7ex%Q1{QLnQ2R@#2
KCk6x>FPb?_DS}6&#t7FoE;K#|Gafzl8_P}f{1KCdBYt{pKxh?g1z{%qdF$gS4*NC8?abb%>S+d&{oz9N&mB!T3SRQTx2Jm8u;q8RcfJ(+eXf$V&lzL^-}J*Ec>D)T5)hJAy(%Ud369pK;THNjxFO+9)_&eyO5f*
G&isrCsNQRs?GP}VWNTH8NT|rYu`;c9S!aAblp(8K+YjW0Z@zY+ls)~bee9J6HB!3AB|(lXL)DC`n#7b-f-%|mrl=fCl$zXE?w{{5p(P)W&Mb=W>#~m+Tmce1P<fAIQh$8dMAUdoX1gVgn6dtIt)Fgh>TnBq~?n7
`~>%(l5ucStie9zCTQ5=_B!*NhO3k3jQmu=-*KT<=6dK$v`Tge#1)nU4=NG8MfFjV!%`jFYyxo`R=9LjUtCV&{|=no|Jnx>F?wU;f|tYhy7l=5x`iKtYJrKfZ?xO1pIcHI4m&fH{+e7>gjau1gFQNXCaCyj(+x}X
U2ZE=ok+N6a#}B?`!|;~5P9jVj#uW4JRQN-P_h2h0(miITRfUBa($E$vvVAcF;NzzRaZeV5R;~7bp~8f>$;r|A+R~jM)vc81);jVP+*v>LNr4&-K5pGu)>OXi%A?K<*^r4bw0ghbgKs^_drdj6~<pn{26pSS;nKe
XOee5u~YFoTQ8pPpMzZ1hm+wX3fwiwBQigDfgf@AL*;QGK?p1NOnHinGe4>Fl2~@@>48bwRQ%}ya4ZBHFRmqEJxs38Ru-LD*Z6Eta@klOZ5%Nfuf`B!2((0SU;$5H7E1BzBZ1L5Fr%&7fi%JwTqVn&(Dpk*U2hCw
JYhu>CUFp9glEJh_nT&HCm$vrOaI$IiHc}2DBTWW=?Bw2rN+KttHB2?Jb~q132a8aR)iMLW$$~Up<q%gi<a98YSCe?QwN6kOxV*tacCfEQWw}nPl+qD^O~`9oO`!y<Q9rf^}3MCpIKllGScYe?UK_9pdk^g1&#F2
PtkBc!Z7Ehv(2^pXDT@Nb<Dy<0s38r;fR3@{_jynD_w~4+D0ewk$P4CLoQ+_Z|sV-{DH(GUklqJxab6Z|I(8EBzS|jLihQP=0Ogcb4ss*s@F2R?jaQ*+?u>9YbkSCiHG0avON>msa`TiBe(xh384Pb24r_aWS(A<
rJoTZ7lMjZ^#8vx4?6G>N)k2g?YL)zaS0HL>-KdHf#T*x_n7nYDzrvndTbg~@Xbmz*%N)~?gfbUQ(vMhmngQ?P&`GYupeeLNkko?wfsqDLr%@Xr(@f+78T81)*N3kUiLn?Rd&&chKdPkkfx_0OMC;8duYK0hPh<k
yba`V6i(I8TTb>M9SKdqk;dppVn@d?xn7lG82_pIQl9J`xRU=;Y3pux@(6K|XJ3S-P5Uj^Q31&4uXn(p-M&y$#7v05EE`MQ$px)mTSe*V&va?a!tMEo|F<@O_dXiY_0@Qcg)cXy=^s7|%MMq*937+hi`QqqCI4rr
mUc7{^1Yg6kuoirZ+*4i7A^<<6=uC{GO*Gvh9+a<*?2+gTUiYWhew75sh*F}lhaQ~XrV`I-Yxp8T3kG-D~ZZG@OvSrN_mL!x)Mhc%4-$0)%@d>{@6&+Y77%^W<`3|>Kc<ecCTHnu}vYf9Jw92<i4MPFCYH=yu75y
x{Q~K?(?XCC;l1sX&y8M<Tt($G;vk66hm|Q?JNsk@1h3flTpdH2rJ@N!GoIB&PKK?LIF|)MmgkT-E;(OHh${f8b@(p#)owbb530Bl|gS!jf&>#!Lx8e1Fsgqm@89&cO~OjT3pLYJ=9W#pf)$CJKoSMfUXUw$0-Ms
6jYmysxvw+zTzJ6!Y1Vtmw$$}v{`kv<4lX2eZ&q>Kn;V=yx?b!?~}sRegD@%=r5`Y^2>vME@5}yXk@*}uOG(qC`uX)(}90?aGZJuYbO+LZRfAP5L4H$5F=)xwj$4%aG&GeSNQjpFS0SsR~Goh_eja=E|?w^+fnqF
wv}pmf1*r2PE?XyX^A5kd@jB3&BQePxal_}!3~p=_G69=D-W<5V&k*-1Pu{N3pl#)UgaC3#azOuDA#Ze$x&aXtEpK`zGl;Neb+M#0~s-cNxvqW1m64iSu==SVYAvZ|ClEe8eRKfJBOIHSoNn3<I619bL&<t@&w`U
FcilZzbPliYL)_Nd%@7*Db3R=;UG{l52!A&+oJ)hO4A?;Wf!8pNy;WRh;aojAD;WKUV&#TV5kW!Bd={H1Nq-5J)%_+@dQ~QS(c!^$@PmRNcnAWP*&sfZoe=S#1CN4ecV{-ar0}X;@jSaw08zQOz>v}o4u&Kd&E8I
YkUmh+zYJU`GM%atoYln<=xFCOc#<xFw6^)Yx2udhyif<K$^0v;ABN%t@9|<Inbm6?*C+2>E0+xQj<Oe1eLaZ%a}a<x&1~b$y?9uB%nBosORhS0#~HXLUSn8FDk!7UGk5>-2qGa7sRR?eJ(8hwe@RpVUa*oxFot@
k==}T<|r=>#e~CZt@!QCeE^C_ALDa|ZK(s=iF@*YZVXJ8|4aaH+q67l=OyV^YvswaVkUtq7y|eCK9Y7~(5iMV->M(OY%=mHy$ml|;I*5*`jZd~H*O;SWuUG4J!6%r(?)VrM7|H)sI6how>OvPjx!(Vc%yFe6#U<n
#wO2m0LGOQ)m{^J=o85Q%v%4^<M=AxT+%u-Bd*+%hBPMJT?rMWS5iHspvkzuKI*%dtZ^)@34cax@EINf*tIfnsI{i$v4;vCY^uUTUS(?NE5P+AZuL^cZd*dAKu*L|TfHzE<mWekz~YB<Px?8l&+hthhXuvM_F^Q3
P@76v8k}s)@}x*F0k*2@e#kJ$qkg(2D*awg{87-Fl4R6}L6Z&FB+|SyUSgf#`#F6m=iRSfdE#F`_4ZzvrU<RRzVLCil$W$tw=DkwMsu#!kX`qQ7Ny<Xh$s&3N^jEYtueP1%QHuE38-3lj}7Oo0y?r5X^ofoZL4t4
atqITr#d$(*p01=huHF6s@u<I)ti<7Of=gjjMeymg5c_|q5<z(UTc)%`PaJIE(@Snzgz_#{@;?w!zgtylon3+*Rv_Q&JY&b)=ec4A>t#dxvwMQMzcH$-*CM#fjtZZte&akq+oJI9WMA^sqyb-rYzwy5dqLXms+gp
O?oKT=G%hj*~8QYu4dAtrR;82N4)fLcBArp*fTSCPZt%O{i|gEdRD1j?gMQj0PQq%S53_xO)Bh9nsBgUkso^ZdI<cL+1`E{bf8(G+T#;93IQ@;kLLF%m3fUA5ca;+4@UVqVcNN6v=--g($A-psR_*3)<Xy;NBPG+
cE{!8Uc`T>L_<b(|C&v=VG7HGHb}K*w}P}(#^O|~aH|ya_I<j#h|D%MqRL4yN<0^EzCzS1-up_VhRJZN6!4n%Ys!=Fvx;ch_m)K|j@f&YUE~F#9Z!8cj#8kPPsQv~mbDMpef9p`2czDSr^K@pZ$1dhf#9tX21ZSs
v!Hu)d14fJV`D?Zi)P{d7n)gl47#)tUPgq6!|;f5j#S{Oj6vf5Clj`@W>xW?rNiS!dlcI5xS_Z=&{c!;Q2{XNn@imREyQGi{sH+ca!h<O3EyT8sruiqro@B;Du@xE$^dOT;6Yp_PoGaG!4M~AtrPHe=|;In)5LSC
n~t<RYK3PB#ih6!16%glqmXG9s84c)2wOG9n&nV4aaUcz_1A*7M{2fMsR%_=t$vG}OKdk9!&xAkdo%#I@2Agw#fR4c7V>%72*bwNcy)VZl*hF8#oFT=ncOYg^c<U!bq<YR^FOGp2kGL3n>-<aheg}iB{a42R2zL4
d&6%12f5r+b|3%@@|C>bJHfeNy|(>X#goH&N!@;c8oD7mfw4c?)2hFXTt;0V31|3d-Un^Gz0QYkW<d_M{AgBk(YUAH%=jQ$=r+&(dZ8$er-H#3u@GG!|0;cE_2cB>@sgbFOwu=tF|AN9fEAclAejQDP#D0soxg!j
s8aI$&%`cL!`yDlRO;ab*ve@u!;jN1deP?zn}QAm#84NTs(QrYe)@Pp0NvGzu4d81n5{HE2Jrki^ecbCN@W!k%sDl=d6xKd9v(E9(F#(iHe0?r{E?{&C6AwtutE3x<)Wwa{b9Rz%8kA%oKn{Tt(Y5oWPia*;=|4l
a8K5Y-9Q6E-9eIa8z|}f=!Ct6oYwD_wJ*E|Iz#Qa_S<!$^5Qi207?V*h*E|4jp7`0#+!QrO?2Vx>_zW>y>H5_A*N@><t6e?NlPVQurD5l-#1IoISG}%^zPLc@GLIwi{+Z8QvRA^4h1mB&6In|N;|fXeIGY>G>rN|
3}^P+5N-@f>DiN$TE`LF6O@c3C+*Wb{x)8QcP*h;=YHkZIN#$?oc5f}T$K~W6S+8idIUN4z1B4=$#3mbsweVA0573<r$~-|yZICAf@0;W_#f`Az*7dB8jP5wn7JwqRmqJP96T;8v^?pAOyUT~;B(jS4!Zc9LT)7A
X5!A=LITnhP#9Yi)NGQT;Ypwo2S<`>hGb-x^ot>bFqw7gQVP!Fzi4bA#)Lcu$FZJPb87KDOka!l=@)$Z7W!`s{FvxEXXD#9iF}?)4PEqMz9!W=*_>?s$fzERADwhq&h(*SqhKZ*=a(nyjAyX8X$GC|nxJ%)+XuJb
!9wOC&LIs~T1#iGo}R|Bx2UMw7^^qpO?O;DJ80CF9c?w9p$a_w%b6WKo%Ozwlgr0z2}`Dzit4KK;5ENf9N5|LQE23Z92GZhxn|%qZ$eb)_!TQ&A98OSQrVhl3Uf$Z+CeL5*BgRF5$be_joc5fF%q0`Z!M4H(xJIZ
(eWBm44Xf1{jQKoVk^yn*n9r%_ev^39>qEYjj)(*LHbF3<rHWVIp`(~wHm+(O<#xn4T3?o)1K(G4jB((F3Nu;1(6F++5G8)z^0SgtQ>2SOcIKny~me7F*X<y%f$py38zRI#NJYhe*iK#M;w{TT@YnG67|kz#4zJF
x1F<5oyhRimU8j`mt(z}x`$SOrXdCS4*JO^M8{koN4#r9`0(;#15qC5<JWMtC{d4lv#w1sePH|_%2t?uQkJ_!go~WPexIdQui=I$Exn-zkw~MuAb=+6Ic8VoAR4edWYc~W)Oj*XYwC*9POq1O*48dsh2X|^79Q>h
Jw)(YMl!5N@0zx8oG3D*X9qXCAV0nDX{>H>V(0$HsgvJ0==sm4oxyr6@@oJWvk0vSXyl7`NO`)J2naYkRg~07EglLsUQVjZ7==+|GTbh$coY@%m-x-h(pmYlOgSS7()ILs#_opbnQ9u>-Kvc%a@^<zs*d%LjXDCZ
$wG9q-X$8kez@U83ANBRSN83wZd*7PQOqlY^xoe%0B~F^!UoB`&n<`Id6kn0$#9?zs4^8xK6Ry4+|AcHd`#u!XB3P2;%}9d+&Xw}`7Tq;>GJz_TCCvVMv_VI`#mtx%rni=Lw3dxMDegC&GGbl`Hj_JfCWK}LM<Jh
JS&UkPbaT8{dl)g^nHcyjR+xqJ||#u+4Bh06sl;_^U3<xfSje8zEu4n)8KzKT$lTX>$!}`V%N4jdR_g&6s|IKQJ5_Mf%7dbzq2IYvi4<>Aw>3Q%g$Ah);Wx{=?5A^-QtzwzmnDmd_RY~uC3)qrzC8`TDa<cYJO?m
1l_6>>$ql<VLMBn$CK0}t}QQDl`#rQ4&O`Q8yYgRI+KNV5dd$ODoSU)%{n05<=^W0V}|&F3Kdg_&97kXV>EwKb4a)^$lLseQx~kHuFLB?nrX<}cg4$$Ur(v+=R5f@mF%CgsSV8x>sp&u&vu<^1IJKb6}rw4gQ#3s
TkAYaSLEEmLDWbIZ`7-ew=Sblhbjp*x?KhI;DwN#bCC++$857MOu_8~az7JXzX0V6oMFfbSJY~y&{ly$0ph{U;s3-x$K@#jVO(>10m5JZ?H52g>C2wDr5rlheuiUkpEH4H>-}@uFo6yW4K~tDHy4e(#5!LCo!LV_
rDkG9cRJ?asn8QgojMg-oT|X(bzJ%aFb|(gY={=B{UUbQ>xph#g!gGT`Z|@(LgFAMKWk<CVXD}WJ@2*v6@Mq7L=gj-)3SZi&@~mmYJ&a*78bA1oKaqTu00*q^*OSF0w{TH8?R7A0&sbc$k3-6v6>;l@&kpjK&O+p
R~P4vKl=>eK=lhg*6A%1C?s@;{8pI%en*Nq<~Gb2@3>G>K{<Hj5c`+V0D2>vRt5T}Uhk1EDX{Y|tnXqFrGBq$DQ?`z6^r_;aV7mjG)ZY7w9ZP=a~n}WJm-OD3%5&FY=vtmm)I_`q+2sGGgL4yhyd2~1=#l(KJLq;
*qsg}mS~){a5soQffW1kx8;nxNG%hntoOqe_6>`kWm9>h!c7E<L$Em)2*AA4S+UhA!M|D=diptx^#i55BlKb^_n?!;@L8V>6X0fUn>Cyg2Cku1t$J(XXImtPuHKmb39|3RvAoGnqR^t%N_BXYITR2uIHffX$EAd6
Z#9fk@N(WCF<>xYzfw+F>YTlTLGKcc=jGUg=s+3?Tk6^GAIx5&SdBBFvltK_(odRy1Ix-2@%rixAa7Tq+Gex1<4be^AvdLq$=-9q;!#cs>)XX-^jhCGscMt~a{AW$h)zvwrhTGFyc8S1tUgDDb|Soc4q?^Lu!Pp_
k~<@&!I2Fv+;>L(;h<eSA3w7?;>=1N3pwVmre#2_1l4fK`E3a!uh22G>bc(4DLGi~gWV7Q03QS(FkU0cDtAcglce&7<N!XmW7SKP!E9;nLBfh6O?5p`mi<=bO*OMm2S^<=Las-FhDwna8I=+7)78@VClrXG6h8>y
R*?T_gVij3?N>UB;-Svv5H*m6MvqSE)aDt)BLQzO7x??3Fd)i-mhFp+-Tt)>MbsTg<u@o3xyxFw==RrM*18x^n6&tXdlG5J$%afHK&p+@QJ}55?=Km(?DC~Y6<4jQN&MMzR?uVkj}i}F=M75&w0E$bl$?+sKXO%a
g(rmAXfte+<RD1XONZEs=IOK=DN~KSI-~Z?xzM7SV&s2g9(SGD8rjQcCcgi@D7Ii21dqa%lQ?r~g(~e)f>7sZhA})}cc$LP7w?J4x*ZYWVBA>vU`Y<m{2k8wljms2zaNo3cG*vuJ)LehrF=5E642@m+|vDfN0%LR
Z<bNFxwWFZ&5g|;2uxd~!y-zI=p<`4OX>ZcpGRZ?=C5wQ!-aK$Fl(tbF?;>+k<zr+981$Q41nXamSa7&9{d06)~DziKRw?NYFnS9#bRd78k_=z*mAFGUSmd?XF2_=?hntymOYTmi$_zEb7Kyl#O}^!*c~INuba};
+N}>c)CtVd{eo2Lin!r#&8=9GbInn9z;3zHsK?f)YtXlpvY4iB5p%NzfUka}u6xkN50*f({$F4ZE%>u@kU*$o3I2g?a;|mU2*COKJo2@-RCa|V$ryo=m~G&|QujDDkna+gm<u*fU2D+`Sllt^64aR7_r>^cOi^Gk
6sM;<7TV1w%^9*7!?j3cp?G9Q`+gez0M$x(h5{sZ)pe={g&W+ww08MLmz5Ia%3B>nf8%7BH)Fb)%K%qWPA^R%eIbG}4eWg5#NwRK)dSgSkm^69IY@Gkv|?^r(ySzjbe(HNgr`J;AMyv1fBAKH!il>3Sd((4#mbb6
-7+OG?s2kQK5<}9ucbOcTc34Z@I-n{#*OFe7?x5iIEvxR6ocH12yy~aVgqc&fxZ^T0Uz%8?P(!H9wO`+PMhi{c6k>=twt<UA|W3AE>qHdav{qvwWeUw&1R4eqfUnDFDRcShn1-VtMCQ4L60rco&hb7&Mr2C1dUnf
2GHVr+DBara4#88DY3TOATLVwjBtND!N}uRXq3n`^=+l%R7Fdq40L(xx^_3I@n0|*w|1H8QuXy+_$J51%W1<ve?CvZ{&hq&B!9fZmbt!ustP|JtKFLhnOIJ+2+7-veyCY74j{S*qP`0HI3$RrHiE(ZE~3>_ukmKg
^i)<LohWd{YBp}+80OU(g!1Hv#$)-)?ibsq({adjFD`eS<2~axbp0^*SFP@7>8Kix)|q5Pm{tz3FjVmW1$*DHi9aBg7$}zquG#ZD`^?0B8za&F?XRLJU3Pw&Xm8UbxGNg`{1(QX%eu*)2#wL#wUHe~4(zHlBA{Gm
nlff=B^RG?eMtxkoG_mVE4KaOfTl)yLL`r_#K}Ym4zL2aUK!nxc6~+hl^5IlrpTvmYBORxF{;HG3HM$d5^JYmGjR#VNladi1BDH9^e3e^xHc(LwzW-4aE9f96XUCUc&9v16gnvk+FS-m&D#k(2rY~yG1h>c>geP!
<^UcTUN9ee0#XSi6W^W*HX5gV@Fg0i^_|cQgNHFio7Aaki!&Z1{-0>nGWNNt2th^gDZKa-33bLd<WP19xOG2q-(kX4kprOnV(Fn%{f16YsB)Ojq%c~b>D3Z8Lh*{*Zs(%5Z`HS569)a7Vv0Dy=5Rn&#FQ-3V^B_7
Mb(u$9oiN`?DLskWwHHX;K<<GU;~nssm>+y`x22zA_ZHq7?A_D8luH9_tuAnIGfmFBlkpjim91)J^iNLnX+h<E!qnCv*aAOit<yJQTmx>797{lzj~ZW-ihN|yrcH1aeQlX8c6#`+b;%Z(i0GI0H{&Jmq*5u*A_fG
{%pZ)YR-mFz{sHGwI*!p18*V);)kk2ChO?h+;AQ*&{1=>unrqciWRD#g3E1^J!m{$*V@-eK|J-pGP3>IKO%g8<iucGex|`$(ko^Nyu$OgJn-n52So)lg!5%qIh%c~?9)H7>;|O>z#_jnGcTTV`uZG@1s}@bhYsas
ZDSlgio`&nn)VvDB5BiuT}YN#sMz{?p)%PI=$<=KfVoI@<|kbj7k*_-2-s|(<|Ol0n5aVxIi4a(K5~8*BO&7uQ(_q{{Jf@%=v`L3gF035{FXaH(ih-A%SF(1xaGvu%AxP5(dWRXjF6Kd{W>_qGj*1l7@54a97?ut
VTXG&8=u)VoDY^^1T)Z1ihF1#r+>{33`{k-Qh83ZxX$zO8S{^ifpT_UFkATm%Q#qJVbiv4sY`Ee4Jw68qL&TZ+O98G@o>GMb%Ai-2?^Gnke%|Y$j8mekb9gA@$lTg$fk9UBv(+O=gpDB0B#t`1J?DbM#H84@f!C-
5mN~B#($#vll*qI+JTl{wJcYC<>J?ho@F&2iDD28=_|0Flov=2d-GI0*}8Yfp0YBd>nMEW*K!*}CIPbtt@%{~4Br6W{@RNcA`p8>bY+szQk=`u10lBST}>BYwaRz90O-iboNydd-Eb{;D(Es*0@S~V&H4(&rkpjB
swAf@PU`@)D8rRmnj4{`MMbx$nzAM~29;_tw3#urk$B$=Tw4&|FWZ<u-T#BhLa{;u>a>?>PKEaOd)6r+z7(q*o2#Aq0CAM)PvIIA6X6>o$dZVK)N5yzqb3<nZyK(yCsh7Sz+URO-&7{6DPbRY;CBj^MZrM7ujE=~
7;9?QN25eqRLT*N4*@#`c{ulK^{j~TX2>7#Z_px|qCD-^z!g-&=n{s9Hy#mPc4c>%4Qrox4HvdkOcl;x>z?2*Q1H=>m9N%O|Geix{qzL!NO9OuNU#l%Vyp4`t07INk>+4j6)41DXGWab(lsy8fcv$V4k1lP(b>n7
ce6ZAG44Ji^P=M-%>3g55pe^(YG%dYOJ%>A)DlkOh7?n_s#99L^>F{S3v8&it=Yu%bcqv0)M#g2boBu&#DjC#y@2NFp*PG_=ap6S<dqOc%4tVbsWQ>Q06N!$$7eEVL-5cj5(Zq7=E0!N+62#Y)5K(qUd4vw=xBDM
0QmA~hK*u)Z&XbjR=y=Fx*#s(!8=y3k6X=6Dwn7Mn^gOfH#LbYGFrOZDSk}7S18}pQNk3lzP7$QuO)|hA)eKlWKb9>e5a(nXa`aE?}1hdUMI!q%1)dItoBiWVOTL^XzjACc)tY#!EcQ^*s#o|HbH9pitW_+q4kD-
WC@f(sk$dBo(S8yJ+8CrwiUv7rP%_7<SIY2pD0a3yJ0QXL$hZbOFyXvAXZKFCxTX#AobxQ75?e{W^YoQgxzh3h5aBFL53iHHywmG16@inPmxodi-<%Ma{jL^O`&G6a?JhG%CkF&y2$CRMIP0kXjIV-0PZ1l!WlM>
=>Af;<AR(XJ1BGdy8^wj#h)n()_rjP@z&cVV$7U6qNbtMq;MO3?c?S`4@>mHye~<WDiO2EI{K^DC(7|edlTuF*%)kBEj93klxHH^H_TocdohW~XI+c<9>d$4<zMTAi1D=;2Hm=&-?|KC;cZ~(yA=U>i>yfxd!M2t
awx%GKo;zRkKcJvg=B#D*Tlrm5OBOkYyYv&u{8lJj}-oPEaua)4XXx2b|><H@Xd{(Kw<aeQEe6Qs(xgN1f^ukHZ2UGDx^0ftbWKTQuvHKA|%D6E_pCYW~alFD)C>0x9%&4fIVI}=KqY`^nu0r<`S06$8>Jv=Tp9$
TA{P_0pNXo2)5y>+P%5u^mw=7_4tO9GeDvuCr@Rr1~Wf3^@K)@;UHE$s)+Ge+jkN+Ly1#eHVwj_8-*L1=x?qrZ>^jR&|yOI5%(W~)$5vYUP?DduKD*n2r{K>8v&3L20zDS``||UsJGR>RsLr)Fjb)EaiFpP)^Utl
HB)%WJ$BCRg%}F`?s0{{WkFeNzleAxu}^nsg+nrZFMR83N|=Y70+hKt+bS;<2YTw$_fh@0JVB)+&$L4xcYz*U;_S2q9-P48Jawhi&Xb3gsh7*BiJq&F9<0BYFBfiPHtETO3;CU=*%cAS2zBhUlXrmn>C}i;dANyY
2NI7af2@dO!5mN<1^MaYK5-k4En2qkDfU5{aEkYYBb^36mZuA2JNs5ngtc4>Wp6_YrSfAYndlr?QL?8$(wtIY9O+AssF;G%tmCpyGJ+$=xW|T!+EmQPFp$ZT;mAgX?%vtu2Ay1#oVui?-H?hx-5V$$X1U9{D{<os
V4SOnRD>%ZoaIPW(<827<kYjcQHx5&gh;vzKyg$r!D)54mU&%KToL(ujHlAV_}wS#^743C76oH)K&dJVPDTU=aWPqsq99S5{hi=^iJXzUd+U(mTUI3Oa#D)f{;8Cwb-)v>%4TwS+i+TYYv9$Vq+%obC}Yh}ugyL}
gp$v|XP%m(T10miyBcA+`dD3*CX1soV?-~KE5Aa^z+9P2lubila<k(23M}tSq}Hx&LN0bVl^KinG@o^qxM-$raWwOBp*~40Rz#Ce>b%l%P>rW>HieyU$oy-TAut0M<+jReYLqoORL?uk5P4k_sJ>R?e!#7X{j?Z!
Ewz00g_W-iDMSKCZ8ANr|Ep5^`+>bu2%y5%?xBh2t{DUhr2sLV<5YUo;~Kv6l&%iKsK&>MXtQY33S-{I0C7PfAw_%Jn4RM!Q5Iu3qKM`)B}OlX0X^5(>eS_XK7Gew&h$Ze<fIEt9)))~)D8>)a<FJaV+bQ&{_CuZ
AfsSq7^AS73t(p^CTAzU*4&4$mIEenDaBi<q@2$D1sjiibUk<$NfVB%0S%I!ix0F{`sQpw;F;@+h|Q}EnI?zh))8pqwc)yhy`{%?(>4=NqDXc4KC#3iUTW(9f-OMirrnft=Nx^70--B>@`EYZ631jG5V0ghgC^z>
O)22Pa2X3gE$48B_D!BxB(Fpd0eAM{gP{C2q_$_}Y%Lk!Wf$Ma4>Gbz6c!IsX+cGeONA=AtRk}p;t_(8!kon|Nsie%B!<q{aNu%UMoM`F@vB7lt|EI`0L+AK*VUOO&<NklRNTd2kBIS?G6B$X+eKkpU932MRK?H~
%b9NA0f=6g-hff!J$U%17TV^_(#b*k^LHvgv%J{3Iu_;5CNMRhg~YO<A5a}~2Gksb8#eqniSP3pqzUA!OwoOo<E4so;H892SFIe&)<?3h=^326FJ=kyaR-UFq&PTUFF2N+db<Lr{gU<BnCt+DFk2tke*H!@?f1h*
Y?fgQ2Wg*9N1}a6^&o(iM0qxeZDA_<4i$U0N7K7@a;FPK|2C$htC~%<=^T?dw*CeU@sQEkIRbfcwJUcccSZtd<Ck|T{kMZTM5#U^d|Ir@@-H+Hy^xe=7`<w{gc{S#nG0b1=wnplk-jf*gqMMlP;$@U>Q7Q}iFRT=
%7vp^{w!w4m7Xdci4Pw33umF<*E@EQ^O{oCXuc8RoYhIUAFjtGYlymkbNooxT2^6L&gEj!saoUS$On^~0Yuw-V?GUP+?llx2Iu&3d}qWqPI{IfFheCQc>IWO<h=Jlya-eGy?3u>e|~s3YkfBdUAP9|*P3SO`CqOK
h&)Y9$fG@U)uVpQjy(n}4&j09m*tV79s}l@Vw-WD(fN6F=jYpjqI2=|_<j|R&^WD<^5_NfoXA3uc^FFFZJ<gI^x<%aT1#avYCoJG7Zb@iA&*f%1^^k56O_HI-xU`g+Pg^=*?^#CixxPKFU~Arba+>xRz5MykD%FB
8e2+yRg|>XjlEI&XL0u``UO6c=r$X~gU(8%gI$_x9@4$a5Gf1OtQ5J}Fjm+_?sJ1fDR*ro4VklMnZjDZzg)xIIEV6tW@1bPY3h+??XQQqFc0GR=9<S*G%RdB-0#GH>%7KTdM!A|cnDJu^lQ%O9-cFcY;k`Z9mY(m
D>HJyqWSadpyzN+i}>1C8q}zAy6X_8hL+n9SjulZXS~hHMaQ`)!(&|J9O*4rh}zkXH{Oats^Npy42A)R)TR^8p^pZkCqRkpLOd?Mr>;KZoIHKrA7(>~^6z!j<3G&VM*d1l|J~A}vJR%oo=7oQC1<A>_&UIZrom_?
pL@v@68$tS1EpQmm*t%&s-2x}RLwf=Ms;@mct9GXe&oFN&So|=L2!CzTH{6$Gjd5?7pV^g8C#_WvZp?HhcuMFB>HoKjSTSBmNz;^I)Td+8_jQtNjPUkm~|~&9|y1sft^K~RR6;tCj(gClpD>?=+T(Njd`Eeknv1=
#YMi+up5^6os8mg{CIrRhinH-p<s=I-$-+TY8pARa}x^1G_fAy<=XqD=6pN|nGjU&(=qUIl}Z_Ze1t3_j~EKtc$K}e=WKmRScB#=TK`S+p9C-`8dVpI^zYJ7VkT<zQRkJ~KZ!yaswj7ooMt%ghHOnO#%LX9fuccV
SB5Q1@`Rl$W|x~exy1a55u;Yufvh=Sp8!GbN1!ij7+ZL0u;tdERN;X5V6+HKHQ}OuqnZE93_Zv3oZ~BIMIVO0|Ko`E|5Ghfv`u|Q4@Y#<08%Ok*bVCUBxtTBgpV``(i#-5H+!i)Q~3_ruVFi-hax5`w@f1x=vjlQ
gNGtC(j;9jiwOjpFiao`z0Xw2*hJ0LZsKQ)SFj8WErvNvpUggzxtw1pKtH~jz|jB>7vgY>SZE|gAQ7n`!Udz#VHX}71-f!WojavCc4?)OJ056<1{-qtu)2XZ+_N$$v&&GS5vGYeGSY<DUcJRI&z}_kHGSW(`V0nn
ok4soD&HW8SZBk3E#~}JStU`S!GKIt#c+u-{dr1xfQN#A!wPugR#b;1vZA~6gh|AfOaD}S4=IGgaTTk!HrNRo|B!m@U$Phtq3+yx!{icXcXuw+(fi6j1Y?@b6tkLu)_}_1Ij=?-`yj6~%tXJ9dCZ)UdfvEnB_o+C
mSXAxypkn;LP|2}*;A&_EbbW09U`^xE|?1$^n=&20RP7wz3pd&0>GxmV%H*hWS43pMm?<WD~E`3ESiY5bPNdVr-mPRKz^tUhIx!QTrHU1aUL7N<}T@gZFY(#IwlUOQHjVyV=!t18c|=>_GUk5d9T9X2_X&zjp+(Q
VJFx2^Ah_pyQwMmvf@w2I5;@g{7hUOW2nJI4mLI+?E|{Nbw;>qmpgdsaeLsS^E8NnpxYzCACXj}0lX?9GX6O}Wy5=WFMR|BcX?{%naetuD=!?jBq(eghDIONzZmV=R|AwTK3;!604E7isx((8Ofe{G7@>ZS3g43Z
560lIBa(lsp~mUXA;aAVyd$r=lxhWE)i6v+_mqbm)<}b~{CEP|VTQDuGkv2UROv#-NOA6vT}#iZJxl^T{+1hNENvyU!ED;QTPCw~iOlj|TIW@yo}gf*k`kX{D&%N3$@z-8TcFpFRaI#L;_)xKe`XEp(N85mVaX0$
PyNwNN5)RKtiMsCWrEHycu>ul16JGk{u;nKcA{-}cR7sGiaD&7L>mF-ORk_kQfEDZ4<&K=xqx?bw$`4!`g0iC)LUKQRmM=_&&DFc7cVH%WGo`h(Noc^H%^g=MIj2aQ=^CWO&l8&(459Z3?3oemhOYsbWXZ=_U4;V
5BaJSc9e*!@#rlPnlAJElqUa;7rEqdVUkTF?kLX;biagF51CLD1teL7dB6aV1)m$-ss*I<smmKf8wfB{3b&#aB(9Jq4j2hK!}>VD)bh65nJemYj(e{I8WKUB|K?khG0T4SEK+$--b);x?k=upJ(pg^m}MEuqpOnY
Jx4kY<1V#kV`^LweQ{VO<l@?h+?`Wgg&B>1gPy+(TK)D)6g2O;mhQDx;ue}3Erg<isiyU<D4PRfgyK{k@k9`!W@A~<nO@m7JKRN!6%EvS6&r#Q<*&0*8)>NyN!F!oO!nF#_d3;*2is)7vcqw!lCz{M2b9n3_9$ym
gdl>{>e0b#xa$gl9)PK(FXqnXX_D9J5uxxtQVn>hcP=gpsI8A(sNGD3vq%%xU{a()_Z{fb#Cd4kmI<#r?xBZ~VVSTq4j>YpXX(Gh4vij>g8}O$g&qKxwPgC@&ZEdz_d!e+UiOIlwQw$kqEV1X!DMN+P$SUEWJ-N_
+`?Bj3L3){t-nJ7;4eu~@Lxzs=NDv9zmXp*<gtqK0f?r&l@~af5PPq<Nh_8cOl--h-~H;VBmjCIzL92V{7NV|Yd#3wU0#N5QN(C)D(K4W5DL%q;t45Cy~+T6VEdS{__&j118;3iW@Hk7#N-?`zG#*~(TKG*7aJaW
)fsgn&k1h5yN#>h|9=*HohGo;g0a96Kh88*4H(W@CPo8Y6LcbpmT{ae9KpbFj0M8-ffCyv1<RAO*fy(QM*!4CBl++x0M)`2XA%6l%n+5axW)bGEo3^zYD3QJPGa7c?km{9K_6a=K5yw@PO;AwAp-cqpL%u-+$wp}
th{_6oP3;)pWg2@)()^JZ+HHEpD|=EJQ2>~Km=z)O^yaOtQ^uc^?tO|SMNJ9R~6|RaYN2w%gr@Vhe{nY3WKtkstnL?TKKyefs~92@dvgb34C%4;8VrP_zj;G2gW^0Puu2H+3V3eaHDBmktYD8B+*~5SiBLr;bUVP
2#L;#_pzjmv2?V>y(HYghy)z%GZtDm-<M8?4<OR?093NJMXpg9V4Jlab*bNupgmj^batA1(o1{gwTSj8t8H5c6<b3;4524-iU>`f8y$a8PBDh1Q*$B3isam34oWQgj%;syxUI@()=^I5*sL<6oX`!b2X>NLJ$HlZ
jPTH_;KFmK&1{U)POrs%*-49K$bRRry}jipk<zuf*Bn;oB}5dQ`HkO~X~Jh4L&gEU13>pxi31xZJH#y1-GU>TJ&GvT9hutZtHg=-ceA%(ylOLRxh1~5dnr?@;Y=ze7jGA9NFo}jL$!ocBNkJ|=R^L}5k*{BVjj}8
1Vm7Sh91^H+Rd=84$GP%7tNi`=K-lR2u>^?)<xi5>ADOzXX8tF*qQk*y7E&v`uFd<)Jo$HNfX>mH>Hr-a4hUfoYHio<@Xa8@E%@%VD%s-Gfz<~I3f)5-gi{j6(V))IO#>zWDcp)D73LXbB#~{QZO^r<mRP2j^y`i
0u6f}&sJg$SU6SHk~jsE7NWcNj^XNq#kPt#lNPFcQH^9{R~eanL|U(Wf@oaUG+Man;$ze0fUhmGA4>-+7VBaOj05a{cUX6nivQS?mRu|$e!UkujtWZ(CiXd?Tc;7o3*L6hZ~Nl)Wxn)LUp8@pu~Ms`?)wKee{iQg
zuR|O0yNxF$}3M4Mmo3F!u<?C;&Ip=^}<~}f4h`Kt-*QQ_1rmzMntVsh2}`QOzUkA{9oD`{4?|;Cs?F^^-<#?#E3c0fR32$40VJe<tn#x&4E`Tem&Q%4f<zufT{=ujdM$!_>d4fwW)E6Wyx}2P(cTLs&#VCM|bJ^
PGA>;l#f+Llhs`W60G>brE`-%3EojZ@M*21u#VfiHk#D0zV49_pZ$;<dV3zq=&2n8#Ke}8;DA&A`!rF6=j&wIMbbU=LIpSKe?x+q0$?ALV~S?sNGeZeEXGAoSDqCb%++qL>!UgSu0RA*R-aUXvN*VO9eAon+_iql
JYtr^_xukB++y+zDUhQSQ|D~rbW*0)hCUMn^WCKnSnB5N_#$p_#n*NE(-TU&nyXY@v#qr25rRH;B}<B-=ehBMN`pKMog}yl`n#DN*f>y2Ay~>Dm!NL`-B52k^rcOS4e2hDbA4o7m;^a28Rub82hUVguEH7z{U9w;
)E;yBiht)hvs5^3ww}X)pwGi(RneH!jrTI{K`r^C&`<1|z0Zh}dB-6+4QqM{vs@1@<?zk0M?m9aEB8IlBYA&o2LT|!hHLpy@qAv0w{u9wP}eecK`OLx$ltjKwrH^m?0Kk_3B~M!JCV0+6F(c~*4!GD%HfrIOkUW_
_VMO0m{2F9Xv|{5^|8i(Y0_gzKVz1xjLqUseG0N<7)AZ5*E$ks6(=n#QAMc9`(|Jay~#xX6|(I~GArp)s8{I3gLFs!$kw<8LarW>pANc#xXqs+N9GL_dpttqDs2M$5^*B7r*Db-e6!d5lG9Yb%mj1*c7CsL>R3P9
MrKel!#$(~#c_G)3emBQ;k>DNjhLhSfk)-p{ho;IaW$ob<kY3+@|#S5!uXVRin}L4cywTnZLTnX;hc7hIGfD;Xi&Jyk0WpqqJhSWa<2p#a3Jikyu~TnkB-TQat@SjQJvC2G0j#p?Sf;3{xrVheac^W0QrBkuR4Iu
B3v|zg~^5BDQ{+y45>`0Jrc|M08h}NL#E4)POK`%8gYbQz=TFFe{zAA=j7WOgR3xTTnm_@A1~Od2)sBr2!h;h{F^AOrNRAar~jL$(v)In2NB0}VOCcAMDB^<h7%QegO5UYMAf?J>{@<!0D?+#NEqPG*e>YN&R;;A
!_(vwUFNaR`d@7-<u;Uv*wXORAMJn1HSIxd<~6@&9oIEzzj0cd{q$uiDf(;OG<OlNQ!X1mzo1&8v5?;cBebC1o{<OiI5Wl0S^(-^8dU;w*}B-A^c7kX%%Yw6v!J!KU{eMzTeMtYQI9=Kk?@&{v(t?WBwM=A{A%UR
?K~yUT@95vRioT@b6h4AI$?K`+odbU)$EC;JBXr2Sv{+xbiWgw)DlW1mp4=yu0tjIe96z??eLXalLr&?{@bUSklyJyz2a%EgV?|@rd*<ZrtFLxx92_R3eG(XmW-omysI|tBp#_D=-3GP?1CRZMa0|Ev~D!?mfhE!
`jYNf;@QRmtXRUeb>KLN$N3IDovr^9%7{`=n^9ypL5%<MDo!_*Z`Axc>G7`dkr+X;(wy~76z;Be<;&HP5kZAegAUT`!Lhl&nEj_@FR=jiF(MBHR;xfsfmpyDPKiTY100?^Jk#ol{Gnpsv@^-wH@I-Ni09%gtL0<X
!du}Ogd+kD@*-ujm1Cef^M}EPbqO5J(zfBQ<Kh&NjNXQ1^)GXgPIr~hW{lOvogiIvnVNc3Bsx{rB(&~M4m4!jpD*7_sFC$NPohV>bU%$57Ga43Bm`}$)RTx$7)E`LOJr>NtCchZ*#M(1M$QGDpl&Z^5jO~sircM<
cBD^$8z50E)*%L7PvIFDII7bp+Uiz%eSW8#2*Smlbvb4mWr?x>(F{x1`PTBn1<7-rMLz5v*m5{vaG>-+zm4BUA!(&0>f3Qj2o0rQs6BJ%vjS6JaidSQOwABn8%jTtM>u9`Vq%g9(mDC7irl9k`I-qj0G{W|#)u3Z
EW`4xU0uL3_Da!@sdnRNSYgB%^X6!|%&*I4p18k|LM>jTl(}@wb4s_C8BIzL?_n~)E|b@2pUj+vp+&e;ruX8!$LUKvlC8q1c2kmR-puT8%uTtM<~1gTo9=TbpB+A(eCx=r>}n;O7s|PL{+Df|?uXCBF!J#+@Roz#
6qC8P*CBEN0`+*lSoa=sfY-N4DSX6t@fprbe;b~wTmTY?1}f90U(yASxLRagsjCD$@w$e%{ihyDYyeZ`Ke+sz=}3SM{QE%qNokX5#_heX?w^jIZO;vkC6km_#Y`cDtd4Tgyf;?v%7ubfUNG`gc--_8e7vSO>O1t|
<?tn|{p&r#g3F5yFYTkd2V+3qGz++V^A%){H@A8*M4+a0QuP}7dk%XXhLZp44HJ6``GTffWSx(>#pmoPVYb*`n+ya&7@I%eS@Fw!=EUx2)SvrBc78+?HLK&#+)ee?0E2ggWw^~YuoB+R%k>}Hybb?eA1fQ%v5641
IKD`G1vaD|g8Qh4^hU+(RyrJnZu4~m6-A(l<xi$rAlr@&wyqw6=5M@39CPqEK!;$n6%{F`$_j3+N!dgTGpkm&{ngv8P*cSjwO1VgY9uQkvO#{Qx?2Htty+10XEwMz3*tE8+?~*#H~w9HXp7JY_dAUMKnF+A#EKP2
)o6b<=62T(OG#x7?IEy4b9sC^{2)}oE~!Kjm31w_0*5mq0WD90stz(6n3NB&j!ema$j!cVv;3LbBqH0*?YvTy5zZ2ErA!Z0yN|o%a#nO<uG}p0ZY9UnlHC>FbZ<%kZ=LU&s1fP$_pKL@ZpVOrCZB8Y3xG!q36JDG
uk3|63zH0_B=tet!0;+}5EXPv&+T#v`Jw{pba>Pz2Ki+4*tJgxmmES{IHBl+fi)#JwEiC6^+QvmWpzE3D~_)32lX?R#h6=ZKE!JFLWm#9^8D#IupFaR{d|tjQo;;$@=ZQOS9MUot_jXvk-ba;l)NN}nH(V=WsI$^
YIz$A){Lj5w4lwP4s8yL?Lg9+WXk$7Mh8#p6Up_<G3b?MxU87NKG%doAGs0nGO%kVAaSVsGqQX?84m=JMAfKcqTWunl`|p!Ms8VhAR~HN3r>5xNawwbww@GEb|Fa}B4Y^@iYMe|&_O6{s1YVBF5y@{S8C#+r*IB8
7mg2}gEk{RNdnfI+yY)s=WVvt^suVWZdWCV^(XAqiVPP=x(096);u144FIh?a8fi4Y!bhNG6lN_q2Owgei#%G6#WIK@`yuAR4uZ39;3^SZg4pH@XAe#k)(LBQ5lFHos7p?bLTU!Mqdi;{WOf)9$@fxUrX*fgKAGr
evfu9AEdHGbAX2+P9);{t<4IHttHjKqRx^@ur8)wLvLv#9+?=GO%{C8X!@YPy9!$mH_xpU@`Mw>Xi=1+p&-(4kYO3aHP6UNTJP~kK>cGauAd27B~6fKqkt-wL^*~;1$-Sg9j8IEIfC0+l*l`i{G%Bl*~3L)*-7G6
`6n2i{pZnnqaNZwrDluVqGGq!p#7t2Pa~RX&pEchz;hySUl}Ru@KKqg^bO@fauDOu>pn;h2prOzGs4khlAC&XIplihq)ai}^q@D2u}{5@N<U}SW!)^HUif@u8><udOXRNUZhs9hLa_Zp*q&5;eLq`3*{zkoED{MI
)*T2cRC7l=Z4=v762%2x{a$Y&D}R;T?VNonYxOSR@^Xz>OKr~W>HA0)s%BQjHNjZ^eK>Pac&@2@ypj$`j<LdFTL}}n@1Nl5b>P@sswhKr^mXLv&j-UR#7wR`5IPsA{{{+y_#Hh9mYI%5Ar{`!IQLtR{S2dzbkZL+
`(FGVAu6EGj2L4Mp|%&W-Y|hfMe4qyyoBXvAj6*WpVN2bfg~i#&Vidi-*v9NR*u(J);getH%%?OjXm{|Xkr7Qm`DpuAi*GS6g4JyfzKZ|<bj3&2+%mtgd9U?IHK?R^qRw7Wao^wvD+M{juh44MnE+lINpF~XV*>z
U~VhT`!$<>>*&wloQ49<0=Z#^6Jn0|C>Sds4B-IRZIRu}#-H=`WIlep;*-tS8hXt&i<7JiFhu_&TCt|TI2dzNDl*}zXsYt$FRdR%_Z|R)%T{{qQTuoU?L1C*;l5AVdV>7eVk)EVKdf&|;9_q*W{~(P&rha{0c7dA
7OboqJBv`m=w?b=_#h)zm<hH%)^9}Ppb|w7$u98*|3$15b|T3@PwtzI3Xi9Ytry9nC+dbylq^T&R?@<<Dl&q~=q;BLw#H;d?tGlHJWbZ%2xt4>p|^9J*?x$=X&<T|%9kj|YpJ=$D3WbOiIR7opJ*Uaz7hI%HJDKu
;Ww>lp@RX$U;qYejJ?bQ=x}f8#Z-Azm%@!4+GAap61?U4_0#+&f)<D5;^$T;uCpvWFSi+clpy+ASW;g`iS8b{Y^!#sPGF4DV)(a+vx1zdZiRux5!pnh*ui!6S)MP^gCY+&^t$U(?VJ=t(A^XCz$XYA0Jt#apGT9=
EGhznKDh;(*zg(^UK*1yA%^N2vu>@-`&B!gzFG(b`MIA&P1@=mncKH=k^Har#M<c?-_!lEjvPBh0BY8Vbmz4X1?xmNtEEs|BVhN~!WkVqBRY(K(|!^r{LkGO5O|T1)PF90Bi1OtvbZENgcZ$L@3)I(F!Sdu5W_P7
7ZpSj6nmrbboH+%yLCgQcbH(tbP5$nSN2XtO(YvP#XkF=GAD>sbcT~hokAn5pD=B?Rs;=F*sC8;<0l+qW`3_DMS2&pPNq^{0NJSOe<df11iLD0M>%P_!>|9n?y6fMm|i1v&2<=OrXf(DwIY@Qz*HC@wE#|R-DK;4
$||4Nxt^6qH>j)~8n2fq%z&-}^L#D-=_bFCeI<9No}2Mp3r^AWW}_h|lyCFN$-h%Kpt)k}uP6+&K4m+BHb<WTy<wNMK#JTfTjdwZ(+gvma8t6DfO?}A+-LTQL7WTX4eF(zr^Bcs3K&QxKdbFjOO<?=aX{6UfjQi|
Fa_5yu{bL;b*y0F>T+4T7H9nW6l`lI0R-*Y3z8I6T3izdA;LVJ)mwZ!pSIY@GG>PJ#!QYMi2i);Ot;sJNawcS8V>d3|7t7a#vw#RG_@^FVpWZ}cGK_>tP|;`#Q<z136juZkS)6O8%1qtQCLsqQb2(>0r*B({co{9
L6YWl&sTRg%JCd!C?e{E(t>_7dw413ht|BO-@T?C37==B{06D2@zjd<T4ndXK?zqZnSPx;{URuIc||0-hw*S)UI+@f=ldfbG_WVen%!=A3*IV9vFY#9w+Av`@Wmv>`v34Y04us$T>Y6ep`Y`Fw13tAw<sxm$wMYY
!7mUHI8I;>a%IZM7cKQ)NdLOiJ5Y`^l1%byZeS2-aMFHZqUgk|P#-T;PTH2;+6i)=*W7h1q^yPlGEIA?V1rFi_%RQ#*g8`3hRsde!<u^(-ETI7-+82$s9}#pO^x^8efxXZ$1GAmj@9M!DrVJqg<!bF`OXHWDP{BU
#9bdj9Lk_P@O*tNB9;LZ9M$aI>&#JmgI(rkd;;qem1#i(<;4kSpYIX<AKvLjNo%l(L_SVFZfxAidJstTpo|u-+BCeh*eoJ2#E9a1cfPh7Gt~V#dCgxj6QLE0#S{JOU$ak_|0&@^y%SkgM<c60XOFj61<4Cj4Q6;A
5VJE8!F}V;*FDh_H5ZF#ZDg6<+e@<#Jqe#_o!>)&sr8H5!7X7q6?2K%C7H>E7Z*>5m))iJ&AV-f0dL3a-<f-t1=(G{QkLd|E<9XhRQeJ+#%>@M6jaPcvO+?LZZx=Jox*lZt{|G8>dGQ~xU5_$7@mM0Qoed}$Za&T
gzAcx0RC`2-wBT$(V^W-5l_V-?WZ4EAL*~(@Kb9gsVaInj6jy+pdy_DvJBo%3e>3Z_=Z>(95nEb@P4Z#D7>r}A~?P_j9tblKijfxA)DJ**|Q@dIhQ-9f$_1sZAm?w<y!;e$Cn{b-dtGVF6!Uz9|>E>fe+{PA>kJh
j_F1yI8Cwpn<0fc|2N~iPem7FHR(b18`Ja4O`-AOZAGi;CHJ3inf2v&pXrN}>j#U8DJ7Xwgd~O{XihDD{Mag_^5~j~_Y%}R?yTN;M5N<JcI&io4s>kN-gqGNB!m7Io)D%Ag4V)`9>D6p%r2O$NIQ*Le^uSXp_wNi
DWR#CpCvEL?`59xCqZ#4C>EaZR)T7>qfY2@QoibtN(^JR*35dQuKJXKd)8d=hGKf`rkG|?esy()Vgv2PALqfRgTF0*54jWH?LoPRw{Nx6%^}IPr(HPq+!`bZYqE_$PI#Gg^-(jA+p9EyLQWV1rqB78_O=gCkvWY^
N#*;uKd(8r)sea9O`GjodrLth1=%AZ5jEujtrt6gx6dhs&4@aH9MsIFDEvguUOG^Y^wer{p040h49+@uUPSHy`k1nYe9*-B+$OK`dPua&7K%pV_exe=6!>7gZg@c%oc3sY*-v=AZKdpOE9b3m?N=RK-P=nqvRc^m
w62;8s<+PG#C~jOJi267`VKBSpp0fxB(~;UtTIq!tO&rG08$cAJ#=Pv_DiY7ZC3}=DRiabAvvczNdxz*D`jJsQ9sQ-d^GAR9JU;I>7a(>=n#j$!AotL@=DYQ#~y6`-E%*+@yy#15IMJD$H9GHcOeDQZ=-J+X)_t;
;?-3h*Yg2o8P`9@HM#$TZ_PsZ#^}sYG_-7_&iq<(Jjm)Abgc03#*jkq)yU*Z-WsH0gtiWPbd*n2Y%;VujzAc0;X1ay9thGn{+wwmXK(fO5j$hu$w^&h51qI5eF+nalR59*PzGvn%<`JZpc$H$t`;~J<QAL+KKPDW
WNf_FDr<CpqOL8(zFIP-q|WbO&mch;uRp8lkKy5sMTh<Gu{RO%OCv4wvGv{2yQ^JVhUi!b9))QC)0KLE<9j*(eUE*h2#jT>K_StzC;ipCg-NRui&r7-32Uc;u_fF8<AqOcbKCp#$I-*%$w@_tA(Q*XC#~mOh50~!
$XH`k9QG6fYAB|*kw^->j5cPJ>}EqL7mZ0=HZTCxXmWtgoaOKY1TJ{M3dk<U_JsO!0H6wzmLFs3Wo@e^U9ZXKxtEbyXGg)WGZ~JLL-V(|FoxVnvhECyYYgtD29T!qQn)iRP&V$G@*I9>ffy<Th<S9dI6%hP(phH}
E&&r~O+WP`3HM*8{m;++RY$ASGf5BOeSd}JE8#3MLVEbx&yr=a_*8Q{A9<DeVIcyRY9c~;g8QdIhPe&z|Ib^K&%3p2g>5&Fqhob5t+%(qalcm=wPOc$mFeN%n{mlog%y+6Z8)wB&S-#2?Brg;rYPJPjudwO=+Z90
&5VZLM6l>g>V$my#Ktg#px&^s<RXmzSl8TcRPg#@v~V5`M-cR6Wkc0%MM;yM`>%TspLJK!`c)y#t-2^~UfiC@*uDwkR<;6IfC#!gl2U^D6z1XzI!1CNNYGSdVlviV8gkMWeh*~So))>o%X_)I4K<V(Id!qIcQqf8
d$%ng^(DR4FlG`c@OY?Lz(K0S^!nCUPK!gwjATrX3?-Phm({)JO}}{6U9<!F>6~S;3upK5-5+}q)9>Ro&17{ID>wObh2g_fM@^4o9r+<}7F3urYI<nQQu^9#EMWA^EFxS8h>hIlU>Md`Zr)zp92AP+14??l460QA
Wag)o?1m(?aDe7q@h4*`h@sh8Un7rU0b}K1sckPwe=srC0n=z$2=Y)i?kIFuuAn4JlI-AMri_;KY}_d3I?7~6ZosxU2!b?hT>cUc<{iOC0AWDQQBM&Ioj1Q@TRZWyEd^C2%X7gy7YPlG;TB$W0#M$seu1S_#`HoO
lPEh;5y)g5a4uHZ@iQgFFumRY;h&e`vHQ(o=O2j`4^8o3!Iz7p*Fh;!<Gb5AH=ln6jZ5M6A#JajSdzMe)T-+6vV4}d6#Rr*uHG&-AVb*N9PBcJ{2JPFvi_JlrG9#LmI|UA;9^retX_b!z;-~Mkwr}x?R|p}>Git-
A>rLW1p{d}A!fJPj~_4?f@l&bp4dXMwi51O@{T~H@<=E~9*l@o<{lQf_3Yrp-qhlzfLfL$Y`Wi4zJfqCKgFGSF&iJy!ABz*2~Am%!Fk(L|M^ML@eaOLAWC9rKnz`y-0+fMXUGFBA3E&pmR{UuSaB6;gYhM-@ePh!
M+<$U-xrIa@iE!YQw>X-rD>KKje}qFtDzGCtJU+jSsfYcLW;n?#OykrE+zp&?37BPWX3Wq-^N8r#T<ahc%<mAl4i08+6FX~(EM-~G(WB~*mm4{6l8#_q+0=Z<MqzN{@I-Z7a@i0^;;cH^b-wt>zu?ocx=R?D40D6
w)9$J@)k5GvKS~l*s>O=u4I5m)K)%VrabDpqS}T^LeUazxVB;tnJ?XWBX+(*kMsJ;vH3RrDv!#q7y1@cgi6p<)LuSBE*S!LI4)`<`U3uSV5-{2Jm9c6hOq_3O=F0u0BQ&s#T3(lWoZ3R{fX|Adlhq;WX=i$4QzMC
!)jHnrCBp&aT(E0{u(rN4i?Vvbb=;+oL11r!j{Res`5ra+!%(EQo2m)+La9OR4n9Hx|FQMZlcyO$_!${4kg8VSH9=dyT^;E@lP8;!Ho^|<Ed4jF}ua~Lc~It<d#;3*KUB&!bTwcjI`e3NF4kUe8hCxAqM&|)_X9L
oa8)IK(LY{9Qr8opkZ~93-7-#-4(@^X<hf*l`}2T4pSS`mF?!F8ZZz@Ov=I^@JLW#v`_gv5qlVl7*YZrDIAA;ze0)(9WB$@AKSHeEj#4{&Dn=(_2>PK+e;bKcg?LMXZzI?5dqboGY9i?l~T+kVE8_eq?kl9>`X>Z
%u>kNH+erAD9-5qmQY^glp1L$7`)oB*lITXL0Iwxm<&367P$5M(RXj@lPgC-We*1zX$>c}HJt~*-;1p=$`Uw)1hDpy)U`ZNg8oPbN+kO8R#qaE?!>%Aj^F+quz(vf`Z9ph04`EzePm|CbfNXb`EQXehp(3n->XLx
)iWc_LAinJBbi&wIEZw9*dJ<B4H#7Nt_D5*wE+bV#P+_DmfDkh(dPJL&!Lko&k=bQ-|e5P9g7jy*Ka?MA@$v1Uq!duuWMgj+a1U6N3r>}H_fOl-UhB}QruiPs+hD)D$Wv7wC2iC@EC-$+I|pNoMvvSRJN34oJ_E)
#dJu@*!JS6TB4D20JHHK3CU~^w+RfL*N43){~w#M-ML4}lIpe|6jB0KP_gQeC_X~4W_l!MVESTML{doBYQ$oaKp^bmJ`9uwu*?n~7mBPRXwkECkxMV(hc+K+my6>KNipG9594vc2R9|^Iv|L=&M<o1<EG%wt}GX7
Fyp&0Al#5Vw$d=WZ!Pu(QGI#yeydM0iy5Jlb%$RWBlU}oOM8QRB0tyFBL^{|i<PO<VMQ&Wn<Ip-eq^}Z;4Z$ZeEQNj2<F$m{C=2*c%JxhCh|nEx{+4mJRW|)1RNN_LOKp$;Nqf=O08$>8F<O3q0cqhvEeCA*>R~^
cgc<=ZC}mq*swO<Tri+=A9$8_E_5(X;s(EH82Aukj<kwgC-`*mI1Ydc?w)Gq)Q%@HmX0Q{qq!mb>7lW8$DxBm>w!xJEypQi3sFhgJ>#TKF6KNeb2KBT#7LZ|?jy=qwek2u5P%kR=IGB&6xjF<_uZp&J3kjC6$_24
XEO~2<-@T*A+s%?LGLe{0a<@%7e^7H196=#AD(pfkVs})I8OLrGDd0~g`PH=yc9SlTEJiyUcQX<IAoxvtV+N_X3LbKtUB5nb|4VT>n_w50h?p&pDWp&YuO2FE$hK0W-S3HgGhEh{!r);p4^qHh=MQ}R?5ay26zCH
8iYz7K;Y`sVs4TGWSCIwS^&6U(jWNz0`|R)GdEjXdGnmv6_bhI6?NOSBMpPWMH5>uc$SF%_FkZ_o>dlVo{DxE<Z`F+K89j+G~9|1HTz!%H`6Y`V=~{d&t1J8oln(g4I}sWb60VLcb3m_om<BfSE-GgM_X0-n=1>_
N(L~n6s~|K_F(XaN<nafin2zWdZI3j8X~H?@^D_>c%&Kv79vetJOFZfstV@z<G>5Ynf1k6YRIq6yt!ek)(uV3V}yzI(XBrG@<u31k{EJZ24)hzib5vDD7cWo+RC&zv;v4Qw`v5caFlwYvZzQ*3LvdQ$X?p5)#uyi
EpvgsHQX&%wC-7nM4+L+E8M`c6B72ySO!!k(k!bWNFw^~o1V^08I&UE)=>De(tt@1keah*b3Ic3lV^yV72yHlPZ8O*KN*L8pAk$^(+R+#l|NK3E5qIKKkXX>8u*anQfTz1wDOX;#x?7jo>IU95T>pu^uSm~r~WJq
vU*M+4$Mhj#%>&F^3K+({r91bFt<&EXFI)5=Qpo?*QFgPKSt@pJ+aQTRQgyDCSGu9e5j(R5N^;CT0HQ$?y^+;GDbA^2za($gszodchZ=z5SnT6e)6yapIwO=VHJHR>4OoseamNa;l&9bo4~JyBhGZ*qO!gS%*u@{
wsz*md2`aa&EhbK>`dAo4!4hhuo$G5RhM7Gqu>8$DcMyGb&XCfe-phi?*mUo88g4xFKsE|FDD<Vj5%+$)+*-QSaR~@WFQLc>*%^xQjGBKQuxAvtfVOVhRF6tGLSAFOiKd7^klM*7J!-&tqI!$MP>DL`?;Sp_pcpA
A%{s5%op_~^)7nO4DR$~*nWs`VuV<<umpN=rjT+#7M6BYF3iBi6yR{;5ORhtfcB~|)WIHX0L~j-&n*}2BjHZnQiBb?lDjQctrtyEQ7;9j#E!mn29$2d==YW;9AKPpR^lSX*rpI-P<)Pl)OVTu2qy+@r4IKQU6E5E
7kL|Tt*;5OCD{uFlOO@PcbAFHw@0aQi)|fmx0_24sfN&cpw!f4V$xN3XcUfq==8i~4o+sKzQ~f0G8A$~u&`t)WaPH|fF!^s@NJlTw{g|S6Yw(2OCFK4%kmkykx#mHp;Z~wYNXr@`~a4WrqFs~3ci|zfXcAaOw86s
L;{}tEEAseXb^~ainMMH_S8C=l89a~VTliC^D9x2N<qY$<&^02bHbXZzX`~G5*hji2#(k|q9AI0JZ4gUW?BG5kcsFhu2_Ts$c(_N27YYiEUD{4VT_}g5>ZFw9(SA15wqb-|Fvx>U07`h23I+zoaeha>B=FQwLKPM
a^O;x4!5hfkTVry$h-^;^aM1@^nQJKSUTP&rRrM`Ln6a$|GeYM|8W^iLv{5HoGsgxrF~s5YvJYV=W}JYQ;)TM0_NzR6qHto1O`IdVsOp|<ic2?bcoLDIHCqRM!!kGto#_FBix51(U_g3#hjHR!+V+Ay<;mxH>eL4
T}j2E!^MZu?Y#ljU&%R;>_+Z5BE&30Ekxj+uvj);ZYHJtaDvz@C_3JFL(I|YYW9E$#ywK}A+CtKG4F$+i=l}>0qv~9%Gs1Pvq0=0hds0Z*Qpo1XVd!1q*|_EEU*$jCYH)Lthy9*=sq^SW|U5>ynsLs`o3xwU_>_f
ZmJ}%Ze}iC=!&$JSHUqU<r3Y$y}>`pH)6ME@on){gdDtB_^7HhieuhLdd%j|U}l;CUczE>V8YPewD|r6_?S|NNZKe^`p)$1koZ6n1~x?t6LpxMoqgF`J^9JsNZ);(cpz1DhAJd@OxV!MoOHyt8vvG&-ax)Znt=Lv
SQ^~;9Psdvd%&0u$a`5oVPQWPrwgOU%VT++uH|hPF?N|N`y(wEd5I744S#9te`VWy$%P68zP6IeI0OOre2_%s^3V=8*i1O`_;UodJdU!aepnp)q;gI+3jF4>7(dZ^%`QV<D^+<TEhkBL(MxBq6M-h6c^#7sfJ8i?
L~bt5`Ce8+cqHQRh@d?H5I(K~=vtCQQJi{mJO>tv1~|-cTTL@#9nT@jCCLf%w?FIWvG0|s8)bb<QF%f6L!n^pEtTrDdY*2a6#`W&gyztG*i9VC9|v~qyrOiXw74b9=$LtuP1k{sKN<PIV}mvEe?NQM8w1nB9iOK~
_2Ew?#|=U0QGsJ?XES-l3uL6o3YNCaRW@*fuv!cd_C#LD?mGTHq=*vMK14Kl7PGkQzD#f)upB;(Q1a}u5f5ix&o6;CX;~2#Wn)*1z9&7IB|J2)GTcfuymT5m(l!+2ykMZ7P&z{R8U}v67~K9Y)VieBq9%IM{G7Z3
io>3gFiytH=-Y2aKPjjqiUOs?wxgd~e3o&4l3*G+i1ZY?)ZDfd+DrN<BC3eHRCeM~5aNt53^cOnc3TXr8bDktgFq|T2P+hJX|FPm?|+ZO`7Mo6KZH~A?}M!IvBNa=#rbhoYw2V9?l$Ny4v)*^c!c+sI@Yvc)Gqj1
4juxWrhw=GfG&AR#-NlO@N|rLO{Y|u-rGHMjYY3%d0B7eb4}apQ3ls>hl>bov=WXEy3%5~#LBL0s`_Y9z}>38$PUK#8c_22&epbOV+>qyfpSDKi+_Fj<<CK90bRfSt%DPl?`N%@ZSjp8xA`57=T@z~<t%=D*akk;
IJdP%8cyuI72_!{htM+Cd=_koK4Dq@+5#%u33)LAFS&C`d5=FOd*{ztOZ{OT@#~|*>GO}%?Y}M8w{7cJw9nl=a@@dJ)c?*((2#DxHU{3h!kz%g940shdV+K|=Abc>@bqwy4zkn~BVp31KBGxbdBp*NXZIl!`@3~V
&$6vEC98A<1Tr!(&`@HmD!OJqUXTd%j@*3K0@OxuEM`J_;*LV%_C#th>PRfgzRWFd3OxAdp98s-$vs!{<K0=cPlt7tle1~r2bN-X752iA3|@Fj01#>N{5WJHKMaQIzr3O<X8!sdRHgwu5_lf=!8;;X3)6{RN0)88
FE5G1y)luyp}Sh)mFv;ro4?KLt+V$*p5@ISQnvWQ$%GP3NO*YQQY7Z~o^aCtN=!aTMs}dKavg$xFyO>KmXz41$c6tM3n6=AtJzh=Lr<%Q*Zl=|Sh*W94Mq^c0OEY~P=>Xj(zLn+4tl0Y+D80j<a}@_D9m&Sb|}g~
a!HzG_K*^67(E>nKJ8nlTV*{*4`uel@xL3Jc}>NWK{tbUo487Sew>t0gnSl0ZUu6NXf&9Ah61FE@U*rTdWtNdR{b(=I*I@<jY>fiS#6bjHGdOVf2}EHUo{J1tw!-3`>QRvm(y)uqi2o1@0-V2JOUrr9*i!vtOQDO
wEm7&NN%Rto@7u!;XovP(zLj=%KU-CnEUI@T?R!jE2DX1`;)czarZ&H0V@z5i);Hx1kT*x(CDKoZ|HXX<QA}Ds!r%^T+BqUS~{XA-<mW&ju+7J@P}j|uaU_=O&8nd>F?2T3E9z&=l89<<yGI?n~nJweN{-`yOCs~
AbduobrY5CjK-ixMrlzM-J$vbvdTJ4RxIJYFub;=Uwc!dcL5D8uhn}aCCwj?xrKorGc!TSfg`KsYjG!CvDK6Dn}n}BC$_wO31A_4E{r(t0)oB}R2Upqc)se=(Da0|*-ZMT;FK=>BshDu<C7&zhr#QS31zLdWnBTE
13`l#dq4ND>NLpAhQ^4<C}xb1E&@3IY-ZF9(1s}VG+3;5GOQ1ti2PnolX7(~LX+xNA)nA*5UaH_J0+Qu*??mWrw^->DT@)8v0a^q#&c6H;y&uyD7KsofuL+e0-VoOP{gr@G`fl+D8{sYONCbYzGRaj#I@1QOM@SC
uctA2Is2dKbzA=>qOljzEA36WdBqP$CG9Ck@$YIA!c<R3&R!f=41j!KlH^m=1~^i_n8?^b!8)EAq9!V`D)5uIKanqQp~J~XV>u>aYt?Ym$JHU;!^`_YR<`=^Eb@%};7O`>sJ@PF?wE+8&~)7VdSc>Wm{z~iT+$vg
c7*t}PF8yOzv$RTR+HbQcQ^Z8Ls~CeSwo3`NfGx#*P&NLbllq@ROEbgW^nR$!P3xHa2UTP%wDNjcnkmnG_=UrxqSvKLc&9hpwE|Ycc%qi4TpR6C*N;d=d)8MR+(w<3)hR$H}~VAA$ty0ud_*=o%4Z?4#J}hu21Q)
#|_NA|JjF4Z3)H0falT834hP0Po+z<XC)&Lr^)YsD;*u-Mct*-4->GA*$LH<z=fPBZq$Fa-LhhoyP{MY<lep3vwTN(e1m<Q1aAe|Ue540t~UkUcb_S>XO({w5rJ?O{!w+c2=@m!#eZiPXEW;++h?n#OcK=O2!i$u
<S6FHNKBx{GOB0@-d`-TpjX!LU!LkH4;^g8?g33`#cZyJ*l0IPQaGP06aL1sbt7q1f%=l|?$B1j&>ZXsH|mns1}FpRIWaSO0y@@pUW0T-z@H;^!k$6l;7xE1R<+`Cc~9(vlJYrInc!_v{~4bff0x_w;gN?IN+MIk
X9-tI`cFUDuMwr-&qLjvZ#N~=17@wD1EM@F<pqD>-jE^Z48`LecP;&mCEc~5v*Wq#&qpB(9>F{1Ve28OC-vE72M<qF-@_kqeoCrn-s{4jA-PO>TMc)s#iLt|KrlvrZ2O?7mwOIaxRnRO+1t0zR~fJ6*8xFk)A@tv
gS{8lL098r>*o<6(_M$H;dM^*32R9`-zmU2kPLdx2J8}yyJEqhVB$N7O*feey-3s89?rgLrB2r^gB`}BQHAjZNsocm$M<&=(I5gZOUoWmkSs=E7^EQTSgZIJaEMQ+jIyZf9Pjw55$?`d@eKA@7`m0>13<lJDZmw(
)#nwXgGaBup}>VwV=wu8C;dwk!zcBZ%}!_(?P5ZL@M;1Gj<n4r%!X`;?OE(TpQ0FKIM%dQxL8$O{7nADB*7p{+R=+i{5|QjeM|kL0rO42?*F215*Tl2))S47aUBV}qRR09{l&seG%`@)a`3#r!Fn3-YAyq+xxqo`
p#Z(wN=(PmheGA=xt+UN*X2=v;|<f@Svfr^kwV7P4+E@z($qS-0z6s~7GhY4szPHPkbBmFs#$8v9lmgk(*}B+F!Wcx{r>N*O-6fd7b;U9^LqugvpnCZ1)VpM>GY#<kCTzjSJVWW=-N&s)FzC&n%wVn-p1xMPJn#A
0YrG#klbRTw%poE@a&ef^tn=_*x2`objw=~@<|2Hc&seTGG8pA!oq7ZlpYNnQ0dJCl!O$_!J;f~f{Jcv$|&fSN;=M3ULPcT|Jz18syUE=pmi~Ej8EAUe^T{nGn?mk-G_(ai7#=@_{W2#s}5iy;ugxR&H&zOT>L7e
6g;-LI_i{E)i9Q=>}EhUy5!(Mw549{V4{U44*%@}bh#aicCPlwbnAc*FuYgO044c%-_gx`G;CN9;9P28-mJ8|lIvOqARvM&-l}@(Zqh#bn!GLu_AU%yMy#T8b(V|z2502ZU>C^7pblvU6sjP8IcQzps2hgnfRkLF
pc7^gm`XZqtn_piaQs4^+SXLk8qz3q(+Ds5;F-oP>Hx)FsJ}O?hz^|r`KO`zxle~PS4VpnEk6nj<wx6gz%WcclDPgPScWdHp7zLoa`K!^Fq+1)U>z>_D$#7rFv^lhfVy;;XB2c$zQ)8fe!NoTCa|#JV$5>JYSO&2
s+@T26n3h<2AGnLEG7(WqM(=(PJp0JR49fLJWeFK@Jjf;Vbq!&#Yp^Acm|S=ID#^mXhgKa0{nzHW-x4oU^;@DR>b(&gj`&vxa_zdIFO)9;088CEQ&UkCR|q-JU}G$EU<>u2Pj;|RG3tE;3OZht?REZTO$YI(MOM=
my=gp-3L($QC(kavJ!l@YT)$XR;N02O3oHIyl5^cqO@2B9*ATtju9Se_OR6kvC&PXo%8SUH*K5O!Q_LvwOwl+>+3V|Idgd<`P~Qg^-EX(&D-6a94@?=)Va|^gU{DF+Y|Xkzst>RyGnJA$B+N>C%Gj@Ywd-{=kEof
Rk=w~D+wnLyKRjjT~8q`Dd7iWd9U;5nGZE*gTF5W>!-kqP!!~T7`RogJRkrL@Wf6indp3Ue4+&WEYSZs;YXd1Pdn|q2YH#73;PYnVINfvGdU$QaICtVVix9dF8AC9h;EpW3Zi`cP<V8H@NCGcqKvNY@-X4R4S5yZ
a9L|nTj|MFHrz?!waJSC8Dsg=^Cww}+nGn_!6n(*2j3;cKq7*I7>VlL$uf;PFXb!cp>glbC6?E8oGn$GZ7;5ujmu;EF}Z2oFQp|zojJ?Z1xeY>S25oU!viOGLE+;`CyV`cJJC&R-37?-ly+yJ`c1?#M3x>b{F-_J
Xw06J6q-`T-20IuA1Bj=@8x$RU-eB<?{#AdO-XEnH61Iu?05vcP6A94>%7c-?lNquz$oej`l6^Dj+PF#btbk@XjB9kIEdPjj?rB?<YaXT_lwQlD=T@67Zd9RLHP~I@i&VpZAWo8y)W8qlx#*^{qoDvQaVOBtM$2$
vzsRVyqG*n{ORFK3NAS{bCczbClSf(Sz8S=gBgJX)AtG8XG7($pI>DK!T;6uIqj$a%L7Zv@ldKr)H-UfLXb457-&F}BH^$$x<2s8tV|X)MI-BsRo8K$qeUwjbIm)86<x2{+@DtuUqbNEyx>xrcEU?cT4G*6n4ZM$
ayXP&4%7s)Z0Z=2*qXvZ{2kz;p3)AK81GD8q}<*E$y@I+JtH6|dn2t^wcB4c33-E^mCY}0OiXk%eqL4<WNF@-5}tq^(YH72AT7+;96v04drRYjkIh_<u@DPqqo*suS$q9C|AEy#J-ufQq2aSNeG@Mg|1*0{y(z6V
^D7177~s?xlWy!zUZN&gAlzlt;_iTq1`x(<UkgFE8vosyE7gt3wS(0;ZLJ{<sXT#2op)@|UhvKolJI)n{H$h*J{C?W9t_;(RJtbOYMi>_^l*@nZEN=+l~+`;k3+***OUUxjhB~0MFnZ+5#d{N^KtW)X)Rj}nbZCM
Rkqqvj`Vtcv#I;<LG`UkDc?y??R^K%9m)C~kx84&xK&G=L6Jvkqb&*Lqd)t7@7pPzIg!!-YvZ|Xox?3@ZBeT~J3mjmcPB{|r;)M0hx85H^Ug3K78;R8W}=S#jMsSjVJEpuFJ&iR(es@hF?D74<9jP7L)^n@K^@4r
<|=}MJv)TMu2AT3dNcyIj_RJE2876<l%P^~o|Jm<v(-Uy1)aaAXEp8D0S{3^4Hp~x{Ug`+&z-w_?MVT312y5NuaPMYkHAuvo|V6yTWcwMQ{{J6p;>k3g|QW?VU;WIVOIf0)WZR1)e}AcVL_v_o$L1tZ%I9)MfK;w
$^WsRzpL}NMT1QTPi=R#YnNeNok50`^W!?-T3GJtW)}`GEW%8%KV%%S5w8dD1I<zCOTl%Nl?$Kejae<h9HWgbGf<QQFr5ClG6Z9kF2Z(n?4-`br0g=poS1H2Zh`<<Zmwo9vE69-4CZ`jN`Ke3gvJ)t(^H#$p<jB>
Ep-FoQ9(Hs4tJh2lN#*r_RK(3yx73(fy=!I`dW?U2VeV(jv1`vE(dmBH{(Gb%l$~ZGlj#|&*eXV10hLUcMr`eUxP1ES?l|Wc~{dv<)QWGl}Z15A2r2E*S)h5^kpa{#Q<2DFfum&N~mc7hBf&uo7LaTld;d)$-{SN
^VPpW2}u}%nYCriqIP0{vv$k)eWdb!zSMe8I8JPk5O4-cq8{kv-u7-zb^@E<#7%VKdwNrQ!+tc7Zp{mw;b%F|akIBspBYh+=VhPmD_tEg&5hDS63BV;6**zy+gGpU`$c_C%a`@ef&xBB{f`j=Osr;Bc*CUu6&w5E
!6#>Bp-DRgGxNvA&;13VIVm%v`NeC?Im@?EJ8Nypu`t~-HF6N#pm@ZLsj^kR0_d6>Tr^2lJ+&|G2Xz6hJtgY@KY4o*X<t2<$;WdG;BIQ#hMt_pSci6+I-s;35P0JB<X&vl_8w4JeyV8PBswTbNjyUcWHnUxX;mUP
IFo5r@tM8PQ=sL6iRUlH6)CMT%d>m+6S<*Y7(kBr4!)d^NBP5~f`JW(X<b*g{kp37`5-sRnRWRs@m?)YOHnV&rE8@DV|jUpQ`<YqZ@GO5wF4&sp9A%+uR(#wr9&TcpA)GKmn7wNUAF<t!!{8j$+*<L^7B<~Y4^u3
xj*5_Uq$xaKfT^>{nH&T`7N>Wr2!A@(5WNwL;D{y1Xo(HL;h$)I(wJ}%xL+_3g~x6)Lw`W%Vw*qKM5=0cli^l4+|C7-}6(G(e{-wm6PS2zdgmUyZ9@;&M<Az_Lz)D@)!o5#~#)i+I-tCTFN&HOKKT5jqKm^2Ma$d
uhQ|yYQ1A=Kd-B^*VR)EooEZs6XQzzN=DE7B=d3aYzd`{?LeDZ&%Mqx%;e&7@^t<yRHQnZR!VA6Xv67G>t+Wh-wX3ADPN((pN~7S=kYd=B`JSIC}u)98lo6zm7MHyU<{ZJI7|?d^xoWxz(R_^LMF@x`tud1!>xWg
{erJ${e+$xsx{wvCj{vYmj%BW9s9Mj$#=j1Z218}9dFJ~aFC!VOTm3<5o2<_2|w?PXH`y64u<lMo#T<CE;<;bRVCv;rCZONTRAC(g&VibDG@&@gf;W)Gj9Xw--++X)Az5HS?|M7zui!oq8tg<6x}SPTEfsSgNl$F
1O2~^^<$-tTd&`(1s@ADQ86Edx~okUzu1~0ut<tJORx_}B6@1{{0o5WG-{$i+Jb^Glx`^=2Jk-N^jix}5C6qM1ChN0OG{qUuLYNJx0MG=IUD6y)4}B}NeAuuK}+kKh<u=)nudFO_fO3cVIlANlP`%qW|{hb6b-*e
A6?h><L`G9EjO*{DW8!stM7Tct@n#B+u3pd$D;{zy=%LB;XO0!$7k=8f4Qmt^2!!=0u(g}*Zin1LI`pIPhTYs4Oge1WfxKJxgB%iUu|o>ktjbGC!b)N;1I^t0DJ&hE~q4)4*qm1oOX!fUdV`ex}X}s)<zmav5T9I
{UmCc&f2Rt9v*z-xtUv?pHaCw%fA)xEm_eQw+-i;-JRM0wYt!jN?>}b8uODe4gMuJOXJ;<FILek5eDyX%^z>ec-ggKL!%W5JtzC|b>UN;Z6o0c5$i?cVHxx@gQfpNpNSbCKj9r&KZnz`{%pt(1Zr=bFm5F7$kNmd
fn}p_q1E}j8|7&WXRDcolZ6NQQ7AvFpY>L>ytKL^&I(-l!m$2mZVr0-eukVBUb+y70t%dj(9VnsUBpEKkwn}L-zTR(*tO>uU6YZ?ft~M-;qhyqBjY{OT}heY-7y_G17v2Fs`lFLwTq(;icop8>t!iRB_4>h@V>tB
r{`B}e#0m?!yWYtQK5fRWtSHZ3BkjUPn9ik;kEtqeSZa$XKh(=Bdz_#UGdemMxrhTSaI6tmMY99Scc+Zohz#c!EFz@|4-XLf6G0A;rr)XaN~WA1(^J7`t|}kfRt;#EH2X4BDx~fe)zaF7S;%q_MSE@nA%>jUJrVA
U`)O6(z(;vR(hQi+v80i`^B_5F`=pPizSO`KaB-zs|P19hK3+cy23&RZl7j!Uiwx&p;1e#O2usUdZ2oEQMI4Wm8CriE9djKMY}`)mmOgVw>yKsDebXEn`%k>hwm46bJg8NVYL$_+o7)%SPo<<w*6>tJTCZ{zMYS|
!EMEJQD_UlVIrq7GoBBRm&-V-Gw-DUNL0?M0>1vN{fO8g-mFgi92W3W41fUE?6UB7;J>cGs>H(Q1b>hc)yy32;~*A;d558wHv?%2K*y=0ZQH3EQ_nH$bDbY2WpTQ&j7(z8R^X7;ID#1FI*a=~?~PFX@|DV|j4%@y
+tcys;%~2%U2$d0@rUd24Fz*86`N(r&+pT|*LnR9zYFhUeeoajlck+o-wDJxABIV2zOtZ;GG=A7n-?ebX?5deACb9JEAy+J1$*6irAf!1m~z}g5^grLDlwQ~m@=fe$NW~7#vHCd{Ma4}LQXVdbSxi6TQ(s~qIp?U
8QIU{rian>_bsW@X*ro!pVOD!q4W70b9wO}Df<!94kkoE$n)1{gAChHAKH0IyJMT~_Lj78&R1F|8<t!sPMbdiH61$@d&f0Vu_Iygt-E`<L%WZujf*7_^{xBSXOqoocXK;+x5-#+IhY%=tq|H8Xf&OVlZQXg^-n{=
D{uYHIj02&^YLe_|My!5=DwzSaE^e6hWR3lzPJ=rkbW*s!VE~x`fSFs420i;Abg!X|L*;=MBQ$zo!ON7OE=SB|L51kgG8y3jl=DAg?SY%Ev4;io##u6N?7a+z~s2Nfe08zpcKjRF^?g{k7O$j1@b`K;q{vVyRq$E
!YLUyb5-MoO<VJa=>?4gs}1*6)}J+1k!6SN8%-@c1KVdwRdsp=bhGTsNGN(N&VBQb83&1HecKPO%V>K|Kg5IU9eq}fSD#@hmNd{91S;y#FZ?c=ZpOSioXXS$4q|vRECLc*(0fW`Ubv>OB9%l2d18$7*P`g(Ddj&Y
=^JCuVxxoOg|$aR=@*-AtFwVAnT4=y9AIuhg0STKf{?m4q}jjmtD%gQRA*k5X!ezNM^(dfO*xsgnT><HxqaQKqoW5`N2TLs7kfLHu~kh+$=#c!v9l#(0sFn5!+SnsPmgckGif1b@5eRUi|%WW)#*h~MW=~D*#+sj
*yD2rtA-Hw+iG2~SH+2}YyKTq;XjA9ebgP$&0S5q-I1v!gM~k=NL6gP^M@DTuU8jY^>-Q1MH!X9PZ@+)>6yhB&Hv@=eGOMxIU&QFriPxNdQ3>d%VlZ@aOrIObAe-z99P0uV~b(;N39dRO&^B6|8(m=CE-IGOPf6l
y(PgfBcHos&H8;?c>zlm`yIXE^Ruc4gGB}22=+pvjFv8}>1Yb31Ya4|p%n$`gaa>slLfywy)T8!1Myh!>H<JG3b>-LDp2H9@(O}7R($qU2H<*B>U>a(q~hEJk!*P9WLlJD(qU5FB<^DDEpbbEZbdDVMXj|{SCQw{
k!Qc!mmC9DgCb76`a%${ii{z)jEH-9FCo|0XJ&l#&JxVzHrIvJxHu?rlSi%9U8|oz|Mw}giy`jY6HR4$Tdi%~x9k6>zdtGK@#Q6H_ZR6;XsYxynvn8zPo>}EY2oz=`R#YDLnU1aK_7|Rn;2=2k5M2bSc+&E!T`YU
ekQ6Oe)*-7abc3qz%mk8{wP*k1h|gW3-q_onb{ZLTiM?!YYC0nC+j;K0oh|Sd+C9f_1Vpfs~sPiv`{CP2N>FJz6t=#M!i==&r{7$DgD27ff}S-dO{Y2Wv$O>7VE9ysTu9LnHx<NUsHR1Y4v-pC;i_YkqsGt5oKHD
AH79eMcHkV>ARJ41j6)Cpa@!#E99t@sT0f6y9^Yf$1?}S*6YOsgh6S!@8V?QIxwaPa#~8{hFZ8D4lo{qMqmaot|m;}Hn_mVDBPG5X4&KnPI3-9>_-C5p3uenWdVf=VeRGz0PfQ+I495emO@((;Pm4E>WbRn;*j=Q
Fu$hw=7vW1^GH^O@+81qJTyGWqA?nz?(D5C6X*}4Z>N=)QFZAj$>Ryd<3CG9KUj0p%GFR+3DXDbHFbjq<241$LY`D4I87cj)kRlZM>GFfVPWZQ!B?BPRkftX{e8i}P|A?{PDaE)*Ej;GxW=1Y0HLAcE?kg84)|ya
`HXB3qCsH7ueq!(b>aK>KgqRy-B$tUI|+xk8^ihSKPRy%XSLl=5mAx%3t5OJV2oZKUvxJClu9B*-1E`NkJnCIf&x6|IFSDj=;k8ae<xuh;nNpsJzG~<VKapp#}yfob?=9H@u{V4kuM2%!#i13pjZoW=L&k}Le6);
I>s#Px6uICK|P$6tJeo9o3&4PR~>K3Vzz=DWNyAh`1Cps-b#dkobG5Uo)XqtymDM3IwU3n1aw9on+y!<Krk>^IrGL`UZE$|OJg5#b&|Dhwe`!baS1QQjfa~qaQM>%x(@6X+%mEda}w0{z*z4euRF<d(oB@(+OU4K
Q%rmspep-ifXz>#uagxMm9<0169q$ID-B^$vZ=X6`8B^Y_uFr)3*%#x@qau7<WA)citax7YsDTti+j}7$8(g6-IKFAZ<$;9_AIK9igX;XAgYQ~3S!=>pyZOuM2e8KMo4Z7B!*aQWL}cIdGNXph~kU@5i90iPC5U{
_hEsV31X|QQwK{QvBNQM9UGVaVtA9VNOaOhT0}k^d(;#Tcmh8t!b&MH23SgJqPQx?wM+bl5&}E3&gogvhfBkeQ!B;MH+AhHWnc5@@RtcwQ7MCQ$GMdWbpi8<$K9;vl*y?+VYM@D**h1{vr`LYRcS?$+3!@QV|6$1
I*_oWZ%A=ai&$y|%92P6a;g-%+QKZ5d~l+M2d1`8vL6mL0K<aT`H_k37aLD2nP*2Mjek`$2Vvp$HP`8*=P%={)kE-$QB}&&T;`gRdz;laZi%%2dYhj`%T4<D7+7p{NLa^x;Ks<%J#XDFc?A=VoBN%`gXh;fJ9}f@
Punk19it<E3E$<dy`#-vXx!N=!E6|DVcDxU8_Bg&CwrSzm92-S|GQPMa77vGFGPwGhIaOp9#X!{SgsBZ4!lmv{&))N1U{;~25#KQl(1%8jzjb`%-X6%SWktv!t(bY$8%-Hm8q`xRTm`<Rcq<#8#9?<8sa4V7Dn_W
sFt!kI8z)B+HkZ}pVIlmOw52#qSOw$wr8MJBzSC{k5<`(_lM;_G4IvEU9X*ePlu7)Y1{=DkHJ6dX_q12t!Y)$9l!UIy=_Ua>q%MfQnRn!c7ylpSRLJ`VK~*Jm!Vi9Hr6ntAkHAiq%73R{w!uNQ2gW?0K)iE%HVkD
p{kC8V(hIdBL;}rKCY36D26h1|0DI$H-8n#FQNA(&0!B0A$kerH>`N(VH^Tnz#!^QvL4?Q7^-%PVYozH4PvnH#;UFwlIYiS3MfC^Pla4LS)+5g(`~UiYYpLH(Hp~6xpnH}JEhOPF$*nEs{?PPw?#Xrb)yUA3B$Nu
gTup#b&u<v1GkA&*D(95wJn!<r-|`x3EgEyRZ)@Wg^%A2_l*mW3m>s@IoGXSPx0eSK3g+q2dN?1$$RUo@4Go26}#VM9nVpcFZqYRA6<(%zu6<>>#0R3WgG}vyK>CU&2#6}^BBYbr9HFLsh6AP{rz1pquY<&SF3Gs
=ZAv@8$F}TpYcHtU(sm^>9f7#t%IU#g@1R=kI`Cr%d6FRZ|4)^!2a8<!-y*n{cD@S`FTIFhaKr<VmuM+ExDbOS=XKSH;EgQhsz=Ji>FgFp}O}wgWDB@Ym<?r;4JFB%8S_xj{z$i*Oh~x`GZkS<B3!C61(4h?{`Oi
!#jJ^D<^$HHPtP#NqU+MltH(lTNCv8>xo%Y^~Gxe1nvrEP%AD63Ac8#)Fw4X*;fgd*K0G=C5M4|^|P5hGw}!f=jp+LQ_Tg{H{TnblihIkEdl)*rCFV-`;{jzYkbGm_36n$2mN}<d*i(cG39Rc`ScN^r)rN*?Q<b#
=SxkHTqtK&*f6B9adf~gd>mv6jx!5O69Lz^p(`1$OIb%}vH$3|$h`++d3Ui#{p-0O;R!p(r^&Wd2oO#tYUBnVSnEs(WYPI6y+;u4Qfdqre5`hLLiWJSK4M+=Ilae`ZR25A@oj-=5C7l!Ekc*Vts~=+E$1IIC2cc{
8W%;c%Zn#(I0K)jGg<w&%{}dT&q+z{A5-_K$q{)LsrCGqrE8hjGjmTjdn0oj5UqlDqJqaVYzNNB<UrQ83p9i0r5}^|txxm)r_q~rjWdV&1GW`WU8^|<y&dPF9{~v?Kh+Jsw(cS{^sM||OJdbPd3aklEoHZ85;g^x
>A|!cbIV@Hd{S{)M2lr%p_^&R|8M0Djlsp~@t5akh{Hxt{SiB#i6>E&!LYwcA$NV*d=sN3S*vX;?QQpu)qnkTKQU`dWjr9pEX4?0r@6!}<e7(u&4X(ZWN9#8tbG5596JBP(nQW`?{LS><#%PdmqFG25!cNVQO8qT
hg>h?1;=xPc~vj57fCe}cACTHGSCWir1Ef^S1`rKk8WQnJ^2Y*If`8<+<^mXyD=07L|Un#X3f=O7qf}K>%lu)aj}!7DNPt@Ku4-ba~>Mw2@OdVWlK^g9uJY=5y7pu1>4u9Ntpp7+hKA^6V<QhJ@3i?FUQ+eXtDo=
p+{F;iTT^B(eWXJlT88nBkkRZ^~pfcf!(JWfyvM3nfy1ay8+sw;OR<2wEX0<gRJzjd=d(rovZ++Y}T?eJg-E)!?Ds77Pw#mqEvCH=Hf<zlpW^SKcbjgKkNc1uG;j1dMvj6ru^Vd?9x6<8SeOU`?io$)~bHm3JT(c
@;aU|zC0P^NT&K<AZFH_bPRZA*sO@O-QdvRE>$N(J?mZZBcstZrE3GHQ@xv`$#u<xSvLuV-+TF*N-u@?!-dt^)o0C*i{JMrZMPUrSd{9ZF^b7Tz*>0#nxx9`p-8cYiqy2J(E&wkkNZhCJ2l1A4LjYZU)!%LWutE!
pKDDm7s#5(n4onjowE-^q@lWpYVpcxZce?lPWCdE&T+ol@-vhSsGf8Qg47`Hq~vB|nPkY{Gimh$;c<KA;aaFfB>D$WF|UcOYXfy(H8a&?=YI*EegDhPQx*4P8NUPLNa~{l7nxy|p*3Z1qbD~_GpE@hhY#_E#fn4o
`RC{ViEF=y!Eg0tWoz9-Yh6FtLl1QWtsU3zEA1aIb4`VlJ)4tZY5R#~JzXKO9IJKt0c-uOH_?mbA3@p8H-8apeXAeUB7t)~kNy4YjkO!oH(l9nNSiAYnF&eb<%{>_1KX3UwIVm46{X{QS%bM97X$rcg>ls@{eLyx
P%_soCe4~m+q9fs&pxXB17DSz0m;r2Q5%s5H6yJP)!o5!*`a+<^%d$7g-=OE&GWBS0je&;j|b(`Ma%1H@qe*5XE%9Eq5l`hN6RT7H~-Ixa~Va;3jdo&2N?&06Gty8S$z{3!+RMu+r9nEZ(jr_MwnmMr$a9r1wDKB
Yj-*Gz?MNd&##q%V~uAYHfWuh8Hqv1Q5~x@<IQjB(b=`zfoaJtwOw27Rr||#-{-NecIUYt>m%_uG3PD&fqngFRoBxKlXo3WDv?Q}2>~Bp=b8VlAGPm6w;z2ghv)qPXOUxf3EPcd@0SA`ecP`&wSTqc$%jW(ksqc2
{duoB52xoBjiYamb6K(dBT?avH7|jTHRFR5??LseU4Kc7v5&Fq**gbUm$toSZ{VLLr2~BDX#qbkBXffXiK{0^W05TxY1eB>*)vs5vk1jiA9>T`T?>lt_$TjuVc}6><29SBDNQ+j4=bM=`JbC(lneW%sj*4DJAIG4
dA*6-uSZEQMd``41!W7FNu80AvzJHn8KVu;Ue$l;^EcBAi5_8-F-=i#RZU?#jgxH|k8{N{UD0d#Iiin{OB1vCk7vVegEe#859e!X^J%di2OHrF*UND*9Yra#<xOoR>lg1yiBWy6w;{(1SB<aJc~J`UrQtb|q4TAm
N8a?^VNFS`Q|A{Owc$q>t085<|KG9AM`GonkB4V3m#wX{bwh18eL>j`Lx~#~%irUBy<hiQCviu^$pvv?p8)-jIYA$3%Oel}$F;o;?q414hij7weWhP(`}_AT(H#IOa^sEh;h&>H&)EYv-?8OaHRtzZ>!Ho5p?}AU
)Qhw;KZ7@EVXLi+KNzKhD@}Ka5zT!)Q`t$Y>5oBcU57Mw2K^~@wK3hB3*GncnL#T*Q720YiE;T66?54W<2^s2`!x|I#YM|M>jxDVB@qj)OY_^WnFW0xB~7jWNg2m=f3+1~m*a7lyBOHrODXRi&3_%2sbLX|D@|R&
AuAgpb4&Wq@fSM>W5GWIbth|K?NL&rTg4miVV}hVZ%uaT{lSA7LGQI?bz9xX^*h<eBY}H!nHfEG{q}{4W1m6&+l!r7nL%Ug>rG?%Z&QCMm5tx&M`iIXC#A1l#oGb#m6@|EhxtF_Wq}2QZ-KjkJG&uM6Cb1F8*x*m
MKReu9m%gbq{Cx{+v9aBxltdJr_J?8Q5nhAhgYRh39oTCu}#e}OZw4tX`PR=ds(l$vnMs-H`O)qnGb7!!M{~SLj5yg0l7ONH}@@P6It6^@AcEqw=FRlrFGwB&0|MV0RhR+V{<>>&r?5t2@xG_aa+-6B}bt@SutC+
r_DUwHEHSFS0g=b9bdEMmm@`&UxU5h=@C;~b<d+&WgEe1ky*C~(;<M-_lbXf4L?c872WkY2Orl<@we%D851$tE4u+<`_o<65jgpK6DMi4b#EU>_t7*P^HU!kVJT_TqXr`#zrj<fCkOj2@p(y)1<4;RCkvD3KmDy8
kBR+J*XeD25it#cuJ@%8E1ee$LnAFOqhH-k*;j?Fs})CF2Q9~^Nwbsb%N=2H=|3CIvnq&-VgB90)AL0PlQ@5=ZO7B=hoCQ(qnBOh3B4beC7s9K5!Y$~^IyL`)3ujPFBvBp8IO-K4uwKR;u^^Hw}I42@q3BfJ1Jjn
p){Y#w{AYhC^wB|m)X_PXOX$b<C*0ViIbbdhiL%~0eeeLCsnP>Iy8S7g{5f|F}J^;bBjIUX~#DQ>pkVi*KOq$+p}fYyRng_-SMwIfxS;dMTw^^LA~oWB|F#SN8h~<BlpdFW%pwbA9by-1*KVw#CM-L{e4j-k1G!^
(_`sZBN;8-r$_svgelQuO_!UC)!}uY@7dRf@(t~ixqaW8qQOfqcXeqO;mbegJF6$zj|mYaiRBqRzfmpBdAn(;r=!o6!<idT{cXA}fm^TJftP(HNo6;IG55!PnGMj}-Q&G`tGPMDlexz)iCyOdVSA0W(W~8y)sG#~
B?;pzkEwC@6Q?5a52=T<l@-77TOZH+^~)!3zx(gUJ<Bi8Y5kQ2U7N*B2P(Czouv&EyFW7z%TcpMjUl0*DSamW2{lir<yphU6Mge(qXB7?4@(KFAJq$Op%}N%*Z)QJ4Ua*uxyiv3DPPfx35%fv2S>lr4J{GV>uKYg
P$v`pDVdcy`}bY(wK?lQtA)3dKRf5?ujvbWslAEi{ey!u(bs)n{6FjUWg|t`F)gFL=V7hsy<uUyovrm-du>_w-61PC5Bl3EPusDreVcn@PwA}*et98J2RBtTjm=xtt@k6Zy+!+R8#@6z<zWN$<z2122bXpu0qwot
O+~TA>!0Mmzt_2?5BEcvv2C;Cz1P15JAX3;pHLNVCI3%15l6ZC5oc%r1rHH=Q-v*5yD4eGA%aT=eOdFRt-I0S=`IUn4Fe19g~wBUn`e_fOb-voKi!W<ch^ZlgV~4Yb-RMWy2)Q#^QTE&nMu1pOGtS?p^=|N^Y@=|
eHC37t2-OBR~HrKtzk*I_i@jIn~+5@Q@hm>{~2F#&9?ul40<;p%nN-(K@INxuZwMthIALYemHm%R6h3XeM;tvLbW_p$quPZI+kS;8Y>(b<reP3nou4L<f5?N;P9&!WNE!arWK1ngy61ZCStBM%H|xCT)3WYZ}%e1
8a1AT>S~Jc7RYvi+G@qR<LFS~Qn$Z$-q3>975f6=C`Np=#G$AFL>y@Pl)%>AT+q~@0^B}^x(8U+?nR554y+^|mPAG(XxL=zToyE1EUIn@&f@-RXk5hBLR>Jun%YF%h&thO$roP>eooXjnFv^{LRwN{NR$)XV*YKk
LhA5d-W<NHbFaMqhT7Z;gkWUi^1gQV&`=UIXeo~HN<^Tpl-^D(Rsgcl#;QajRG~9}gLf%w!`lgm8Rd^juiqmR(H--PF{@#*9lh@c8J&&7htZ#hD3*QFYlo~cUrj`3F9(+<`SQe&w5niYM2Z@0s!B@4f+`CzTtqW$
<@dK0m-z?9t)ma`!yT1JRKx3|$&Wd4-#5muZ$Bn^|NU<k{ykF91!7mn!#*FG{V)38yKm6~8q`P(8(b@*i`*YQC9l*g+lNyNKQ(RXMJ;KM)3YNvfoDUr;S)7q^JU8s=?Bs6iAR^q`A3QW+rI+2YlmHNqlphq=`AY@
498Dl+d{<fQsjDIlB@fiVI5Kb3TcbCuX`IwM-|H9QMti5a&d7n12osQ%aCq4HQUosH4&eMdGQC&Dgb3pgMV_%&FLolmE9M>P3>oeEQrQN{*v@;J*jB@1J4`WnUSy2FPGt!ORs}pJA41#xuM_JGp~??Ly_0kTLYQf
0jV=vbuag61<YiBnh80CCkvARDPgf4OuT24>vZyV?piETBxVO%1|VEP*aCOo*?$XnMQg6BkhdcYIDLxm@p#i~O|VdzunSSTaplJtSF?%#7)lf{=y0+e??YmAGmmv{uIXJ>PW+TC_I}cGep6<mdA~V0f+JBkx!LEX
yQ9&odBe-@urq@t5y-P$d+Y8O1u?f9J<(4sV_9L-*p58v%vi+`uYGM+3kQoU{PNg6Dll3U&=M+GbQ|uhNLu-rn!_fS#9o#+ygX0FjXS)^0_MDS1oH6sST>^G0BlJd6~GaAlf;G~BznNk{zx?L$4uB@OfLug>Ky9?
2-pI^E~0oigjgCZ>_Jk{OSttSE{+&}7L>kTX?Sdw_SB}h<^(7X7R2B-5E!cH_7$Fp{+F^<>gQTqTM501wGc2i3cs6mM_{EZP2n%U&jo==QTZLEGzFjkF#)(HXxe1Hi4*guv<F-T@b@!e*$2)W#G8)lYhw$qj|#=3
PumZ@r|}^HiIJn};j!T+uUC};_h<LNd#4HG7hx&;i4S2XyQ7nvJ5->IBrpK{iq%rG$PC;D9R4^Ko>+c3C~l<MD1bBoPKIo{^B`pa?qiUK0)Mvju;#nzS8vW=pD$tGiM0p&i{FRG`x@yf9ek;9@=$=hAYtl{E3!ls
GYYFmO<MzQ&7!YJh_@GU1J_LQBIr+_;mtFHV>_o~YpM79L`yMo7XUl$hb@hLsn6&0ZPV?gbx~>6Ge-#iW`4>}4kZSJR<0Pv8gPExs_ItWk}l$a*n-*!u=1w7w*Uto;%E*nlSZT{ysY;HqpgQCdwWU6Rgo2~<Aam4
YdsY+trCS2Xv$9T2z9&(56qyDK(Nb`kyD8@+|)i|7BiAnZ_|9F%vO7SwI^Z0e+fyY&GV1rIW6ONuh+?aCtuBT^Z(~nok_vZ=TYTfWlI)X!0uqi56+5&L>w6I4E${L)asbj>O3TL$b_1H)I`)vswLLywh9C{aWbMN
B;l#;hjVK;rnwarp(A@eAvedPL0!LOPOB`Qo{a9ac$7Tp3Ib-JmXAG$F?(<VawHboY>Lq@wVd8DE<0uXlcA*-13OFawb>z#^J59QwSm7OK^0a1^Ve@ZF9|J4F)In76&w`uaP*IQGJZxr2vSHQ4p3BNO!S;C(7Z0R
SbpdVrHhaeBzi9rwzkR6-hi;hFMm@IZPy9G%g?pTC%fGh5z!W7$3rSh-t;a6)WH2e!D&L{Bz1XZlP_z{vL|lUR06GUBl#T`ijd5?BhACLxf3B5!$lE8li~yE6EWfg6I+?L(RsyRGfjWPD+$#v<>hlU&hl1c9(1DM
bT)XF_IPT5mSoOw+VXNvR34t5Hfj65Q*lbm$;D-vE*$#svFCMTr}bIuwF7$<%|nN8fkPupF=Y=kLp)-Hp3qhUHz7L<nY!7H`85N9M-_pdC$L1xS(_*G7Lpho1!MgW(*ZmCF)39W8JF~@UD11MZ!1F$hkHGDt@|ap
<z*4uEjuw2gnl~LkZw{UEXFW8GJu@)5L9%UkX))JTZr0Z%-d%eOY{~E$`%FNLayY7qp_JqzXhWjTW|NFq5luDFQ|3yZ#1$z1D?iuuI8G`+Em5D)XWU}-}B<~CqAX@oGOHUl*_B*f>@Ap>sb!LqYqnqZG$@tgOj*D
2~jOQ9aZo{VIS#@lZT%@?-xm(N8RN;e};d8^yo|y<Pny7s8WbDphBqeo<2Nm@+zA6gMpg6PU1ygnro3nJh+h8Y2~X`zlBM)U9ka`XHUr?FOSRJHZu-e@HV8(y;JkMLwQGwU<J`Dx$jlAVgK&KxP)8hKS}AP)ROSc
m!-)mTOpGZ3tLlxNsyzZ?I}??E1^Rhp;ecskD*CTk)J)=RUbnJwTOoD_+A*WZY1(#sPq_eOgOqoLOsm-vg|L-Si?*(f#yc3n<{qr94k}jy}PX+aM|6tho^sGBQXtS@ex-w|2a?uROXCcz?{OJU?7kRc+Fw=H_ry|
Kx|}A9b9j{VH_33yg5yx`}0?ao$u$7Ek8$bfv>p(iQ}bTMWt7bx06*pO95}a_fK6<lfexO%6+ddjh}RI>Ib?{fK1QkPSe@2^dvfEk!mHK!K0&*`|GLi|48*~12rj+kLp`bEpzitBb!fK+wXs`tLyD7Sb)Tii7rGh
hcvMScp0DJ%f&^C$s&EYZFGHG=YKN^r#K6d4z1x2aYNN7kBP}C?VTCr2eX6A{88B#4L|82n<;NM!GX6og_}qSw3MdY92T5<Xf%f6mK>%SYL+gd#Nx=+E0)=uD7)OqOj&kHaC9@(<QA^|(-l3huh$!A`>UnjgAA=X
u!aCYxUQand|*>sF|cl6lXSC(neml4styFYs^#8;)z$jml9~&jNrjtzt9yqH-`O!^$`P$0jvi^jdr^7M74;hv6-7OXX4kK=Y0<KLK=xAnGH~i3cG&Jv-jpy_Jbw6|dUz`H*V)rWo8@;KxdUa}jHfq6&zpr+A$8-g
nThi&LpOB`8&BsG&sl<yI*#g+4SSREt|1%`)%z#CVST6(l!XL3>BCz$trAt|j;ocutx*|i{k>tES<jQq^Nq=&k)z>zh12Q#2kQ;<+i%wg8x_gTE4DUvl3uc20)`C!{<1=F1Y~$yP`re$r0w{H))>j0b}|)M2GpLV
E2s6dzi(gxEt~m!;XjEV6|sGxU017-P@>qp+=xtu7_t0@4jyzDT}ermQlFOPh{mC=>xXHe`B#h6nRTlp(fJ=q!O`7gVTm`Hn>{ysYvDgJ>FI4tTV>55iLU|8r?07?(AE@8Z1T_~Ahd|e`0n_+G6+O09>gW{>BQlC
J$su+AE~B@{dcL=q3I<#e<4$^P1Q*O5#J?mWif?`4a$bJEY=L4$-R~QqUw2&X%mTk6X-r@v(&ir)IFJje1F6kx7(GejR${^_0xClV`~@<gL5sp$G_FF`#UjZm&MzWA4{=g$I(wEvRY&;FaW{;w0;Q8o(v33TpoUw
tkh{TQJes|(5Tr<ik7&R<Nxi!7iAZYv$YqOF&+8$eIw(cJ<l7(@09E~{5o)UqGYAwj@10HCo8A5VYXY|P3A5MP(y1GDq&Lw>363IoA(o^g$wg@!Bcfl4awd6%`GDVFB6%EK>=lpH`C{Z7qeGY7+%6)T5fx?{NzUT
1ePZKhV-V+{k<YF(jkvpOdrWcKD{$FvAwOYuLsKO8|m5ghxZc^{S%$<<FCE#kdU0vysE^&K7EvWWH>yzMHg>}qDyd}>Nlc>`~6voS%C|Y;mAFE1Bq9=uV(?v8A&NUN9RXf(Uj$t8y9KyPxl?2H#wzSucxI+^tz<F
PFUW&v?-8OU@acB#txB>Sw-28Ly4bb<uTLyuoKZ$!-f5WLmhFen~&#FG0C0j6_?SUQ`dG%(hQb9AqTH5Y{6#3kQe_W!RZJqLTT)%7g-D6{W6t_=26Adi^Ju!N!|Aep>6xLuW2=52i;ZQQ-|$o35)&Z(`TU%ITNqn
H|kEXlJpkzbcmpsPK<E~1pa2_dm_C!%5Ns9LFpp~f1O2b3FW~D(W>EfajCPJ-x2AX;}KgS?@ecN0;r4v;M^LN{rZxeY)CzA-;vuGIWT|DEwj{(%>%=~7bn#n^cyFu2Rj*KKc^j$mlgYWh1+%6CeJ(Fd%t<Pqg(MA
l|kVR&C}#CnmZt4P;_2`GV)*4wAQMYtwOWPHmNpz&uKs|ki&lm(O0!!A;80t`7i%-ak)L4g<*$-vAOB+DhzO{j(pOL37UEWTJ*t}g+0xZI|lXQ3<pk&Uy*z3E1nriu(>Hmi+`u>&5c3NSEs9opW#PiL<5E4bAvmj
<#$(M7s(a>tw{v{B~mGL07h_Tvj@&%CbG)AXzgxK>+9lids$1VxfOveVQn=P<QG|cdmXW(NuT}iwZH!_J0nuS4E9Ry5^U^S@G`OlZsW2{QP)Zh0@ePvjL^$}yV(cfrlo`W%d>UIVe|cOH4B9+Gt0Z9)hh+wkyFo!
d87Xw!<D_)FTpXpAv8G9tggnGB<>Q>@^Y&7E?71kT&P55@{q*9Gy>>D16)8>J*Q)(2?<G;Tl?<?%dL|2o~G)X5PoFTCU|Bf$l=s@>^yX%%|(R)p7f%4nkp;~9$_-}riLPc0h^g!k6WjSQRBx`+1fF0(}dz#Y4>Zd
&t1#U5u<fqc~cz@5{?rz1WuNM=(;Fnym(-?UY5}r&pmCe&1qR{eWgwH$;o5WYj@{01@#MY@r_p<hsQg$RbYD;>*A*HG*b9;#<z9OwBD$J`5%)#%XrTAe%iiB<<A3*U?`?Ese575!P}h;MbmXPCsXwWBiE&QDYvuh
@!7kR^I26tfg8QQqcv-Ph&HBdtSn3z)(m8%NC=Ov9(d3q41(ShYS5C%DN*5;LjV6dGYnE2a=53py4oU)0}_xBIj#~GaMW7f6mI?S4!~5<PAS>~s|q?Y{KR^`w9q%#j2ir21uMiifJnEF_p^s9X)!E`S0x2Ww`UR!
l~+|!XNiSTt9#3JvT9%Bz@nOVEKa+sjJ_z1up<*$y~{<}BLlmm!L`G83B4PcAB!2YqaWWvK}j`_gYywrRN0$roa!Q2+*VeK9r4t(U|{f91)X(C&|H{uaA+a|g%MgH{$(HK^Z)As6)g+Fzuz-A_ch<=clpb2FYB+H
_ZcfS_rD*Vg*%V8Yc(%y3Lrx0_GZkA>a?Kmx@LM5%3j=`d3ve<ply#AP17eOa50(nFYRY_XSXr0vneQ;5J4mw5+a7eWC)ar<`$r?^hM)-m~-gD0K6(L%uqz<&rVoa=<!XKeSd=m%PD<Vy^oXVZQFq*ZEeMbyM<|q
E4dvrEuB%ft;GrXvHWaCu;hqDRE|JKr-*6JWV#k^$%|qdWJp~{vvphB@vz4e-!sL%Q61H5H8TU>ezFgK0E#*+IQpV^lO#BVXwrjS4x|^5*1!~g#J()T8v#a!40?adSP!Eg4b5Bcw=WsVSqW9U1?iFf<V6JyOOf9-
x%;8zKil6Qe?L}kMDzG~05*TFvCm6|dF8*c11qyN(IvYP*<YnI5d)nK`6GS3p^q5@6^9!J2baT;)_|1yUNx1o;Wp*Cq3A`o`O~8|PS{BHHtAN^ZC0F;^gg{|gY&mZN0A@PCDE~!TN{Vh;Q_O)sk_zvL-Y4B>z_IM
Q2|h$rPbtGj?j8&%FrrZI_W4#owCk9%Ye9`P$7j|Ar+$slAUw8P20c!eJ$M~trI;kjk)&3D(1BE?p&-vjNa%TP#Zs9NqNc!ZqNuE7J}4g>AJ%CFw66>$FsS|i_bv~wWHaI7d;bQ)wK`A*_}_L_2F$nU;7n#vxjs2
C)N%fObAZiB&X~XQpSBYqQU7<d|uvvy&F|u!E36w%`3a-aZkC?0}a7BnTRw`_8`dCMwlM3TJ5Y-Sn@oV$E1cySfG}Sq|SIkh8q*;YOVl}wUS4XsWCr)`_F?<^P_Evk0XbrIj%Qr>%oP)4O`F0DWL=F>nUm0+in)-
{wW!FS#$dhL$B{!NiW;I$*n=%d3h^lvn$(G7pGx8JFAbO;dxs-v)}~wyp$erZcKZgHs117@21uBch0H&YuW?*hj)#W<H@Nwvyrq9?=|~_mlOHvsTIo|%WaZpHRH77uZ5|-?ZH*K@jI_I4dYyuO7MtJZwxA5st@sF
uc<r9ziVZsp~;(NNyPnKb3Zi$Q_YF*K`%%3nBMsXkuthkDCD@Z@&scJq;R@6CpGmYTa-?Owz`69yn9#d9w?yU=-NYPWm{uS(ch(!LtA$r`>$c6FMlh?*%PB>LkB6n!>tK@v?mi?bU>1ZZg6Z)M6%%E?)BEnT0S8y
tI-K9zaOw??`>&SgMIN`#oHqz`<6gGxSmpcHY~KD9FKBdut<!<63`+YnvlA-1Rg?GBHJWRG`g4yR08Q@D;E<EO`}Uo>zD84FM&-<dnmo#X%o8@>HR6WlRxXjG<t0eauTX~#x#CL5Wu!u6-csnl>OZod}mi(TG1Vo
LyOttcWd=iQzHnbEEtvyj7-e3tQdwb_GtDH%C;bOD($2qgnC3`c)EbCO-{aaDxqN@KekF&Wl5LmoByAmG2@E3skyPb4dNDY;R~-3S9AB5+p0M5mBOe*FccU_w6d<AO(|&L&LFcVWd^!GL+oMW8;xZPr-50mL)D43
^w#=>(nLt)6qKAw6-+c34&te%Fsg%OUi|U|-st|2jZ5TartnXl_yZ(Bvy;dFdGiPJ{B5@~#5(yIUJDMYwSP+c{d*0k1I4KJ1~%3fr`S_Q@{P{Q+-FMIqBaXKdgOjx;Yvw%z{zlCyzgMB6vP{_*pebt#2CUXg0eD9
q~xSx4q({t)&>~3meOl@`YGVB>}lfA)NYrREH{MaGaj6lJ5mgwFhOiku;K&Xo~caiIV|#4bMh)|&P9meDzaS(dF?rxU!5DcLz}6($lD)x<dk_2%NY^VTctstW#4(x^l#kGwCgyQ$Vz+DrQ;7#|L^1<A)RS$sag(*
9_*~bwR{+7zN`eEj14IT$%muWH`N1~6JdGQrIPZ3Xb(@9{V&JW<zFb@v$GvA<w(D#_G4Q+Etw_XALC&y8~uq7qmQSPjZHySp?mo|8DoP<#cKgc?*~2IF|A>_^Tov>sgWb&BYn%U=SkZgogK$lr(uKpYoo&^>%%v@
D`TCxpR+qhB>_7%g(LY93wy2UyZs^gM=3uO%bou(iTC5(b>HCvm5f%kUZ7y*md4tMS208`c<<vPC$cmz=WKu1C(hOM#~S<;*CJl3a_~}O`sjCik3OH=jCUsd`)eoCGg6va@=hsLMpo9)SJ@Z~%lbXHXF(flE-O4s
Y{G8r-w}*EGFbP=E2SaJi;E`<a_XpywP)3vtEIW)U9WL_Lp2BMQO#*JH<i;h4>^tT?P0Uat)WY0HP#v`<w*kzt1<h<Ygbbz;rFwRExJFY=V$+C`|~T?Jjc~Nfyo)0m7&#-HL-IiRbdsggQc5waUJ)aIXk6G57TK;
HN#1@{g+|y{KKbTqai8Do~PvZUo%N_#|;?G<;NlUr)xL)Z!51UVYhoJaAcmW9E{9BvTgLQVo}aRhqEjFW~CT$NL0Hfh=+A*q}&GKZ2)5jbG@CBzm;ckv%$?jWAg(eIhyqWJvoQ3H*2q(C13e93D2L;^Y6WhxtG5o
hd(`Sg%Lf+YEk2_S3x0fQHxc@yG<Qq>xp2Rp1OKM?wW+z{KNY2;D51kzn4H!wh7KnSFm?CedI3Z&}C^3BRPE$mEY?r)p;2i?JGI=Cx=_GJE6B#*^vbcn@uMNr}xY29YHU>XKi2Gb0?h{pHJln`{Uy=<Kw~or_<}t
Nk{#Es{`357n_d}#}9{#{a>Shs}pbK8$E?Bb+tJO1+}9SuXSced%-ES_roFmE5S{*$A2YhQMbpjr|~O&buq=Ebp;nkbtg4rf%ipOi=8PesWBfJJF%Nx@ozm%8N&C`-SIQqi$g8P2@lu3^}Sta21@F7giahaPoRzR
utF)rZ%q-z;UvGLH($fs^H*JM#{kXuNKacOcLBx6!S@3fNrQt`3;X?{Y6;ut8%K+AzqS2~n^%j0wUf0~AIB4cU;k5mXT_ndpdlNlBW<t$#n%TT17+_U1#84QLQrIq+VH01z%BqpIB{G4Sd|RPhCgtfeWW=_PYkgk
@cHew1KFFo^^L<b2cb1xO{d?#4NU=3og0r|L+MRPXEBkh{Rhv>n*kLK<wLpE*?j{aArq)=ftP8utILzmF_Rs~#qrm(lmZ;AjK+2v*T-UloE&bOS8M&{=KEZ)z&-C-+ovnB{d)$B9Yk}#hr3lvf8&=wO+#hn$$9l9
UG^QR^R?l}A-`eqx9wG5=lPMv)oVpB2}9eJJr5ZTjRAwB!+|Z)!Ed!?w~24pQRZH5!A)s1J@;!(AwkLC;eU~l^+_)QE0baOtKTV=Wrepzu?c4}Mb|6!v2VZkO9#&v@BM?Tsg0A@GmTT-4_O=c1rM#w`IDvP)irNp
&)bDJdwoBut>ZOwBNdf5m%En>>9=7S9ZG;Cx?0c<(p(uR-`L+<)6FBdp_oA|y(Aec*UK+I6%hlPk0-P*gVB|t;q&hg6_rEp8($MEU1MHB-P4mnEs>pB)2ks{SzkBDf1mvi6<t^B$8Sm#4+&E#ne%Ctn-hb(x92T`
vet6Y3^LqsD3$8F%$~T5v2Tm%0t?KGhBqaeW%pTAwd;c6&&*$mbDP5-sWl;u?MuxGWqU2LS$37*6-k%7HyP7a#{r*{FQI)W0pY<-ozr#69AgnbF||9-BhmdkNgdPkwTrOqG;*j^z{WJ+h)%+ET1(YSbuYxPB2x(8
n_4GJUFRLou4CIAaY0F;Z#P*py}O4EjoIssOP>pn&+E|*kqPxjFQvcl33rEWsi(*C<tLrxqbPyFi&-Phvn>PnuPLc1QL{!S`d<DNLME)f1-O{7&XVC3nw!bGHGo4L9_3OhgMnj0vTiQza51cUZQ^2K_2{py`@f#<
r20=~8Y|*vqp~j4Uu6r?r|DHI2L9E>tJ$@v%Tc#!jTa-21JfD%3yo;OJCg@L#VH91;|(#zkyXQo6FD8tGtobRdt+5o={+BZA;UXarBNaAJ@p&41^u@_qc3A~QAfQ&`^k9&W3RzsRbMxOk9WDbZDJcO_pi&BLts>o
oriBtwQHHhU8&2vqfrSn9og~rkj+fFjO1}a>`6WUnQ7(8Sqpx9A4_q=$MaiH^*JNKiV4*{O+RHZ??LH}=ifOQm+y!FAY!*OqYHgue~GEJg_AWsjm!Uo2)PfpSudo+<2~!emzTd+gE@bDR|V${7+eNt<o;^coyRJp
Y(t$ZeKpgi!h;fRS^taqduQ>@Wml3>jZ)pMS0M|x@3BAG)zzaB>--ca%XZPL6?Z!;o8?W*D@{4u%LO#XY(pbHr_r0aCl4oWH}SoJk?qMG9xiZTS76%m7=uABSzLEz$C=CLpPaRj)dguqSuby+zfKk~S!ocftF1E)
XFuaZGfk;Md}aVH)5#p8+pU#nEv!Gu85bGt|94E9+?fk?=UKDwhwo*3W&Qb6y&>%dXi|PYMyg=PL<{GxD)@x9GuN7!#q2G}za&bDr8SYAo8&kebN#9-M9fd9%7N1sN)}wJ)Sz5M&Dq|i>f|jpP$#+6S4f{fvnMPT
n@|4_8E;2Pa~rdl-_u=Y00}W&D?v@COHc8&d)GB>%|#XO@nJE*7Xd@HC26-OhikqBtc<%oDck+=I~TbJiNU$0Ip=l?sLBU#_rtkWmxoR5P5%M)Z4e%u6A01wO@}d)!As+VeUsbI!>|2G!9}%^kNJ1E)1ML79h36|
L4muw+e6{m8OwQ9Cs7^ktM&c04Rw{T?YX__*I$7J5%Y7+;Ws5)4`cDgMN$1#=jl(~Urz@=9TVrpdA0oyac#>}KY`%~>waaL3ho=HRqu(D=}<j~r)#wk&*M3vn545o>u`fKS`Tb`2_4AJK$xisFj476WqScjoo{(T
VquCdR<397ekU<j^>yp>Ur7nacvaGV^3e-r#pSOHH4!-_v4@+-f#;v6bB((rjd9Om)sqh`N97CiiFr#it9wiLTg3yd<6pIbgGv9#1*`WP4?`&pt^Fr+wO6G9MdgoO^?TuG8|QJ)BQ;g~Sy`Pifu)HzsUd06l~0ie
wFU9tVRJbJy>W|EWyx15dj(WQN5vy;ugQaj2JOd>=c$K-V=tYDBoBK_Em=1K9Y52@qYaq_iACvLoCVE}b?t|vMdK-j<HMz&!<EJ9Z#T6^*KcR%nbFlH6*VhS6lY3{9~E6S0lAFtau1u!;~9YwF_Cs@FUNa{H+`um
2c1Z5A&{FzFOTC9;V%ax&r`db^NQ@*<%UNM7iB524QV?^qus?XW%UUeU)kZMMGuJ)x9LG0HxIqxm1T)p_q7`xe+4Nysj;Ouc^M6HRgJfigNKU)-OCrznb8wVr)v>iG1<#oe*-(q|D#EnIe{_5YhzmvSL@BYPlxYm
&)*G0>s#MnS;NPT|IhV1h4~dD+ZiW4v*j_hF&L9ugZp_oiSL(=<+}k9rNKoNOU<PX>3?M-w}%a38%fvk5iQdXftfdN#chvai*v;{@x8GjlZ7j_IYnWUhn+8nWxwN%#h<5Tq7+U+%2&-z-zk3GYIT+GwRHs(&B2y+
Kb<)X(OG4aZ`oi2O>p%i1IzKN{~2|I_xFkG_-6VsvErW{*=c8Sy^n?2uRZCVtr-#N)hQwAA?G1?S#h8U`o-jai!CY7SS|edf2Xmn4e#+0{s)Um<>&R&w-0r*%F%DEqd5hM+u?0h^N-u0ZJbOTm{%>9tM7R&soAUN
t!1(E(QAS4Z|Ubp9g|P9liM|8_stRc;Xe`aMFSNryEz|i-}gtQu^lTBX{CqP^I1htca!T=UGdGqdCyJhmuER!3s?IueUoERk5jSx&9^tR^XoeS+4(zvht-w$VKD*8vGoC6u{R$>o3J6Lo6RjB9YfVAbA_k(*L9J}
wVSOUmvj05-CK*RAA!N+Ki~0zfq}z`-4|0W3;EZT&oOPi*~eF3YkyT|b#3=s6TQ&^5#bvh;X{N^L%U!9K<7Uhao5oQ7nS+hO)<5x@|!O;5oHhIH_2(+M#H^Pdy9uV5sMR%-x=jO&kyZAn>i`99l4wD2WzL*bt{<}
d*!Dc6QylSPdPJ(NPtY|cnPK}>rHy0u*d0lJCivjwb#Zg5l6qx$%RpEe-Cs~>ocqQO*_$#LAgnNnO!#-d1Y3+LB!Q7S;uF|3&}%;6%P}+4NVP;E#qB>%U0Y*%3w^Y&@;d0d%iu@{a240Z`U(`2g}btAseB^-&MOB
MFT3^O{qb{Ur#a7b$?CC_1}9HRh{xhrK?Y+O&R-j+cAOPF@>2mSWO+zU-SR)Zz%>#lxI;}eM2|NkHN1ef$Gs&bfvqyjd5G<lOcig)`LHbFZtmiMR8r{7hAJd5$|)$F44EWaaDy!mycaztt+i0A-Tcr*Kx-qgF1#<
DC9yMt=$O8#P~;>ztywbx{w|a%15Sy?^%Ndb^n&OYcR2A3k|17nZMZ&B{fr3({T}A>(nEQuR&vFou!|@iye2vZ87ba9idJPxSAaBg48^DK(|Db6=esVW3TM(sJ$8!$1i35c~x)i2J4T+Ust`K2N|U?{hvz#-4|ub
d)4i#>rKCb!4FF-L-o0TeNDI5=Z$rQ{EU)l=33ge?HDJR`*r`75jP7QjeI4H1=E%5*MYCj6y!~b6q#$0^Z&!w6{R1$V++`@sCwPw#`nL6=egb2shxjS@e$!e_G)#;hI(sah80hT@5m7xDF@jZ17(BddtBpZ%~^FZ
cR{PsiB<`th++G?-C4_rsb@8Jpl84g5cCsG@DHs!o$;fA0c{y2F*{|ghP1x0wz6P?wiy5;$}$Yrh_YRlLihS{W}a*`S@gX7$yzuT#^qm8&FkfT>CGf_Yr&yP&vixe{Oc#z=`r;k$-PczVck2xjR6@F+WJ1a@?NgT
TFEln^tPHyJv=ov-b8*}5Coz0PQ)kza?Xy!^Mik1d!eP*N~xDe2ZF)rLPDH<{}Y*u&F4FFs<qV#9ZG@dMyw#p9?&$(`_^xU3|M+<2#w~%2O^gOHpo!_Ojz%_w8k_VDfPeU6Biwc-+0+wD>+)RO2WSGL$6)^X^E9{
1%Ty|WzWtP?m%+z<lu0CT+Vs$f?)KzhG}?GEvB~YLbB>I!ltKEY)Gl#|Fi1*aUan~!D*36Z#@oI%b5*AkKKpiWoK=rt^a>d9|MoEE49nXR)faFQ<DhoV##1vC9z=qtc|v(8hVN7kP0~XzE*~119`D=7XfuY7TbNh
g|?3hwi*h5qjinH_jA*&NXaD+pBAmYjO-encPq!g>Z^?7NFd|SGRK?+8nKXCJEZ7Hs*0Y3?x{t)`+XY`ofVKpo5z*Haj$52B3XUA-K`V%-A7PGyW8a$C3JWM%B&S=;{Yz+UL+XxN=|V|E!w&)q)=eMNm_E&2p|LH
G%J=sd8I?aOXz$9>b)3c3HM70a!sYr?}@h|C%@Bcg<YH?J44T<<Gs;}L7&J+S3(?Dx$6BQD64kxz{t9sc4Yq>RUK0&^B2qVso8PN6q%eD5{h>*GlvbqM_=<01^qj*tXXz0;1~@>m_=G<wAX_kB7>$;KF|7o378RQ
gt{Kh6cOPf!L=dLp+y-v=V^h~(Zi!vSKp=U^Jg6&2giYHO-(l)arb4tOADU`jo({W>n&+5?+H(BO~<PnA%E4Evme6Qby>G(F{MF~--}rjPYDf4(-n<23;P>qnXB1f577}Psd-%~1=GKnh;E$rKD!PgY}{n_C}h0h
B!;An2H4(|t51Dv2_?<PlYHy-gZda(BzmH<&%ZzUk$D4m<@_@Nlb`%!j6z7tyWnr?v+et@wHp0isYHB@4u0{a@&MineTh%WqZhdoA=hW8oj<%)NB<G7uXDL`QB9W>`6~efOJSWm(bFeRj!tY;XIN+(K+!;vwlHxl
co`9>YQBB}lVBlwEQLCdv*$rBZPv3F7V@B_hhjI6Ys=j|Z0X6ZbLPEieZ2%@miN(9StrWRlmT+QjT$aviX!^(U{4D*`?-@jixbJ2cU`?2VWrt|7E7sR)Bmr*5x=8fQTb=L!Hkt1_*kW%-=S4<1$yoL9tD_edGnf{
VNNT_mhW4K^Szzf{kt=n*sar7cT{B!CC$B?6_0@fBLiy<C1tUN{qv)<4Qr>AvB<sOe=#W?hY>H0%^~CK<XcVmjZ?233#C~lB>~x+$yOuxJdLfdPeUuCt0`lhC2Qvubtjv36K8iz=Mig3zdaoX0c?eTyF-Z)E8FP<
g_{>M4V8^tXM-Kvlskj@3H^gllWE%{zlmL86BR>^UmFA8SWz^cs!hX!NLx{{BfXJ}C%y@D*Zo1~At9|_i9-9YMgLw^+te9hbMpxkMGx0EQCD%3yTzxmyTm6-iJ&oI8nqjL`6-`*D>-}}g$HNj1#xTl(T6F&@uAN!
ec7N1XXUY@tMl7ai8nDr6X&UaBb{kwcl9wjO(PZQeJ|JQ-6P0nGf`i!6~!IJK{1PYaeYa@n4|jh4>9G%6%7?zlOMyMq0N7<Xf#lKTv%+fRQOudXlnfL|3Bsby>lzk?1>>05&SQx>U8R1(>Zm|!&ebuL<bpR!~V<8
+@_X$%2r$@RdZ1}L>|VByi?2V^>I5lP1}{J#bKY?Ct1A_Q~#HlpN|KBL8-yfCEcl!ndDLPX_8Q)-ULh<{hWe!%o6WobZ!1F-J+Hm4-8D&FdKmAvJy*=M6*n4GhK>gd1n<^9D9x;MDmib{Vou(D~uAr4a{Y=2kk9q
`6CILn<eRqDM|71srCDHtEUOu3G);2cLQhHTM6iccg=2UTqMvP@PxQnOiPpM1K;VtjqL+>sY6k4-M4SKWIr=HyHTA_T?xtk=gqmz1!-5C<=%uw9CLNRLT}QO*Eow~!{1+fSpk)+dDuy7%OentqiS_&@9TSww<qZp
>#0x2XQw5T%4K!>0FG*k3l$j$LA{eP6X5~10nf~vVcpaJ{RP|i(G#2PJ&Wh{izT(cuAy@!0;IiVJPcJBv;Ek^3E@KxBij!rH+xb8A%*FrIScTym7&+qL*1+2Sp^R@Pu2B-y?5`B+>>+z@7SeL$Fnsr<K^MAeJ2fl
zl_pF9l&4V*;~Vp)pv;pZ6k}bg%wq&SzlB05D%k!$^T*f|HU8qo8|Q%y*(r5Y!oMSXJd1<gAJ`^z40AAY5#Y1uPXA7f3Z+MEu)c3JD+>O7gJ-k!=;O}oBhn`XU&Z(^VzYl%jxHj(XBDRO>xAQY{L2)TtK+LaY^Un
B^whf2k%kOqh{K*cIk(Mm9K@BO|zGi@BdG!A4$SE(#$1DV}a!vxBE>Csmr}IM?WU^n!-gkEeCty9py*S1GoLTyTKjc8e|w+-L%0;zb~!nXD8Xq@0=5BKr)y}v8KzN?-OIQDOcl@>0!BnuNH>5tp%vf3>u~WLfEB#
axm7xe5l}xh4+x{h|G29LXasY%sOZXxOT#v-A@y}^^cLmRj0M1C3k|alu><{@iDoJefi5FbHRK2vw2B53S}vMtAC}@13|l~i4{G=GY1cetq&&|8F~MwRhuPGld=D)!xy)&B^%LVcg4I@A6%8$>q6)pD+ZKOQaOP(
CkRmU+hWWKN2P|o%joW`(CupjrxnT5DcRZab3f<TdF$<WYl&(7EmxyCEd!m|%W0#}>4UE+tyxd)j}O5^{>MoL!;nRL+wavO&%ZgFx0RD6o3(R2;SVS68^2}2J5jghQKb`jE;~c4*RR+A54(YV(d(@PqldeJ#v_N9
6>DYxv+-Slm7n?DRbSunD=~o~*O4iqrQN4j1FO}IwPmkwJ+F&_zvXrI?Zv4tA#t;>aY4PemruJ}m-}x)T^lK%Q=Pac@wHCgr$@d?gL^Oc*>%h3o5ykaCy7Nf`)7TXU!z@z-`bkVgY|7wxeedj>&a=mKgl809mg~K
XUQEcuSq}I8PPjWBl|(2#or-md#6(YOW}*HMQzFNxraw9#R~edubC<PRSjJMSMxjFx1+gVL-@OqS@Y}JbJV$E2AK`BA@7NubGr}6*E6GQy^sTOPbc$9Fw`T!3vsav+sl8u4O@3Z`B8~ygk8;^Iii|wh5l8PB;)nC
MlJUVQ;{_x{}3|sb^o)WjAc!&Ypt{OX({{db4UAv$;mY#<HJhOX1NC&?eCK>eJtxw@0ZylVZ8wKrP_8H?OsReiM5S+TI;)w1%2(qwH#6w)_Mst4H_8VRop}?Ymc=B*MCm_v=o&IHY@A~KcXzgBN$}VZbt?z431-J
q2Tir-MV@xOS1EfMu)~qx}4GZiRm-BZ>`7ctvAnW59ghqZydv}gzri|c3I-k1df+HOjHmVZIhjO9lLo4nL+Ex>Crz6Wo4z)VQr!7eZ!G)1Fx|dnMIF%yHP{=k@2Zh!5Id9hw~u;qbYSMQNww+v2%;RJ+Flge*>+N
zp<awhf4*GxzW@8(VGP!EyWqL=?jy2O&z0eHEF-=h5yxC*?FzqqdyyI#Ysi^&F%dQ5&z5o+nqGAud6+?wdiYY=c)D673<yIWx#TV+rw)G_o;EeF_p*HYxlRsA+7P91;JebGbt~}KmV`akxeh~crI`}D)8#MdGvDl
E-(O8GGbCrUQ|fFBJ%$Hm~z6b&Rl$G8i*)Z`ty4eD`@`Q&QLaz#GqP4*6<2G;(DM|CQ`B*eS}v0vK7B-0V|EU+d*XNEX3dvPEx*{%}}5cxD*PK0zi8!dLsc?6Jx$>p{;onRZ5ldGrPB=UC$Avg?;_+S3@bakuAy9
c@0-NFEQ;=duQRJ<kUng?EZEl3_*arlIV7*;%bmsOvwK37K-|^vLqH_!ZNm+!U}X&KrE@zIpf3%xF(h=uI|Ff60WAA6ds6FE^sue7W9nt98!;KVx1j93qk!nyjp%#>NGTb%0~)BRv?6uPLlpx*D88)67MSvX%RJX
?`@bjVIxoB0jUYcdkq`iV?|LzHD$43pEv)rtFZ?!qakJIK9YudI#%F@lFiJZ8k&R%6n5Z9eu4t}GTH>Jiq3day59cAhRC$2h&UZ#{cV;64tDM^+z8}GXoMaRYCeWG-aPz}+SH~JUf|tB%0GYkVX;YqEXopA5O6+%
N&_?`-e5TNWIE7GrQpiKkkJE9_lwm5bKyj171s%WNwz;5_5Tg~u@j{(`<t8ZrTaJ2kEVY&%>fF3HZ1Z6vao7aR6^Jk$k24GxDr}3YMf}S@Xn^PE-oHmx&U&3GXA2}%Ol(E5p(5qAQnDGgoL(A7AA0TQlORwk^tlY
z9c#@G)CO5X$`L#`D^*G9<nw9!b&a-h>WPp@CJUQND^a(qzw4FX>kiZv59Lrt4fOr6`%j3lQ$`en?X|_C)1-XQ?+kbJ9)baaX$^u`v5jPc<z4EjKFJDgv#Eidi-$c1afGgw2bIl#L9{$P`I9^&=#gNAc(}F3E&U-
1Ykfy_%bqjy5MN`iriqN(#r675@)P%+@dar=)7Nxo%Mwo_@sd5RJ3T$jOu^hiqsMirdWi2VP)FkO7_|L{1rXh)00c+z5CBKg9pP!12>;b6BWxXn^UdNACps4%c=3L?V}DD?hr7B8dzNUQoQ_Bqy&ysICxaN=xS)7
5dQFdbc*75$V4QfG8iPNNfUftY$glvJW#$g9Lk`$j0~izN-n7OD84gXM!-_aNCLKn*(pK#@6f7RiZsrQV1h=yz$%0gW@_{hl5+=Musrm%);hgsyOS(<U<(t`-f>GKb@S2fq)@PRD^ur5wVQ{X$d8qBf-YC6BG^8#
0P;HUE>;pC5>gs0tQ&cd+&&n%WN^HGRqB+^&N;-&dT1Zxsc&<gr}6s4CcL7yym%<iL2U4LDyvZXTs(uH`l3@!QPnwKF%K0@Fa31x8mxw1q%s6yp8lahPZDlr;k)5h+nbjQ*R#&0IX_)<vFZQo|IJG&KbO!2{kuaK
wVhQTHyNeborf_6FQyvukOIn>-W0=zO1LyfN^~52bllKF0N@xJxPV$wJ|HZnaGWM&Kt$YQkFrqs5Yc2#QVbkw0ua<yuxwzOAR1Z-7!ha`c1-FjKHk-3kN}=AT-x4lAlmqFoF+{QJb*&X@M<7VF``4p7^3K~NbQko
qFRvHe=Hqu5iKpCzdp?TDO<l2=j~5_o+7(604}hAVy;$j#tbGVz&sS%c-T(L>U`xBpcrthkccuoj7=QYc1T0Kh8n~rPgnKd5s$UFfYg-esu;W+tO4w5AaE0m3f@c?%UU`Ek(s--?t}kxm9^=P=2j-^GLGtQA<CvR
s|ys40liCw>U9T|i&qm7lNZ0MQGv)e*Gvl}IMLi@@ZF<mgL;ac5{l|s8UUuQeg<Y7zNDIj3{p-Kbn4SP!R1q1&oZKvm?%~_3e}GaHtX4mJW-`b-<_1J|Lc{5LK>n<0Olwn?t+mx+$JRVNEUrHL%r&KNo!$YiL7m*
Rb$t^+wlB+fT;Gce`)5Ut8YIfgBLw3Zz|EfZL_lz80$w1KVxOng^y{ek!W{GaaD1_cU>O^tzn|SGaXF_ESk!iVtP^v)VX>>ILdzFOjMLJ`0PF`nCg0b!phX(Xg+%KpbXl~e2fbPFVVi7VCoQr_UQgHTml_x%)VH{
9=M_koi64C;Pw;gf&nuX6JJAFz&7As2s&yGw!w&W5}qRl%1(wWnKY{-)%i6J@#`UBz2}1K(et}mG?AkzVW)w)ud5j)do{B|nazoG3W|6}7*IAIN&Wz~s*BF3<U+X+#6Akv0GNQvMow^I&}16y-emFu(gS;jj3oBh
u4d+*zTDWf^zG23qAuU;rXJ{VnkqIB;2{ymuT5jwZ3kcSRwO!(^qhnuGq#dq*hPYhQn-(=Ro#2_l@0mpX?>?zRocVpLx`*9U<8%5Nl*EYk8lW9n`S~N*5F)HcJg4LG6qC+%G`3bZs4H!{e#G$?0)Jjq`uMzq6BE(
W0Znyw(F&H&5KQ&o5WJcL?qlsBIaVhN?ay{c`_V~qTSOX$ma?F?T;SM!M(we;e?)?uExY>yo@IXNUL`@Y_OFBH{~i@(@kr8PkFtQ6>&#NRk<5b6A>-@<8|pfYo*^+m+?z&-;>}(E?l_S8aUh|)Iz{4d+N}Bx}PB2
N}6is5N>d;kvwu-V1GIcUP{0AMRUNcpb{bW+M)tTD$eMLHOzhl8qH2tN)V~S(rkP{X<2GtWz#c*&B^3SgvR=$;KEqTFktZZ2lhY!G7+Vk#lvlrO)#~Sp-DMWlpV4Gq?n@R8UNR7@jV!_5T^ttE+m3@>_+OgevS|-
cJxLfkZd;KRwb`W-kLD1o@f$Q9Q3MG#6rYKx<qHs&-bbQv1h<S$bcRW1Z4ik0L&_OIJSVYC=xX}z^Elb^MTo?^TjJ$yU!-LT()97EPB!hVp@#YA%;@9tpVk_LCdqb=P`@br_+O<4IV9atYCM8x+~=Jq0BTCZE(EO
PU=!JJbE^))_nA+@FLO>ioy&ghtukgNSyQ_#+KAVVnCpT7zQ9zJd>3ubEVf?6(}Ieb`}aWHlW<}dZ3Q*B;?3ctmAd6a8Xr@ADd=XA19$@3%ueW{3?hLFvefL#<NQ~j3xiEHQ}B?1zX)uQyr&sL-8ShuqpYip8mt8
ts`(-`_W+IJFl4tvLdXycA!kGA$+`z=~Mh_%6eloruKT=(h{=rmfxN{rlKbX^z1^Rf}K|8&>VIFBx)8o?sytj&<8-Kx@xUx)`SkvGVmWksR^BVYx#5kQy23@5R&H3#BK&{Ww;c9UY|0+PMYIK`wLYed2^vVnY|l}
4Oz~PLL*Z)fq-PmY8ooBXc}G^Dq5@xpdMhrOfCQfR<`tbx`c443pz%uPB;WU^zIZ67zUmf@=Uh6uMsxKL(Rd>K4xOrP9$z9QeKR>r1)GN{>+}zMW^JfG0&T&)3yQE-xr@fA|T`d4BT`k+I!Gc)4c~;@WqpJL!Qai
S!LHdFUzF|cM*fMa*K_~CrXN^Y}AIqBsA<Y)^1ktQp$qdsIo|+m`t)#2=1(dO9p&e+>H9z93Icg8ZcbRIBwdw{Tnn5YZVW1km~L>PA0Y%nk==3Kt8?^BBEr}tH*pUD@`lEiHI2)Dea*@Ts&U34k~IKGcit3f1L@6
gURE&jqqKuE7xytrkf#;BLPE@<=4CofJS4~P8OfihQ3Bo^x&kf)=&bV3bmfltb`(<(#}0mO+v^Zn51$j#-;A8Cays+P|za5RfzWym7D)`6|&x9*w8w@FqN8uW-fIkRz9XZCy<0!soRyU(s@tylgY)Z;sj(y=r(rC
k+LGgfBR}lwGkcnTsQS;KaW=k_3?!R1Le(O6F1+5>1o~n2V0#lT_hZ|fT-xKF6FyeioN-@(rj#Y3HadZDu|FqR92+ZJTB7cQ?_;v4y&?x!In%2czVtr1co%C_%f<(I1HwWfovvp6anL&EL>)LXOOo^Lz!uT#R$$+
x;z^Cw#GjeBs>T;2(kcDAB)OwGff92UTdj6-80vv*~jgvJ5&E9$xH3EQKf<?+T32~@Q4`|%J%#BA#5=Gpy#msQ06jF6s)?YkCG6!mfh?wXuNgW8_6{K$XWs@XtIiiG-OzqU0`@t^i3j^S|szYEUdY)opG5n^X;Ek
H-p5Mybgrso;qY}?0}XwHAc9&2oYHdU6m8L5yj)-vqw>#Ys=%UMU6xlA_Z!E5RR4zu#m83gsg_5ByNgo6x0O3C>32CUgE%n?v&`1E_&8x1bF~L@Pt!0Bk>=@<K3{-{370jeyUms+%A@aC@V5>{=`%DCbF5G5nq>3
?eTM?dC4+Z9?IM(Xh!s7pfcB=og_?gHLZ^*HM8Rje;0@)VTb);r!^66Gm#@d(Fy;RhknLJs^};-kaf8*;Mv_#2z~%=*;Ksx+;k|;WKir=*fz4_Z#dZ2)bV0D7m^mvcuIV9HlT?5+K?7S{tDd2gKp3S)@iM<G|tMo
zvS%)OYdzz5s0eNMn+O@oaVc_oCv@xwpM(?k?Udrhl4lU;JYOegBfKl1DkDk{A8o>AUH<WaN?3k7#vW>IBF{ThR`~iI-DU%Bv|Htx_s_vrX-f|lFl?XXcA1Decu<!ms!&qf}#L~XbjlA-gtUAP~tEUj@DH1H!z&%
@n_f5<kN+nk%4XG4#-%H+;(69N1BK_=1~qP1!-@Kas&HQwcW*GkKO;@_XQI(>fQ#!A_Q!_wCIvlw(1hhfE=b6e%i=jvJ&2uzkXiihGHm)+!*?FOgQSy3Zj;Pwz-j&8v~DJ5Y|k_RF=TX@E)v6urkz;nn>(!IEk#D
RyQrRo9LS@vqkayCbC#8j?T(7IIHyRR$@!0@Qamc`Lb^_k>_8<zd5nHZ=oCR`GYS+3F(2w#6CputkR4g|0&>hDYFg0UPO#(zU1yu9%#&1=Cqsg;9#cRYA#e(eMk*a3dAnvvCin0Sk$8Kx_+C`xHw|*R$7==4fH7J
oK(fpa1BR=J!D<f;vTqI?&vytcG0rT*7D!tVEkZ}1!;r$p5Zw3!8K_wUM5%^BF=eIUgpk}7-Eu&3KlRVrfklZ#9l<$6l~SwNH*vob^^L+4&F{G?3RVj9yGp*vGK1}dwngMD(vDSnErs^V7zuRf)soFUbZ5Qxm@I5
HM`+OT;KgI&kG?;l9b8{%#>1o`9}8td2ur09~t3O<SC)g+c!V+>*tw&f$Lh*zx*@~bet%D_~M3;WavW3iY8JH-m3g|TXQI6PEhW6c(nWr)Wjyb!H}w?e3v(jU$4bKIc`wAF4TldI(AYUDl+Dz1*BXSAUEUIAblAt
Q6(^Q|L<{US8T{kzS?GbYQI@_P}z%VKpg$QIU#`Klf}gwF=WZn8Gqf6;(avk9PE0gcviM{3?48P&`4Cq9o8cEQC$-<2F~u-`oi)oSpY0IQPW7SOO!Vg_NVKMg$HWDQf{K$)<AZixy~ejWIuXJG(5p{2p8wA5fvp?
?e}Y+@xS`!w%!Jx@-tyW$iEr=oothLWv3UE=|LU2@9P^^9eL9StH!PM#Y-M!UesVbhER5YUbgwxF&biMzTxmdmLw=Puy&pzN5ULba#?PSa0pGztz(q5JV<mFSoi=i@JcpREAo<}KtD8S>ZTh&K1Af`Rfk0Dqtj72
|7otOPUavi9EP~fs+P`h1NgQ8QZ3QtpviNQPx1>FQG0Voy68~w#3V>o$|Q8~lu9gO);M0^wC*Sd_u**tyrf31m>5P(q~J0%aw7JCkl@8vySo*|vpkS`b`m@=2DWfIdNSx@Zq#ZJ!U9FGLj6y>>vL)Gj}gnWiE@mP
VwC8xz*xah{B+_!h#ukfcR|3r15F`afiX2#saLUC0_NH>T$CE()D*bB49;TAv|f~~z!+bLc-YcN3M_EqR=QA_&d^p)$maMsE69_jl|cbc!0a$w#BNHS+$20GK8AdDiUI`ul1ion6>q;OWaAS{)6?NxgnF7@l=N<#
Ggxp@6)(PYAB!iMOoywD8F4+qRax1yf!$=7ws45bR{A8ie!}oH$jG7wn)XcFBS;{)W`bbuG?*ChC`Qoq8WNDadWV+@nIlCjKynT;(kPmAeEuT5><VBeUdAFOwwMymRjnb@-GM(Dk1fTkT<$&yxY*K=(h=Hz_csx;
m8DG!NrFX_GkcYF>+QiI#rxHETIiIHA`Xt&jBHeJ&`zWPl4wGi=Md)ldJbSf+7`(I7IdPfULM+Frj;*i#i_meR5aX5equ&0d=^D0Y79#3*6c9Myj;{jUd0)W^Tmb6N4;|-S|XZ6Fg&8VQD1N$<qw~XH$4F%GAap0
FBe0TTP3yCO+3oW+^^n!llTQ?6Xrp60mY1$Rg*<KHb!^yOM@c4AA?+@eeW%#I=?W{GjrxrD&i&^{L*KzugRvb4JC3PGrf-{j$clb$xde($@5*w#f^(uP2u%}perJ&HDC94@lh=!%jYIl6{$JRgYU_$W0ljzeF5h~
_Y=uqWu0CB@sm?K?;-1*Io+j2ars_ntzDblnNM#UwQKKfNy+&WsdJw%WH<mq&Y8;JMbB}6r-j*ve_xkF<zQ#KeL-wZPw{P&XM+a--&sjFWtYdFIX4aEgEfQqIn6B<^XF3ualL<I!$W6tBee#)AAnmUdx5<V<xZD>
O@y_T_xLB5V<Yub1r?cB)i#y60~gy>WjVUfxeb%|gq<1PN8yO+FhzLpvAEd}k=l#(AxS)gJyF9^%59w=(Pe|oGo_u6>k&t!32J+b6rtV6Oqu^R`QDe!D{Ei!XH6g5kz3kVd8ezVnI(5?b6ew?t8+J>D^Wiye<7VX
-GgQCi*460X|s7fZ-YNwA1z&hGbqpwoX7<_(N70UlRbZT=evbF|CbmW>&HE#(-VcIgSmy#wQ=p)2f4*xebwa;H6?3FyD>Y>_qrz;u?-XPS1WI?qnC|eJ*|O18C^LQq363-HEq{h)w5rR4VwWov!@l4Uy)n8$I&5S
(}pE|>k$uhw=JdL-8{9YC&5dxD0{892a7*93-aN!Y56Jm10n5UbMf*o=fz8dB{`I(mM=Nfbq&Fo5eqeWNaek$0b4FBkCP+GQ$myJ$&Z6Uy)`E#&Hst13Cq2ych|*hjdSBKWf6acsj*#`H?fCYk>RJCYf61PhnwL>
<=BfEDgDy@tLLXP10gX8?M*G`%Sbg#4=FXhjxYJ!7x%ZzT5r~S5jJ_{m84H;3(fkgSyh)m6f3>&tr345H@oG935API>BApaX;BB)lT$;_nP1DXVYjU-;fG}tMJGR>`<*eP<%wO!ZrqSEp=!B7t*dcWL9=Pm8@10B
K*h;3!%amm6PvSfA0bQ`ZRvYAAq(I2do|Nz2}i#H2ZQ;%O~ajWx5MLoXOl7K&mI*OQT@Y+@y&%oZIx{|T_MxEQ<0@>AyGS}_j@ZZ<9(TJnBN%@S1$l>D<u*4+5^{C8?)aJ3FF;GM~elsjuT7ECyml;`Rm0iA;A4x
$?N4`;~)uYgRkIqQ)d{bh4alE-8-)j<Dze|Q5SdFblq`LuT`aS%Z>XF8>`!yLvNqWzl(9z3w=`GcM-kCU*R(}EqB>b$Ed;i(ShF@mwxeK%?E5n8DT$@sf}k?fk!FlqekZ`kGWr)2pjVS<>~!Rj<4=FlkVBo2bzmh
bCKM~`^||bDh*i^xo=}E=Y7M|(Ysqm9j8-CyOmXq&$Yh|?U%oC7-@eMZ!zzq7k0zrL2Es33Eh1m)ePB0r3rV{C`*As^%>>0>r$`{bwmE1&&d_jgY%j}w@Jq<J)~f`YCC-(<NY@@-+_q@rX{V1vlG&NdE<TAMbv8_
{W1N21r1jf?FTb4dqbCd8^_h%pQrP~>BCRg6^k8_CD;FI3CyJ6ps)eVA=Nqc%PaBEd#6!nP06=Cd8MHb!R<GV>z(7_@F8)8tSMEuqo0dCF{jC!^V6NP->u`9sRJ=(v6TZ0S1$uNSc+DA>&~8Id*6R~nOS4UMXvcz
Bj+y%GjE?m@t^fC<-?yn(l6O-Co_VVf8gnfg99n+rA;yGuepZFQQggX{t?Zotyvkm{qtMT8N2;-BEVrEBunwBu2X^AlX$5Q1tU+&p=}ebjje347x$0Lac>K+UB3yfLrW2>`OzWOghyp*b(vA8<AQI=;c4~uOF=D#
Kg5F&ZON@Wprb(_k-<@4u_Q~a*Fn*;d)IlDEz#^bX(yYHop+W6mX&F2bLE%J>yu5d5_8Szmx&a=muu5Y-3)0Z1GP<ItKV_g$F1ARpS^ESONl2hGk1Gyhds|eV;#G@b4n?Xb#cvNRU%u>C2N46SIM=9=ije(&8yd8
kC@Z>*Jm+duo0`l`|WjUOoHUw6@Jx=O+Lj30W%t#k2lpBHm^5JSA!D}#b?LeH_@#VAuU-$b>+S9h0PT;V`ZfydH+38ke9)eDJ4=}75@ttDET)Fp@EYh^RfBi5A|&^tRkzGIpfw_RZk(kD^AI&$8E)t<dgz_$WUfp
rfnWB#hEL_@}Di^>%NgSPk#?bo~xUu_md;l6$9PjGwIoPMP;4QCq<3Z@5vt;%QHpCRC3{3lIZ9tIW_sUiBV78TfwLKF=y|4V{aYL!@spv>w5!aKNr2<!q9?QzrjttjlT^)?I)r6F%gAp0rR0%N8R@q!KcwVanrMn
0_0t9D>cFYV_74MPX{ee|6fas%LQAZtCcnB&o<A|`7u$}PidtM9qB6_$<L4Z+r>5itxpA!D?@Yni~pS;Bs~ZFk!>s6u__Jqk@H(0>B|ApWhEIyiAVWkFUffw`$KVbQ5}V+buU%TtxpSmL%TPPYqz84g$?UtYl(@O
y~|NP?`!+<{iYwuf%O;F>B#}Z=R3{)ulWU|;TdsH%LSbQMI(xNvoU9plhL_h6`ecKOSLBz8;Lz#x!XynqpiV7$3vYTFUB`7GtbR|$#bp!pBcIBrR&pm$LCuyb@L%(!G*0`P`?$w`{{Cv+ks>CUzt}w=WWT?^9gCG
KUoWVtKZeXeKUOo!O5kuS+SSB@DHhd*1K_YVUfdg(_hQUO`&nwlj*yGzv1+;pW|^$!ExzvRS)048%5&@l|ShR?>`@l$8r5$BDz8Mb7>YEH3fGIhf8@YPj8{?+cz)eNjLk_*lBy&E2%3aQn5Gx*C9&{7^&#?^9ITs
_2Q5eg7LnXj&A&%@Q0UyJ&l$+qi^+xIoP#*cfq5p{o{8MXWJ$Ful)<%9gD2|%IHAb5h{&O%Rl>HL2N95O>V9%I>}T9hL)}<pfU(uKkUfVjM`UGWQ}(Oy}U-b6pYGm2yFZWiM&Kia@r@j`oK8GdUSfKN<(v`siOm}
ZEFu*jVYl`m0OE3TMMz(&QG{*?A~NE@{1>P3qQBR0k7L@C#^YJHOFTgkNc4~yRBzqT@XOf-d<B#?H^NjiEo)j8_g~4e~oc>N7HSeksEV0fj_&)o{ka@>RoLik$ngCkITIu$8Bx1lRYJ?)yDs3*oKM{iGuMpIeTAs
cmL@JqeaW}?YTXBS(w>}h2Q__Jv}Y}+qk;*OHqk~4a-f{vqi7*EprWXsXq(lFAG6!O~)6Hsan>c<nX6c{oV7yPl1#7_hqMD*$IUo`PpLUe+`-2v<>;OQ2~|7cRvC3Q`2?DX;}-kT@(Dv$B)B#JE~RhJCB)n+sakX
mCHPporeUawc%eL@4Z{u2d;}T@ArYBa?jz>ThV*RC$qH^3qSFZ4Ht!Frzf|Er_1u3P|COscCRzPCy6-?cj2?$xotD~zY%9a86Q`F@sT-`sk*i0HW@vwt4Dw1oAKL`6D5Ja?ep1t8(op>)1z@|v*GJcaA2dT_mzDK
OM8>O*N2Py-+kSsI{_a$`B%5m%}f!mF*)r$QFkrfsRM;~eZv<YSrKLR^LZD|VUL{eNAVe7(e2q!0rOLN10?~&75`O{rFB26C4KKNKegk5_2SW8@7*mWacA*~vG>Cbt?TQfy-x*S&?m=R-D^mxy`h6cTZb8+y@46A
vn3sg5m{ALXB{2IH*bwX2}>8LS8r>aB`x7mw80V4_3`&lWg73pN88sdnSGH@DZ4snNek8Q>3KIHr_Y!F`<r#gQ~TLNX6ikob-n$sfsuWOS=VPLC%0kK)!*r{`PKJvjhWqFFKdB~8euDU$%9eT?Q>y)w===5F^$8Y
S2s~R^P^SiyTPeDDPJ8Pu@?oEVP!S_j}=#Er`=^MuTir;S^sUrw;rjvi9Lfq0}uU8>8+6$Idh?#_xZ6c|Er0ON5>Rt%SR)(xusWMdmrZ_D=8n@8#8<RDfeqhU-75E2MOEhwdN<!mrYTnCzD4vn-!69?=v?e<=UUE
#l;_Jb@P|GzyGrrd(-z%(<6HiS$owjJyJIx%}H+oz(;AnF~iLR-^CwUw+=PcJr@Uwu{Y0M1?&Gw{52KhzZu;s>0u$Ip9jzB@qgt}qh-@=l|H&L<0HF&%-LPL8#~)wQBy@b>F4ox&pl}$9eQd*8@aj3)V6OGE8ERl
qh|qejgiLzvnih^*%LEA4~Hq0-c$$eamVYNItLTAi7#(CN!_KHNv}~IFQ-a$%9_6Q+Z{7M;q|>GX|K(z&uzuKSM7Ppb4`(P-^FkLk4@?o6V<^v8$IohF{c^N9|5T?9S@Ir(@WuVV^MwI`Dsmod-7GiyA^w*(Q%R4
kAahqivaKMajDaaf2U8+m1zy(yUTwM+tHhm4+o=zyHhdKw?X+Az-6OdsljiDxidK%%V4jO_0M19(KETF6<r-~RyCys(E-VH(``8$;iK^lE4v|SVU>jfd$VhMms9~eQ^yT0>od>0rMC$?pEa@lE2rfW-61_`PnFge
@nvsi3qNdyQ5#31Q3WNy(MhpmK7F};<$)kg^HBjmnS={Foe5i4U8%V<DSd6<@R_-P<AattO{rOJBV$uRQB_gdn^R#?DMzzM-nk{!E8T^RtJyUN?RyE(wL7CHvZvS2d>5?^b4uTV7sWwD=`r~U0r3`V4NW1_`$fd*
g=?2H_=jtE&Ep=^XLH4U``s;-9S<8tLygJ<{ZYrq&{^?=YxmRQ?P>chWtRn}f)_iV0)LtNnAwka(@aLoCo#d;H=D0#@xA0-!NnJY&0{pQ_6+q$)=I#%Jlzmy*ZWoJy*FWf_g}9$_W<BBEZxZCF#!|vt*7aEkFVUg
eT~<<Gqsa(b(`NK#p&4}ZM)$`Q&*uKd+(Q%houWwwcp3nW2>>JneyYc1xW`;!~4Cr!#T05=Pe&0iRY)Hz@Kl!72_?n+1-<uLy1jStuuQduqA6-9X=gdd;g!!3n9|KE5#)-HIIW4O*Mm+$7SQwjp@S!yL}*!Qz=(<
uphT2O>uL%(M_Ml=Y`b`R*8Q}0nCP@FB>HT5h~%M=Yu(|yR7fpJ#7#%KS@z(|25TAzda`vI6vbrAz4Wmsu|zgiDN%gS%Vzc^|z^092u+;eSxV*pOu;QXJdseVA0#P{jlZDRp+N6`&@mgSG_TdCMd&P-!D8h+ZhP2
^(#Xl#e;iWF4fb)(ZOFIXZ!d0ty{O9RM6nX8<Us9-RYCp&(rsR-O=ACpH)emDQ{!LkeY8%k7EaG3{q=dCG~KLEi3;$(>pCYD@tD{3IFB0pT&HrN^@&L!)f`7WQ8Y>^ZtevZfNLbQ!=h)egF3X%foH*tyz7WI~Dj9
OWFoJHWBL58_cravT9XN#F5Pm%?5luyqXN#x+aJi4_dYq^q{|{l0eK7!t@Z#kQX%y2B|3vHLt|qD_8||bk-C~RH%qn@D5{AGX6SNJTgwe^m52V?Ue>UEBL8r+zXh@I5dKOpfF7I-pAUGwu;mk8ibHi=1Nev%bmr7
lwx9h<lOz1z~kx-U%EvH!^UG{r5^+*P4~d=lWPF_l3;dk^|sEW_>5@6A0%D7+taJknuCj#S*JOzVV(lL>-^j*$X+=T%Fg7j<_J(8u2zbM2ZD)lzeOE?potAPnFdkkL)YBR=U1ojh46uDAU5V^Xl)mnla;9hCo{-}
Mb+I;v5#?`07$iTb_9}6=%*rbzV7zo*lZF+<dz$#SyxZVDUDcT(X9!p`zbvutkzds-B2CgFSHuiTvj|$D9u5&c`3K|995GE4~|izww9<=yXgG7@XR))WC|{tK%R&cpeS-%Mz8hvOWldO!?&}G{P`6l=Q>gi107$l
@v$Ia#yelmDE94QvZk?|?$l9qz_@3<Or`(;c0T|%`mq;pHuSh8xxX#~ln@jf_+51k7i9y2@7?PY%B`(U)&6Ox!|mx|?<0hI?#7=U5Lj(!qs_sNe>d&&M}5OhSO!V}#B;{nqCxjrC8qW?a3Q$;8Ouz$^df;QB0%|M
0_2|C*ly|~78lye6lmPE@sjq2yljFIcb(JuBPrn_wm%~{@PboMWNe7Imx`jWME-09o}|KxKv)VY69J*w1-Stgc~#v>3*gs7gH?RpX~nbu6ZtO)>Wui}pNnIgD_H>rgFnIV@ogPLLAB2(&yQ=*y<5d!k)w_Z5JKup
-CfHY-v`Na*>NR5)f-3knNo*b>p#gW&8=rq{P1bm6v^B10srZJZEr2Ftp`6h_pu|TO?yf6>&4qy>03qqoNMsbo4s=->BIf~NsTANQNMSF3oDhcT7@$&m2I;q-$5UHRdYAEM``B)+}lOj4gvS2wYrrTKOZw%$BmK6
{RJG`Bj34?L%k*G@h5|`=?@DLN!{^l4TDr$J;9HKty{-f->qXiYjZ(m&vgS6BRdlzTibE1g&mcfb=7UJe<{ZYOXYU!sUrE!W79onzX`i3?^nYST@Njjse6$}v)zHmhGF^7`AeCJA=?Y}6RmSOS@#)#5iOmuXIX#$
N3Xrn|KTI#KLPO%5dqT?pB1Omk#F-^S^dGu)$p@F>rYSFC0gev&xNV=`9!`!1?fIVAGdW)N5R_)ldCI%+ampYZB;W{etFw<huKwae|b^Ghu5{GU5m~ARV5WiIjNzq6%WWc#rXpX_gP()Pe0ptJ^ekK=kL#XzpH`e
Pn})2Q7fk<EB608U->726T72>^##l44;S_2R!ui8gJJulY!j*VU#;zTt4;syD+Cpz2m3YoC5@kF14DxmN&l_yNm;WfBj+2xMWMN2W0n1nDL*BHpNYZ*BbW2j+n=~$7tN`0Ez!pl{Vy|8uNj$RkEc&#i`{EUt(okt
t*zOwWfH^B|NT+-&DRq@>8;@-NAGi>>P^|J51SeG4^=sTS+v=4=fj7=<!$N5Q$ZK$t?$#D4So7#`z0X>w;-IO)3<lcGt<dQJ#m-uzss}bna`K=Eoa$V;tS87@-a<s>z!%8!R2$=+bt7UFJq^<r5Q1Oty2Z%VWZdR
#|MT}6%+YCEtNy>ZJ*ZhmDAUSJ;yeKyB&XlPctRK#XH-&u~B>HOZ725N3X9}X>C~}$(`?ubwn}sf1yA1?Uk30*)2QK?t=g6Q~z^A7}s-k>#uRS2F3Z8gO;r^ceoo1@eMeW#lt6KFiT~Bk*}8m+Zo-vw}IWQMMGI7
m1;)W)un$UB`P~z9h1{_FX#T>r?m>7CtJ9gQ=7%oPjPXviHN(6b7h^o6wQ<QW%I*vu3LYV0f0ISYn7X=i7;Qw4bx?5C1B_)W?(D}y<Zx`w;^Y&;-g>J8~9s;FVPW6Dm$xh>F>AfCej+GuGNi0-N6M{k$2yNCg8K(
4Lx0h;kPmG18udv#Sxn~Ep>m{@v$`<2_r${?JF}f$xpU>?EfwYrO9WNRRf`sN1b;I0ZROqE8B~zKg|WLk12nVfwiHh6>~*(_vOd+AItxDqY2xyMKAfN*^hHeVfoW2{U^blN$VqWgj|b@#2@#g@mak`qd|d*36Tm1
lQSoMZLOR|f3H<lnN9=xtCcSWTMJcQxsM%Np_SLP8m!phNO5yZY@-X6dzqux4XNZ?kpuaAXE_yxvnjhn=Ue`Sl}GclE$Q0xee+dis&jWYEjc;ixV<+nNBd==@hi~=`^+BeZx1c2``r7}k%Pw$MydW}$j{wM*2r`_
(}T)mpTsL%a=n5$zVG%*BA_Wus1#s$jBuhV*z3x!@_5;KdpI$Np)+L22vdLFEcD_Yg<&U6SKT+cFRqm#_m7M>pMz`aT4i_haSr5k=P7=`Gzjlg6XTH!^2j-p4N(jHL_y_YLtP0c*WK|;346WQ)t}Gh+C#y856=s(
bmP0>3yJFutub5qfFZq2>-}+g#etvSZy}$9vEyIOH*K-8*}LKWf&XuxZ=Y}=d5f2WPZvuSk<F$lwfmO``wLyWXQ5%M0TIzhO~H}3QOm3I$I1n{G1t52%8;*%{gVYLLp?><<}aDye+o;>w3F-pHOyN253XWv2jft#
?npYcq{+1-**DG}0TE&Q=A8jx%4_#mU&Ugi#toWKyBtJ1rb256S7l%bW|RLkSQXQ$#cOOzAwQkTL2mGds+s^BM#b+ZSHV?B-r}C+{{C)ypQIvS{@k#3$jSn4ga8=wp1%teT#bU7I;wDgQHVQgYN@iSw8>Dq`XDFi
E>fPxMnHZBikcLHgG!`Kl7tUMAHvR#2q4pl%jr^&Y4Kz`slko8r`dZoaDAuSi;iS!=)XGRPQq*x)dzn%eqbH9^VdDuS+gd0*%v<pdqHvWCUA!%b2}Gk&UXHWG%=7pPt~lT#i402=Y8>kpAV&JJ)`?EA-$P)2I)U5
-K!=z%n~3|f$~``2=3skHv7@T$uU<TwP7Da5$a>}mj}%Fv6+FRJnTGh+-dWM0pXnR*V>yIKV|tra5ZVqYxIG`E#KV?FYmdrrBD3ugN5g>{qiqEtAkm;-I+|lL&QQBUN<1PkeH&5lxhUZUMNK19_o1mB4hbqp*f|i
w^<6OeRt^<8<z<q+w1$3*<V}9s~s|qyrj&lA1mz#ec4^xZ@clIkvl;<1NGher<*m6`EM5=I)V@C)R&)kcbD{QPbJy0<@f3I$!9gG!AI3!L4^U<$oGXWr&kHx4NbkNz3;_^L2GrJef14lGjZQx=^wp~yDSwy)c%jx
t*H%14|m^>w-3?pZEe-B)#W>D{nP*Y*^evvF#(B81NkBAA-6mIX@!w_p{9jp$3Z!n{HSHU3FE!b8;9?|bKUW)2|sAxd!J`}O^LsQ<)c4CF$25lEkze`E$Le$Er+i~H$l=dIeBvhf6RP8$Cc&hxktBgwKr?M^(7U#
8>%9cPp>hnLYDh05p~rIFr}%_={EO)8&$N{R4pt0TB^i;kA35zhe}(m3H>jJB{8on`AIq1A2%yaTe{Il3Y>4ZM_Gl{p{Ki@RO>mD4dKNMA~%!0FSB7`PhSmT-IdJ-5<ziw5n;ecQKylEar-CZ51FY4892(5<3ATw
6jDJAi|vEQKUa|_OkQ*#0e9og%f6O%!^1_LwkJOg`x^u23u9Y9wQU=3YrTMy6$uf2epnxoM@s+{Fe~$iCn?Kp1AjPb;~9HZfF+E=g<)BvxeUT)wvP`7;TEA>8jX!h4`X~X^t66cD%7?#QruBABat$uMBp&2Vn(RM
`k(|UrKBm}IC?P1L}ahDbV%G}1&1+yazs?^r6XK_{#B<ziSVM0MN{ch@+Gbrl(x0OldFwh6<w5e@Z0P+OUgMidgSl71Ba+=?sh`xvvoKEBj#F0wt^$}8ps6vGA=?watJP(>JeiMO`LoyNq-yTpN%c4{Wm?~^Jlr6
A%*eFt~#zl)u|uKcv)>J#pmc$)E6^pIn$p#CR_v{;mZvTA7RXEMM>LlZBqvsrSpd&t0kL9wR(587kNWRA~iQv*9BjS8r_kJwP`B_0fZCbWnGzDTSNio!NpRc%{rCGkskENN!e+-;9<UY!oK<%WWFGbXgqYM=#+$7
h~(6<Bedr73`l1FSCikLqk-u$UAco%MUlbZd4nIHGR>nuOY>i>8>1`R_0LS8zuir>J((L5NY#f&lcTeTF!5*W&szsuT^V($)9J-IOE_*YNH)lBEZ!2n^u+v9-{#;33=CZE898F|8hQ&Ba>x5;CF!48^NDpg7d`Fs
{qeh$N~m(w)&dmTI)Wkux;1tNmJE!D8t*v-%9IA);wsxQRlz&spQqRB$J0^!n}IL>Z6Cue)e~@;_vh*1d$vATS6@F({X<@6J*jc6Q9WyrNmr4v3!^{`hn4C1I!q3bSkfVTVt)RH@DrChm9P|^<{9@eBQ<CW_B@S!
V@n6ELuHYZ*E~sw{S__TLR8=u9(1mfj860*%Cv3lD*AAi3P{)Es^)G2g5Zw7v2imVUms7&3^GrdntJl5P|9_P@*w40f}k4r(1>UP>>%vji}tPkAR;qj=Uqjc{rx9_J5SqdclKeA_iG!UT5}Kc*Bk3H*843X?G;(G
R00NDG0)@ME0Xg#zVw+V6Y=_<tN=*T7;FA?xRTCMwM5sj_Ap+@<(7d%23Ts`5x<>9lMi8>bL$7!;Aqq`wxD)obQD(f8epKB{lK(V>@Wnh6Wt~n7DyuPrtzCk*nxFn`*&9QTKL)y?r!Q<z7Tk-ko%Ab*80E%a2@N!
EI{TY4Yo1296?^v4ticzrVrMN=}M^bogi3w2&eL#tB??-F1ZP?1#cK88(N7U#rs*yImd(@wRaOg2fE8Q>qnD^ia>+)xdVq+TXx#h<3}C6QL?r(^^XFiY>J!~PRNQ_{!mz^O1`hA5H9dSP<C_Q27sn0F-hz-vjaf_
elDI8ibx{f*0_4;UZO-F7*_JAye_;0JM3(>TAB_zFXMd?2z(+E9y%!Y@+RWyGK8R=8k}+<+JZvwDN3x)c=!~8H47s)W`@1;CQWAiUW0n#&*s_Q&cML3UqU;JfKl~Yy1nSDi$=-<8Wt`Vrk)C%2qIugO`1SR0?1qd
CFdRhSg;7$w7HoHOU$@VZtly3V(Mlf+HZp#s!T>qP{dt5F8oehj>)&pxnWDyaqln@?}-!V_1cQz5!>@!&ks?~p&gSKOPQTvt24Wm$M}&w8NH2R&J5Yd_p8xGD@kz2RpI?nRe|Pj=XYbybIEn@4a@R!FMoM;J*|xk
e77T0136=J&BfWZ7Hv2CNu6r~Oh@kl*+aRnN!T6Tv&A9bD`}m1tkGHhhld{!C_P#Cm-lD25a7+*l}QJqOM+h}*Ik*ltpi}T%@J!mYk`Bs+_f>EPc13C7Z>;_iXdu6S&J6TIPO^394Y5g^bnZ5U~5eu$IlO)=^Sbk
g}+q^*Nvy>yZz5Of4iM!A<_E_=}N@yeeutYaaRp?FMA&Wvr&<rp}lL<W|Y0<g{A#7)m!w}uX!)c374@QYkBy*d+k?u>qSeGqIC&<J84O|%0p9X0@Z&%r%UngCZzeX(MwHZ&5YNo%r$+f`T6njPq>|Tv&-=tZ<+r$
uKp}qoac7BgI-v)VzeEUc9odMs0fCl(p76Tzy>^Epb(uoTT7MG=a<1OJ;!@*!y_Z}e?g@+dj~62QP1z&YhBA5nOzGrkAd<N0ZZ%S_od6fiz$m)pr1+4-}9w8Ct1&lVAAj12encEJ-9gc{}vg|9e+QsC-IL4rbipg
Z=+3y_;mZ$XTkgQyGW`JteE6ju;9rhadpLatHe*5J=@_irPEbMH%s-MFI|mm>F6cF8^SgHb<U!MSeIW;h5iTd-h7iGG1OJ;l~c2ZNna6NHD<7<ouJ3B5VbFA+CNQxO%W%+mXiL`+Bo{OJBf~|vIpMr_X(mDn|tBT
+BJLV%)l9gmcyYEBMqhG4$aZU5d9%SN9JGrTW9ctM^=a3)wG|?z{((9U)TBhv8wXTdAz`h0pmXbLLoQ7JOji-pEaQW4|#HgS%8jR^3nYg@Al4PSvL{_%~w6{W{r{z3qB|AVeol<dtQeYzI<WVV5UZxQT#B3!)bD*
^_Tt{Sr2-k|CbvZ34=s<?W>hMwZGNxGs+MwJv_GezXvb0IKBMXLg=;28V`L#p}M<x5Ls3J%f6W3Ff&z7qJNusvN>c?pBuvME0>$ulQw13`?k~u(Mk7gyBFgu0>||;vK^!ewM-C{-W0ZyWuhE6KU-SVtIPeMZGtuZ
3aIvx91i*#%Rmrj`Ul<Wg)v|h9El3zLYGIpZ>6t)Wz2;EbY4bU1m|gr2G}RdscT2>`(ED=rd@Di);=Y6VN;)MOjhOAl_pTpd+obiVl^h75-{p>iDGw@FUEG};Ty{JJh9X|eZzps>)<^|q$|&Zb#7IB>)Lj)GRU7R
B3Jj`1vh{`3CI8rfwLhFv(!d*oy%OD68g|l)9*%;;C4MzxoAhWMH5SkAr$_*em(Czw#ZlR_PfkzW3Da|KCmDm$>ZYS&WRuwlD<~N<sc;j)7E?d{v&&7Eoqxp8dAlw3^dKh)W&X9hCs+AM-*wq^<k;JO{Hga0_87N
4FhW5hR*e8A$~2Woba~kl*KxgG^)E)Y-?H2Xq4zdgRync+PoP4SZplqFW9ws=$iuGJ-&UPatZ9dxj%+&N!8QAJYBb2STTRVPASv-N6|ALSfF2g+fi_H|N1<3lN}{IAqc3Oi0*D^KOI#2tanvg1oYJSY`K~`kyI%D
R&*IGh71%RwNpopeT_GZ<y{lOhLjkAO5g#nPHNWT!eEsu#{Vc6ygrC|kywe(4sx2F2X)2GADQ$UHY*18lh930OOB`9e$AZ@196V!M}}lp%y!%e@XL&6*3!h5Pb94Rqu6;|J0~Zs6b`k_5zs+2-Q(I?XLYrhwFCPB
F=DKq7F)_;#GeE{6&jbdxr%UI;{0?`T4YT1EhgB}LQH*UjLfkyL;EP{3<hkqT83dF3&_j>W-4Z%(3}E$MAL_NBfQVN83%)lnHB&-Gm93|;?SF>go79@7O$CEB8qCY9fs3l;T5n0Q#8-AaC9-&Eae%MyK)C}>Qt)I
0`IJU$BrUu$@C^kS%nL%5|=;e<vywfpj4re0(F8<t`G3+wvh41k;0cvuKd5_`0aO_(|tQ5VL?QKf8)D~If6a$%FR7T(7)P_fK`XtZZv&B6_4gihLmM<5YC-vnqF`#+FypJnwt3QNDNo38$-Khj*GOCx$)9!ipd<8
(LV$r1YKPMn4hhx8|N@npQz957y5jsl>&0a_Ow9lYu`L=qGGG)4tI8s#~_R`w^mzyMr6yN1iBE<o#l=mXnh5h6{6O!f^HU6FqQFKZ$N<|r_uX09K=7cl7y?;pNM0E5rQ~hCp)ohmO}Y4^uyYyx@~@9K-Lu3pz6q&
<&)dP37SJ-peX>JRp0LRCwA+!5K7)+js?KdU4`C$s+@pD<t?HMw<em0bK1!C(;|!7jg=_+!+uuwFP`T{7o=BHog4)s0L=OURZkBbH=dsg58m_pZIWXgGh>j?;=j@27{IFMC1%R5ed5vVn7v^3K^O9lpT0qOo!M4t
#c_}gfb^c(tIs>b4!OkBV@aw>^*)9D1T#li*KAMbSDgx+D@}}xza#uWBX7trHsj``MT1r-=xd)YPq8f#`ITBTml98yA`b%h8lZz!!ZNjbsVy0GnB*6Q;KtZumv8ivFuBKnf;j{cacO7Id&3;#1T8DSo1z`0K-aiM
vOmy@71?+otl$<n;N9lqe+*!;wg@2o*~cLd7;L?+eG#5A2yEG-iBpL{{C4mM!2;xd<Mv?CQ~_&aWc4uzOkEwqYEpV}h3Z?Hz!fpl9kE$Rjq9;!%1U{4Y$JhY&|vN50bSmDORt#ALqkf*vLYnMymd&qrhlUP5b7`~
!e7!;%Y(~_Rc%(I&^62<9$FT7aB1cskA88d%;nh%*{l7gggBx{{S;{ho|T|Z^p(^RCoJTSLndbzwzaV&el;WeqBSDf)4-wU_?|}4Gjh2~iA_Zje{tH^6So$sRVP*O2cii)1L1QFkaB7<Hz}e~gHTwws1b7h1(RwY
K_Mf{)X5FQt*L&oWC?QEADh|eNqxq>1t&%E!<bpRt-mx$7<iAI?PQbttUxhF;KYIj_yI_IV}(l)YqP(_z+dDf3$^M~LW!zAz8Mb7MFIx1>6Z@a;>rs{NNrG(hcU1exCD1FgIa8QpID|;+T#4NX&_QG@{IyZrLK(;
yo?&HeEg}JJ-_DiPk&&H_d_{(KDaL4OGJ{<D$3ld#Cfqj+cneNLWW8aKnCPL$VJvXB8g=0@FG5pD$T*7ZV`qUvGIzg9MAg)`mi;sebWB{A<AbeE)`uyIRgk}EA0uXvi%6}_#z;C(C3DdbMb3{Y3@ebiBEv8H1`eP
mNH=Sf;s8djHTxF^R(mD8@==o^Rm1EX<UI9+A7&dz}h*PxWF08_f#(F;ZcAs%C7IBzQY&0XszhYq`CQrCD_*<y8w$5^>3NWQ|NV8BdT9ZmbK%Cr0mf%=3k}pLrRrpiI@I5hsoj}^5T$@K+ItOs`&qcQ(9Cn^R#{A
kw!qKx)ez*;J#C8azR9v<(DN+`D9ByXL4t{R#ZIuv5@v*7FQn-Y_2RRJx@fmNf6<oCV|JKyo%L^#rL=(vCjwkw@rBuaiNYN#+q_DlW@0YaLP+a;pz7xzFu^{wTN0m@gG<@g5@kS;Xq%&<fcjr{jI|JtrV*`Phsb5
*KV~^xOl~^nAhfw8`YeKdXLh=@D(JF%EIj)3|^y`jaN$>%qy_l8)7Rqd8=Y$5L1LXatEA-qKEx&UI?y<bEjRHJbwjdx0F`Y(zgHs6cbMSLNXBSm3q9R%eDZr{DcRUO>dHwu>xZBop6|ax7K()ACZ?Tysg&dyr)`G
sa-%8bcCELdxcjuVtAoCr5%{=c&>5RP;|{lLOGK!uLJ&KNcg==M{SjhvrQ{V6*&RZ;_GOWxVVm#1CK?qp4I4lRar9?(j1A7(rr(?P{+GwBB;ShJigz?6jS1bq5z~98T{rO*g#F<*H6wy`KB&r^uie`2W8OZzj|=b
Jq=WKD5VdTn#<*`X6fh6&EMF>y;Gb?vPr4pg(}r>{GGqa2{q|)R75sV6!7CBuTw#2Ij&koN_)(bmW#V=MsK9|Wv|W+Y;Fjs40IlBy9+muzAU8*l|2f7CrnY#{!6FOvgfp1?MwQy9s_KeS6WT;l8{1f$VlHOfw?7J
ujbQDsj<L>(D)5Hy+JF{AvC{x0{>?3OD<=H(Nw%hZadx$uaQYkfyvwqf;!j>=y!Id%u^Za#R-Z+-A)>HeIDzT<|VXe%0_JV3j4Fv+f1s~a=A5_4+O@BN3^16LbeBt`b|zEz+Mb{Z*MBaLD=)>IWpgM-N#VnLpg+d
k%l6xsv&SLVE=eFD*6p~te@1E?o<pKYz>o)iR%W;y;QyxO*lbWkGhF0JNl&|fE#j&feIO~`{axMbeUX&*anQ0A~v5fW=j(<R}%vk1hb)6fX}|9@QNq#Eh2;@HkDMBO+1S%uYdu}H?w?$0}*K7)({VI@*$IpmQ0(M
>azO(7Gy8@5cH5+S7WvJZ!Y9QmCEh#8qNockzZ_Xr)6nW>pHW|rxU)abzuYfhKvVVnZ!0=t}TdqKP<rNq{zHE&U}!deTWP6k%X<87)oSYz|%{nhimMZdFm!?D)tU=CE_Mn`6WPpy+`R?iG0LU%)8Z7R;nGA-kmbt
PSk6SJ+Jv~CA1EoDR%V@SKNtBFq<V1LAm6f(C1dc?7%LkCvDF$$a11>%91$x*r)B#xk}fKL;1LnUej@xBfmf(l}H*l2I3mD1Cr;EJ?}QZVE%Mz?uxp*1s0bLo^2&dVy(tRdKmER`uW^7TpIFxt0mk<`8oZ-(DI~8
d~eb2wNmWq3d>Z>aA3K(Nwqb=)#e(>cFHc^Y<5KL&Z8IhRMrLLAG0L6$_y!C+bV)tP{sExBp^t4fY!v7alM6m=L)`TB8@ayE(^yHNioFhWqI~(1!1(VVizp3xPT3-NUlzlf7ye7`l9}l0ueoByG6Wir!)C8Pv0ye
vrF#2X%s$z%hJ5lA6pMeJ;x+jKatO9*>10B`Je7iBt?>!L$OOQ;L+WO%(J_Ok#Cl$kUUD%=PMDk_{nXPEy2I9Era)1aRVNKWigv-!c`ZeEx%i2SBiZ&Db*vWaRGy=+bxoE?UA?CB|@gp!`6!Zc{tR{$V=j%=W+!6
kL3l)jPCUCTXsK0Sx_L%&qVbYEK#=U_ydI6ZIQ1?hS?8DS7LJC>rilPgVFk_AiJ9}ob~b+gyG2})HM~dboOF2J@ug>jP2TIsp#63@1;;&%zsscbG@wm=~es)>h61qU1i<8d7lP%t|fNiA7U}9*c^%>GUxkoP*^_f
bq+B2vL~84y>{UMP#_3|5*CweN1;TqA<S}J4@ajGi5q`ySE`^E*YsB$#S7OjF7(OL+utc4-Q0(-ZPH8(5pdPu=$FYMB0W2K4#Os|tW^yG-egWod6!?8?dUYGr{bC9BreMcp0u3aDT#<a4e%4^rXWAlGQ5{ol6ZQL
!Fpq!W$zRwDe;{`j9}8$%z~j)N-<EpNU9f!+(Tp-L3L#!D=z;HnmNPl(ifDkZ6yhtZ!SvS<Kw+A7)cK-v!(5_X=({gT#Q<wvJ<^-Py!;bc!ce(SczJ|Te*>Xo0WR_YeCCU{NVJXgq3Eq4M#<H1GZ^HoSf~9wX8hh
weFS<ENBENh$aUy|EUuphGW}m4$ocA`&H=KgPG#$IT++h4VP_cW4>Q0JSa>RmY##(gxsUXJN;YzE?%>6#YzRXfv3Vcm<>QIEcCa}2&1SuON`ZD+jYDs@VlsC71STnQu-uhm;^zvUe)@gHSYOA)1~^xO^n1}?d>p4
agHwl4LNlGc$zDzI|Sr+0-J@<k`oR`aEh6ocNwn^EBSmYidf=tq`p{F%HcG861FTS+&APp<CBu@&}tVTD@pm50)l5~57xg3(N$)wE)T;$T^qBh3AO)*xcrpdDSJA|tahaar<SqflES8Z*CQ!S9w!(c+`j(6>B{NC
UEXWaTn6zX<WC}urpR(pic+O%aY}lqZW5uqyz39l3qes&+s*cCV_b(_pGVRWJe}o8P%s){^tt^!Rr%$p)C_wxjd-fQDh6fAq!jgCI#{nyviTqbnzTl`59^#I2!&oX8FHVJQd?@Cc}SOTe^JDcO(-vdsfH+1E`O`9
ebhP+UN?Vl3)o*7ACnC?J&T|IKn6xK(Tp?g>+nSnuyhs;=t?&rJQDXOCtv8rt}Sq%PV-}W)l&Z~8ef|{wszKfM$aA}RQKG;p#LQILwrq}!nAw;wCN54&a_|`%8&(hW+$p2S6Et`a_I<=eCQ@)Kj=<DG`8W4!aQa>
XoJmx45>2=;=yZY4rWm0BC+N=?d{e0`uw%XPk(M(y>^-WQCq$pSC%V#NK)}@Z%F+eD7ViQ9goV=hf197Gz#bU$Jz28`4$c9uRXlmwbY9KLMxJyl~F$83JO5~4&riYzDF*hAUx+@?_vDV&Tx+YXq=uancuiSv>TR(
%48o(KVUQ-ITeJJTr&IzweUc%n>@G^IAkJVJ`H1ZcSXqK4%f&2;-TND-I~``Uk!@qWSsKr94cO*lLL9EJ(vY<9FU2CBW7ll^H5K9(NSoWP4*j)Vp>CCjNd=x^w?xFnhzSL5$6i0%KLz!q$F(Vn(d^<Z#hnAC1+O+
|26TNo><NJ56b0!hzVBG+AQ-36<96YvHLd&v<ph-);ibsENRi(v}>Hp5einRKvC*~{?;@tgCOw)+Dir!c2Ob~1;ddDD^x^D$!aYZ<07fb07LM0$&+J76r%kV^HW^9I0Wx4I&ytfJ19DM!>l<<8aAmRzngJkr0~tB
;0fFR1P(B5swkq*(1qEyA>oFg+bDeFq9Md5Vi)IHQ!n~B>(f;bAq>pskpT#QpM;`gUAF1CD9H2F9L`9I-p{ZGZZ3q=Obs;9#kQAxLe##S#U$x~WWh514rg<J5131*nXt(o$XzVkIUuHm0~LL=NWo^N_!9fi7fKOS
0e`9}@%(-(Gzui3PPA-IeHn3z8U}~X4ih%&Xye;~Z%Ws~PNQN5oF;K>D_Eh|>!fto8VFalqu}1fnC;bbcqI`LEEs<Wh4+%Y#$vr+^E5at?+892U|oW_Y#d;Vgdm})j-5vH9<3C=6#5Jd`cr*cc|T3OQLU0)fZdUe
!-p7WJl47{7l%Lkrg^(65$^F9vo-@sn|+Tm|7AO^CM?0}-=0F$d%v*5MXVOM$_92u>sMrC)LIy6R|mdLe>OJtW2UR2S9UfGny4m5iE+o;59z#nr%gL(iH7olv81wyacdB1_(bs6C-@T39u{ZBZ*uK{#ti0_(zcI6
v*UH~73)H?ZnO*{j@}Sm-0KznEKOsSb!alAuV0=);iAJBPRdT=HNR(jyJ&+E=>0>=fg9<SIZ~LL%74*TVm2#hu53>wFks^gr3u#kKy9B(eR?cfyq9WWy9U*))r6ot6_1%R0oL)?7QQ_=coS$k#d<i6E?4#^e3{yM
SvxHe&2Z~YA<_<Qb_m{5c2t))$$v=Ry$fN8R0^Y8b-WHg)%M_kH4<C>Q$0XM(9jw;cc={<zg{8&1Qq7(&8za}Mqdvsn5qgC5;RQ62?>8ZF}WMQ%m!RPMWFPU(M&WW0ASCRfxQfVXlAuzJK^`iZ%d<G%Lu*4HUifM
Ki~XR-(z1iqss>LX~!AFXbFFF*Ae!#lQ9?QUCNbI<sI5I7VSTxqg*J?fqfI|^sr(nFHj7RxEVdcb5#Ra4aB>&Mx%XvBdaOMTHaaq05%yq1GaedYjP6%f@=I*_q#{2$%$6jy?;RY2`7`!^Qs8y3J7vbL<yKX9CxF?
P;6%a&PD-qESVmn*E@@gOaVM$tw=iC#NO57YZI{Nff|H7G_W#=T*VfN1Rs}0E<nOH3fJUIWdjYSi1MADbSpYSGy;DQO0(X}H3D`AHIX5jPWxg6L`Y&fed=W9hTNq9-qsW(p`1dX(8#bE6xR6Afz(lW^~kp%hBR|+
uq=duDmhfz8^(3F#Sl~C)l@9kFw4V=ab7vr0?dtHBvup}Ffj~eX1WmcfUb99bfxuU;F;C>MTQmzRx7O!>u>p7{~w&ebIrlmvib|))GW5`6*iFb8>VT0w+9Rbf_okEq)?}Vo4u>F2M=x9qpnuFt@;Rk2)Nys88tl$
9<ze$nc9E*IX5n*WbL$BO;l>=@dmU@=T|Ud7PzuE-~*}uQv)X$_9IU)RU5ul@*B)JLP_VzS(H0}l;hb_aBJ;kzN~DB(;5tmNy>nt@atK?fW_Jck@*(=8>5Nw=@}X;RLqvI@QEE_u~1(XY1oLUc+un}YvebEm}uWW
4Uk*QFZ`lfPF^kX%BW6zyvq^UBqS>ZLzem(napPzyS=q>=2tSaHd=}!#ia<YRT<qTv3QagAA8FpWQB}zZVR6`ip-k1NN8z7tp$EY6K_PtK+K!x7d)?)Qtb}R%+MLioDzjzW+Lla1ybe9f?3sB&UP0tIt??&$e<Nk
syg#eYjQaGB^ViSS|!Lz%ADwfXwGH$IAl*Is;ivpKlTXDKoWDi6oa8Rp(9jJPR*)*CSJ=2<-$8P_wg8aLr%4wjib%zTv9GFIX%@DXVwkYG`ZFRNSPQyRc~bo1pM+RWUgg3u(No+Hy_I)5UrsL53><F^f@{Yp}##0
E(#)jKc8dw(}|lh7C<)}p*YtN+<K4$4+4JNjlz32>p>|%O)-ga&11$<MIEsdJ=ZvpeG`RtvMj)<Oj!F{YdZLCP3U`0y<mwmd0JKa@fbE+AhX?OU|+Ul+x#DC>3PV4$00DDuNJZ#^d5BLMvAshU&9q?Quv)FfAB$U
3SyR43N$PB(uJwJJ|PRrSun*KQ=PrS<2wyg;(;ZV{<BPJfvT2f-qCkiBd{W_E`miP4WbrnVo5+p-ZA|<8yso-ld=_-9RdD~zC?$z5!B}E;Q_ZisHz8N1r6i{jKV<;n08S9vB?j=-!UKq=JVp7miPUPI)x3{kOQUg
8U=~}1k-s9Kks;g57f8E!*7=>1?4Bnjwy8zQ251&w8wQ}YN+w>l8jv$KrL)&j}i`Cy2S@@zm-C@0V?QaPr|&&57ZFPy#?a#@ym$xtzN-$1f}mqsjh^PF@?cKmnF&g;K3W#l&7w3^`yDc&*d;iL?15EFZ@b2V<IVG
zGGP>+iEkUNWR`Y-AjY`fgo4Qd^Bdm;~v2*-(aQUM}<99piDYvGoGuiSyx@_3_jx$y`HS8Q;6++7cr3>@A-8BW2U+_mToezbyxszTi({P&HRN`B=rGLjh+}%I%Xyie0@ct3VquDV2=2ULsb)#4B@%nZ@>nWP2Q=p
`;N|JD?HGsOSopn$Zp@TqMj{Ly;gI8<mY@6KGK{p_h<~ck~}Ro@l8FU?qRiO8iwnDO;kHW4d?h3;U}r<Y;IXR<XG}f>GR){$ukb5-Kdu(y1e+zMQ-k4K^v=Lqt?{IdbOKVT)zShn1v4`>=>XlGcS~~2J+EVDM!+`
zwx|GIEgPe4E6*^J%M?bS{%~Nk<1KWT&rtVSpHhy-A{I=HPi{Z{wzAB>&`gH#r7URP`G{$9XPtb+RbnPhG~${<jJ2LjFt1748d4W>t`r*-OZPm^Z0y*Hvy7~<(~|6Wq|5G+k&`>L;STy*N>BZ%c!~^=n)Ufokbty
D04&0@DyYJreuJg<`x9P*cf8of&Nq`zOqLb#Lq^M-zXH6etu5APvnWhr&OWvh&3|n!Itqt9Jr#)I%0g@SLs-LsI={r9-`Q>9J}FR<i;%W-B8#%K6yfMDuw<^$h`_j5pVt*b8d=u`1Iwa`R7@5drugy^&rKzLnQWu
I(+nBo9bBs(>mc0A`9u_1C)$q-m|$XFms2d0D9^i4~@dwuUgj@T=OVd631&iI14(gY)I%e=Sc%dOb*t|w#PL_igFdJ&T&~X2@5s6$tjU$U#+9XF|j+$DXI|Qy_xD?bu&Gtxy%C8pF}I7tmA(L+Qkc_0VFd)gzMF`
eg{bxY!}!s<>vt5`qDOciPY`&98R85sgrXv<gSl#D5Zc&i4leY!yL##j``qr?o(v00~<9pG#XVabafPkamV8+q$8s6>}L1;b4x{kDGcM^+7s{4SOTS|YA%NKSJDKw#$0?-9%gy@4&gAou$Pd@My!T&`!l@X+uowc
u8jS~zkmR;v;#x1v3MibC^sA{aq0?p7!lI%bb?Vo^*vioJ%dafAY+2tl0lRi;^YCEX=`yVV$kyfgEH=f6#6J_(QSjcQ7Dn5Dc@+Z<~#{sHw2E&d*Bd`MRXsH(#60Pqc$gHO9f^k&yVL5hq)-D-;9ktIwepV2Kc!t
y~KzK3Z~1)H!rE(Ju`I3qrq%2DcIRy1(>%<_aC+WK^xS(85W70go$<_A&beo@0Rw{)o7%KDyoj=<&qzQYnJb<`f!p044S=*IO6f%VsRvIBsUe)<kH4dNsK2LeXQE)lZ@+Q)7%;4sqt;ckgV~?3HMCy%#8t;CRAW&
7R`$UxPOaZjEwdcrlx8M2^VkH9<|jMUIwU_i(P@x4Hpw(dudoG+vd$nI#5n@4F@(STC8nLdKm2$utKhC!8U|hGr!c|TpP<_PRnX?i?AbB$g^L&77D6nTE0X@;#Vg=@|+Lx)O4BzrkUE693m$a58*1|4;w3sU?r;A
g{KeFC7_IW_}Km&D|PAtf?jjm&pWmG+gRycnUI^;tyukA-3A-PK4t+9T>9N*{$F5FnH2&JlH8??YhC?q6ghR@@-%j<FNTj*T{EK=UGxH_*%4`u&M7HxaW@y0!pv*8?5@1`9G)zF?oqt#jA}H~=J=P;clVa9h{KS4
kpykn+>4mr2Z#IEO#q-id+!gpFB=n~{g~Hr_z+>{&#P<H;F!yH<i50@G|-lk+&<>x8@VF9>jr?z?LqZJSR$8dRg7{?kgBLx)a5ASgxYt=8<|nt>HxG|23M+G7f4!-9P21c>Rf&FgByRr7sS0jpNUIrO+#VL7tmjc
JS!BNtKo1G7yPr7qzSTwP4ng}5t>BB`xRD#VG?LQ`^wv8p&h&~;I(CP7_?Z2f_?&OY=&!`fEhy>1DUgW=X_!|Qj{2SRI-iMUS}I$x<T=Xb@dAt&wXxwZET?`vqylcp++l*TNYkj2PUr_(E1BJom)_{5Qr>yqzp{Y
O7?SVi1C2eZq0EYN)l<XX_S^pK3#&j{vteiirt;ch+ee_ZOg>Z>9g^E^YTu&?^RC_d?5#YO@lX3T2YWObI<^!E8K)~VvvllD(#&`LLe`5@Zidr-v`Wim5xfP(CzvzMm%wiwA)N_5FHsBHEJjE*9`GDO@|*~@%}yX
^M;|D`8UMut*s9fugdN8BOGQX#M9)dJy2uK724GlWgga29P?Mew83va(Woo5icLY^Bcg+$<)=RHSSu+%rHPSdH&?zGAH1Q@^`xE)Ix`3cS6<`2)Gvrw>{gv`?C?R7KK?Nj!X~05^H^d}M!fwZE8^rEDaf+3JOPDF
HW5`1*ABXw2!{9zCAJz}crbTcks7Ss1XzIhL20UzfDEVJ560d?J}UHTl=GJ74+EomkBfO{XzrpnVhJ*QRx@}q<`4pvc{A`=`Wy^FYp}J2fqWf2pwwU@jEDYSgYlcOVlgGMP^Vp>{yRJ$*#Uf^rB(OQ3j^sSX7QyV
?JIV+AFwoDD3CZ3FDrT<Jm+*0e0O>P^R@a;Wo~112{wx3Nrfo}R^I13n~uoC&z9O%Xt?SF6a70_R&{Y%1sP%mJNQ+QSgUOAyFI-J3;W4}&dbjp90Q;89Dah|wjDC|i?hFUB+i7u1_$$tkV7l%CUHwBU4<DW)P9@I
yZOen{B_1=cR3XkIkY$A_5qUvnCI_Z(b0J@Z$y_-D2B?*^NsbmK5Ag2H4#<t{<21ao*jL*vhddpU$9D66C=^_uv^-2TmQuoC#{OvTo4~|OnRw9r;9;v83Y;{-r&a<!K1d#y-n>H|FW;CT;z(`B&-q8Sysh<#O}uv
3-b^pSYJtk4PaRPhA=6h^$fQeJ>d^{y)1!UPZ>qiOKb%tw;TtK?{oHn1%urY$1=Q3Y#9+67Rw2D{!Q$;_6^a$oO>J~0zo&px8KAjDHQj)yS>vC1rQjFw;0T+q;OJb2VdmuaEKiX7F8rQNFfFg4+S1Hit}C@Pf#S*
0s)_*u3cQ&zPe%M(J#k9Jec#YxwAE|$b3-XmcIDe`%e#pDF$+VcehHKk;P2Vqyzd&GZIgEJyWpljk+!`Ewfz+ZSar(#Ze|1vBzsdX16Yg_Z@Zw(uXo@A>cMkYylA!inG>b+%)A-%u3mfHmR>;u;6wg9Bl@l7Su1c
k5wAPB4wn@J=dS-E>S9nqQ+UNb2}mpG*^~P&1X#?pD4shdMfP2;GN#SD@b`1*M%E)OHghs--&8I$h`&ShZWD%oYT)J=HzJ&{5+;DS3BMWNc0#U^d;Lwk2V%8BcVRIlaOap%tV6k?=Bk|$A4u>71s7-pe-ApY~FPc
G5`(U3o~-8`sj$`N`*?%=pH^_OBiCbIh3P;QJsxt>vGx?MY(LTGWN&CS@GA-p+{htyC2}7WClx;MT*Lsw2pvjbqxRlpC3Ndj>%NVfENdkb2;%E$UOJc!a;~do{TDB!BPrj(Pf}+OL<%!=~|#94CMu})`;Ia6GD8T
4Q%zjOKa8DnE_8oLXj0Pp_@L2Yki1m-Jz2tU>6|9<T?kGE@IbWqjmK_;83Aa{w(4lAKka?`LmS7sb~p5O@cBcC5+*bH|^^!CL$Pj)@qCG_9;(GWX1h_?_Uo!+6|+-?+uzw-DuU3FKW8;&DcO>L5>+SbG?*R7dRsA
3*-*0G65JAVZc5lf>dN<+wrfMioh)_{v+Ffj)I;S7bb6~u<Z<HBMEa}Q@RbE#mMMP+0xK4L=S;H2Vv+t!J%V!ppr2avpNGW!QHfxgUh9r5d;n!BY2cVuCKquROSA>!E}YEbSB0;v@GmBQ$Fo69c@AA_$r%n{L8+~
W7E2mP)NpmUfS8C;4NCFUnE+dbB!zd5=6WnG_;9zxLV=tNkk6+eOEKvM#AF+3?~{NA}-f5wMGoN+826;Z(b-Jk^Yl$JkawlY<KyvIx-aAB8~2@sj@5ClvVV~M0d1Rk=?6rZM3&yB?(J6m;;i0ckQP-*r5O>R9bJz
3V;QGJw^0Ku+<V8#gPY3?U!|z$OHxKTW&g>E@^qwy?!508}&NmIkztc6%mLQYX_=9ou~f^<j}3(D_BLK2FnHXz-$dNyvFz{0&p=1V_%2i|CJfIAXmoc*=%tZn?nn91}N3AVThxgS%K^wO9t{H2BWhZ%Dx09N|I;B
5AN0&$mQB1g+1DBgRO2m6PLI=&m#Om64G)Q_}Ts`sev%+@%MQ1;Kn&X)|p7a9+U?eWYmC1fTVzzO$bzM@>F5S#@@o1`o|~@3Lv*vQY2#B*6t8VLqJfW>14Z0R>Tb|d3;$`5E-jEk7~!oQaXR(Kn<uf8sIscEYjlQ
NBzN*@z8X<sb~k||4eY`@s)KVOiRxU*^##=<W?mjAQ5?b)FnM3+|VE?vV80i9m;?8G^oS0p;Qz{VvHyskt2ma&GGR%1p?`8bzNi`1rY&!7G&0FO`M&e9zAdFxffAwIivu<PW&<$8|ph9z!Y9Q6-Gv+!{(g<)Cg&~
G=AkHF^DZDV)p~JjAV9&tvY|$?;Y%|2ULg@C@Hbf_9q3AzRS~73Ap5gu3k{-l!T!i;77=5c9DRtBEPKL8^5=2Lx*sk?q4~uWf17{_3rfks!qupCm|bc#H!5Sv_$H+R#b+<IP@Qxrw`^Q!jk`M9iDj3Besm3Da07#
34G1J7OR?7TB@>WX1A`d%wWMGWwtaUm|WM1c#|GYho$RQOS6U%)uw!&UR7aSEJ0K)GQ=(cg0zp({YN@jsFVhWPlE~9h0SMX^$gC+5F1KYJ=lJr+zoxShB}tXn~SwnF1|O6?Jnz)Gb)c34@RFw8&E|jY<4~H)ffkf
{OODqQDpb{w!=Pn@v;(Eq*#SJns5nBZ3QjuB^J>jM@>KL%@ZXbxi7FlAO}x1$!%Ybuc5Qim(WWH;VpQpmUX`LV$Q}+CeD)+B&!}Il>L5)3^<S1vX3nTkPthWly;*W%vqCSB+-rzm>c3Hbf5-|sQrn+>eXiBDAoIo
fp!FkEfm;;c1uY{t<-+X%K|_{@WT&P6jP^v!ji~jv@ppIF?4x(!}5d=RK6JF`GwtIWmU3FjLmv)Dy&YEY>m}Bp&flOtHHLu@C!4}BuONVb=L<MvLxL8-yGA{64Jl%T4|%>dc0QoWlTY7RPUg#NCnXX-gO!x=eYS3
LH8zqPbf^8Nyvg3#HL|;D-eGNy9`hrN<@P!yUCqdH`h*w0`O8cDxQ?lom6>N@eL$A1d($72RR!saSxx!w;~$~M?ronfR(QXK_LWfzZ-yrUOISlcpj=r7l8uR5NLHO2DlQ?I;j8g4~g2Ny0FyJ-KF0B>K1<puXv_`
4<2uGSEICoX+Cb1F`=VAqK?&ed4Dw5@I2JK@nQWRvq0Ia-tf}gxG3Zb*d55UnfZ|lZGSb7-GbOGEUmjk_-r@z;FoX6xk9mC(#14{xf1O08OH+NHS-1>idfRF6;Yd=o@?&W$xhF-!nK)()lrT>8f_Ne5hul(fo~s-
0o9!=#Fr9WezA$)q!;uNRO=IjWTQ5RRU$JxV}@+0j}F2`KnSZ%YJl+0T{dR^IJr6Q{ud+kYAae(R&7bjA0lbUI_Hm~IWA?YI-8l99nt`^4W6yP;E^>@Bwg`?MOi>oLN||4uP|a9(R?6Qv|!Y$a~L5XI3~}kk&l6L
w7)XOvhi!Pmhno=XR7}HI$|p_h&6FfCs6@e3a6&R;s!0Pl6`aSiv~PfOHL4s$jqkzT(mFlo@Hp~cFzzl_yR?vA{87H&*LAaMI4xe#D>f(xo8}j8PnFSz5O7)aG_)09KUf2d%RVxAngxB2&cDT;{od1{psZ3qL;>P
Q8iG_i!)-)UAfGtvg{ENG0MGIc_3VsfqkDIjwUBEvUvgH`_dWl>>`X38G(J4!1XG(B@$Z0+a)U1&V)2ZPh%Cg7h(7(OHIPju%^lSB8AQ&eS<fvs!<<1I>Nv^Pa2;ri5OnqGM@2CS#<MlcY8;8YX=MPF|@=hVhT0w
W?GIig>WT@UC!wzo0>`~H-l5ub9FT@C`UdQ^l<~j&o^b}Cg(0Nv`u$C;rLr4g;b9ZHhB3QOz(ZK{gGdM;7!qCwgGPOnEk6VU*dB%D1%T-64f?~a{XFyGH5GHI1U|ovcs`^C{gJKA-e@)6zcoNLxB@`ryKva+Lk;V
NGJFw`VIve&WmXL1qN)RK@D4Ui-n~#!wp%J(+4HOZY%|{9E@}21D{ZiHdzXuhmu(NLyMP7@%n<~55pdmvKN(G&&pk$tJbo_hY_Gy{}d*@W}*q>bFve|?{p%P{q6gij!=$Xa02binK5_7!_M~<=;$^MMFBGc9bAPT
AcITXP6VDtVhauvXSn4zQ<Sl_E*dmB>*=f^Mn)lpYqU#hNSpu<YbFe^5{n03M@9%AUL*laP%ukCP4bH;7#VYW3BAI+iL4l@n;v`nC{+ixn(hO2;z%+_CPwHT6UWAcfj$Geou$A6X4yeb+^J$k>E<ziE$m^NSBu-j
*1RgBq&S{grxBy#b7trXL64(E6|%5Vq7z)KBQGj0@YvR;0uMAk#m<nE)wy)^>_aIsOjaOkDVQA^Y;iJ{D!wPc=Hwl={`Uf}Nj>w;e}f2+7m2n}ayBu2E&LIHmaX<6X;0dI^T5eohIr^<y_l~_JNU9r32rOU{YK!#
MeLfY0`G=HBUlNtWkL>?{09J{X!EOWE;T1HkJ{$Oy(OWV?H^C%2iYKD$`Cjqv{>qxNzfI_W*%}Y9fT@WSR-Q3AU}LuLT(KE0fD5(B^`B&umEYuq^$=>YEajGa!HnZ+sk+tfvAoT{UJ4Hoe7P{%A{nS?W}zc83t5U
f*UEq-5$1wF#!^V$FtzLq?oR_=l@`H#k)_7&S1^H;2QdJbOB3aw&yP&gXMs>hO`iv@*z*EP$U0V03wk#k#IHd!(Uido1TZ<aTw<5dI<HMDu}%Y&Ud2Haj60=sNqT;<!jPaHPE+!#(8vVdtNtNJxh@m<8DG7T|EDv
^%`$*yN)+mvnRxQbu=YExX18WM3T)7T2&hqF*!WWE-Oe!`2A+tvlBVGqE{DOEO3aWaw}XQNkt%a+0p6s4K~}sUO9&qdf;+Y=*`Kb=R_Kg-HDw5R5C$yQnm9Yjx!XKcL{B2zLb3QJeTwaCcX`wS~E*i6cBOcGUTS`
`DHJ1V*_=#(!-em>v_CR7<Bj3P?ok%qt&o=ouOnDu$;o_9(mm18feyR_d2l9Tl};9d|NWkd=cDiL@_^ipq1B}%qcPcFVKrHYnI87)h&tuMJFiQ*3g(QvzzHGU1-wh?r{7MVjxr89pQA6eN&aMbJ~8ghBQG2DEKqN
bxJde+Yy6h#?)~TlRcnwTf~fV$12M|5sF!@Q51brw0g!+3uh$-JtwL_e1R$h>LDy_67WejBLwQKgw@J)K762%GxwaoVr&9^elp}izf*IF7*}BxmP1RW>dt6=i(Vidl8V0-K>48vHj17j4+pCY%}1RHXRC`;#xyIi
6ccFs6091_tu-#3XYqNKP$)HTa@rNCtjNvy@EikU8|V2XlFAdFGd?w@REWO2wGKc(tQC_n_)?k~+YaVsK#KIMHqcI$uIo9Sh!+~kjkOn_B%l#BT!_zIz(p~>%%Q<QS0*KV4EU*8w3)pcmhr_Dskw(em#l_ceDxg`
W`CiSXwXZ<h?&J2jNrrgMh}Nc_$hxe^8--G%H%5v{kb_mp!2kBcd_{YMMl7kz@iFtWr(URnXmqvX`Fyex$KV#Et?!TldKIFtO&Ts7i-a(-Y<qZ4eCSA1{(4*njV_NM9cm<@Fw#WElDO8H3b((AoLIf)=OIR@^Yz7
97CN$7f5kO_rB_b&c(}w9w}!u3;1o1Nk&PIf;q1Z+_7Q9G=x8E920~pBwBP?rAEe*+0w+-zjKv3BCI-1TUzB-bh51L?ajRyhLiXwzMEb@>99-xBg}4KbvrOzx<Zk4#x;hQ9R@*vhCv<nv90LhP&F)&Nb8#glL^4`
W*ePd!6fN=?aFc)6v)H}?5&2Bq+nOclStkrD{ZC&v^9P`sk=ONZe85gf-OFoZ1ba@Y&h0NlD%Q-4rh<s`t)8$%9PoZQB*W>-b>k8x%N%;KfLiie~pkFO&tW1xedz7Do``kAs9?vanD~%&{jToKd|nc*yCVjq~23d
eQ-f%0gO{Di=BT#T6zwb2h)$YyVEY4G=ZQ7UUunS{<j00F3=Vn)8U@I!69cCBk+`V*#U-i6?pY`UnJ>C<wM#kq%G-$%>fGp-Ylss$aY*v-fy68QN=SCM=shO)xsfA?^*9wl;?WE0@goHlfV(H*YbMsf5_?BUNsnr
L4Q}VJd6oVp;wLd+ZYjAfaAfAJ<VnB8j~8<xLF1-j<QHs6;7PNCno~KSH!Qqu_8KY;>iJR(V|*)Bj+nypQH?JcfX=ON)}@>v;dJWlsQ1oAh!P1JTH;dya=A)>B}k4l|QG)P|bkB1-MGR%>-9PWie|ea|OA&ka&(w
e_Yj1pauZL8W1F?IS^cq+L=6fQ*NKeK}45tFC7g3{Mgv7M+G1)e{`s&9SAo|1FX0H;$U>^d}L%+fb_qt1Q2IV`z}yI7g;s4_a?DL@J&1sxi>}twdx>bz6KL=1XolPD=t$YJe|?Wn9tHTKcTJ!9igRdvRymb$H>Wf
a!;s4hV^j1w>jiX#m<^7u<J5e!1RhaIXvy38*ie!5Hob;m!bX&wHOhu+{VU7LyB$eh@+$**;Z)+&O2{Zjq2^Chyd&;b!L<l&3g;GAGh3SyHQ4(C1^jHX5wS~V5Tb~r(bPU5?*y3DVkJ+Pkb%(h~i?J-wPLOx+cNs
cGU7r9^@?x#i!p&rX1M!A<oLMna8c$i`K&8=Dsn~i+iez!$zo9!C7RdcR+esw1Jo9x7x!&cV!xIjwEy)3CvI#7lRcj(EU%<61t0W6`v)3S>4}Y-JnSJL+nuzH%o}AV^8Xk!m^m&nsU#5hvgKS_dRO?O-~_SW_uLi
<Ccg}*MY&1kbxQ)F?F1qjmhs(N?`rrU{3w7?lczgsc66g)&R8>3}VKxI#Ls`X+(?ECg1Kr&Sr356+$z{F>$vnXnV&;reT24(6n?#6KQlGj=qLzBTVRiAE)o-AXl@yUOI(z!2pe@`}pDZ?9TSZj9opLDNg^`0msN6
`#>OQhB=GC-leYYFIBy1OPqv(;_;7GbvmuRn*FNXI8BL3B@Po3E&+6_An{9Ox&Ea{i9>PlbQ8xTFVL73WE^urvRn<G@f1QuS_DrO?nWSC{f1;?eWFajcK+spZ)?s@p-r8H94G_``%3!0hBfWH-&t2CXTR84NAlf8
Wys_;YG31iz7P#^7?W-|7le;-iO#ixu0o+SX7q|9UIqW(T6@8r%@j?1bIK|z?(H<4x`1g59cLwQ>fwnt*-Z3h<X24DKDC)C*acVT$F=)f?ghY@_2`3xrp&nw>p(gl)TbsY3S{EOJp_{GM9SY)JuFQiMLt?)9&%(q
>o}jbzf+R|K%^*Eo0BhWWv7S(6G11xjI$T|cW8d9N8G@z9acPoy;LTUhx2}cdd%sew*2IzIf{Us>v-5K1!6^)v%RDtYj2>{07;YfO&3IQO~p*>7*0TdF!U52P&;d7cT;}*-*e$$K2RW2vBW@qObbU03a=#(uxJ?i
CxKO!EYF*3(W?GgdJ|W96$A8SCr!qJN5lY@*?5>u?j4Yhb!cUyZ^9c<V+PL0Bj#-b2vsaP_?tYh0LkUDp8~qf=J+(2PdqNCgcg6<=E)o`{yiMOCqt;Zr23xy&<5q)IuOFr!WiDV?0=Q~sK*>vMIy3E(z6wy|8{OT
w>@I>^`Wp7SB2KeiLqnjoi^1LfJ`6s6LYb7;_wU7ngT<Oe!D>({$~W=7l>ZuwCA^UnUpP3jw(I)+9;1y=11%-GY6q{q1d*D2tj^lwaW-UC$O`@vD;&cRu&RDY<A6pHiG2pv5sl?aaef3y$e7fo98zNN(My9GP&pZ
`=(|@F;ll=qJ*kKHIb8i8VtRomaean4@;F6U{`6PF1%?<U16S}p}~XJ*MYbG(k~q`eX4&XU=6#8QpI_Ih-l;)g4_^;=DK1~CDdsRa5_da;_3@YId+}r`XsWo6T&R2kz+=o>E8saeO6b`cHJ5<TwBsWIB|h#M1KJy
Bo(_k4T@Ho4%F+>ixraO!6eYb>w%X?C|cRREYfhr=emEH6-3aqPsNz_L@a{mLFM$@4eOY(qxb%QCYLwxpmvX|=sfSNmwA5t#NiJokhFKo?yZ^1;&_pl4cibv`H^C+ikugPM+15n`BW#n#ID|T03M2OpCBzIEEFJe
evL_onNnmg8dh$2L!xA75Jn$GYF&f|7BU7eIwwUhQlYn-fDILt&I?G6i}8vuje+@zIDb)Vp7~G-&Ucl=(z$>c72Xct!!IKec)rZbU+^*YGq>6V0X;1kH(oQLyIF3=Y<zo9M6JX0lM}U$kt$PI`C8Y>H3ncKY=y~P
-xtxJ<*7jM%oS5>0wx6^Ju_T8U#<2B1Op@uDJ~pml_p9xW}Zb|Zy*6HA~X*;gIaD05d;k?4H_j%A0;3m04@<kRRTzn0bem3BQ6m;9w7}(6%Y*r6C*%bUznCSREBhotUyGQ3oT?hiF|Ly3piF^d~fZ2uwqD?4faHx
I@HR7cJtsAC%br*AHTdL^0iKF9I`x4_ws6h3f4>;Bme%xm_}CJyhs^jAxu2ZR-DfnLWrbJSO)q=yC{AnGFL*{$^Mo@90h5aG&gZ2BevV(?=$*f^$Dou521-=uwS5&o8%hDT_099iDo@zRdi=$X<V)5N#7V+m(#bW
3ZIM~uFg{(%*0-_M$!TvMKD+-+EOITIUOHUW0}s05s~U~Y)`ev8F((>>uh7bm<5l~Y_f$D-<C|KYKu+OKUW%&Q-ksd$$R*!wvPQHI%}dKTqlt!JKD;`9a`DAyZ-S^^iWC1wA_oc^C{@}rL-)#`<l%JLrqPx@)isF
7Zmj&zt%ahug3*f&o$U?fMLJow^Vy}@horZ{O-_@obTk<E}<%0{W$1iKZL%~4#(V_fIJq5WDYyIf6tpAY-a|yHnTKHlX>M9Vp!f~cnsdD%twe1!6`31H|js=2e%s!^gMW^b<j61(xqMyGw!e+DJ@1?$7ZA2?;QLo
(NCYThaeSQ9OD^KIU4AE{Zm5i#e8wM9IiT$R@%^B&+-=W?H~QThqn+nbesByXDUnu^}tXc6&+aj0L>IciB{|O=jaLA8V=k$VK(a1tMoN%^lucGU+*S$PYEHzQVy)&fl&Shi!`}JZW^tMCaDVIjLR;&7(a|l0h?f1
ix+4p@h*&`#L(f&!MSg%sAy^fO_gaFHNMwtEMvA*I!`4fGbx-^n%k7%mAHO+HtJP{X;_Lsqp_XQCFU@{tm^gSd{Orq2@_S_Jw|CCdl64WeH31Lvj<ANX<QRsnM7F?>xA_NZb{hBPt)>7NFGhtS5kX>15>5vj=>qy
j2LnH36XD&HFp;n=u}B#UbA%hAKAzZCkcFEIW@fQ2h1>HN)3CBnh9&FN1(Y^BAX0ZM?k^dF$Okef_ruH^R$qSYBoikg|sw!(Hnez2bMGeF=BJZfqjR{<LQ3Q>g?8$O6^(a8sr=%@DaOni0<*WXv3_JK2WWi*3mr#
1e|_&Ws$&kkyw0#(8Oqouhc|Q25NnhRy!1G?|JbT^q>SdqOk$b9R~y$oNIX6Ycl2AhOZXH)z@RgeTs53)cisa{-f0V56l;mvaVuvU5p>=Wfo~jsItX5be&UkC4LT1Q`=#}h&683S3I&WRFjo6el?sjZIb)qO-(x>
Y9-wlwoD`Z0}}aYT|2ni&SpPbNWg4IZ=F}!Q<DzXI`O*@M7y*2ST1I#^{>QN{(?Z*XtT__i3kKbE-WXJmfg36)wdG0q)sy6VMKW`FQR%{Q_ZJ+XFh*`l1CdtLAw@2?$Pkx-d|%a5@iF_blkld#xZ|&nc9=kVHdsh
Z3_&bYTtjaU~=$y>`w&d-^ec4PKk_x!$A;mr#^SgnQ&3(wZh*--`EaciD6z&1@lnTV*y7bp;>}CK9)MQ(pR}uc=)Dv(@?`x9a6%aope_}iWyHx)czesR9KdHXb&FIZeAL82F%z(x3V0{9ziliNF+5h)VpwNM4>HS
$u)zOpzpTE53J0_AQ`c~8pek`6U-A5B?CnOq(tP7Mqhk6-p<LG)gMe+8<wb4(Ht9^5Gt*yd=mbbX3c&vNbH+yb!-m{fDmSk^QzY5H1u)TA<3h*qvjb~JVYaiZOuLR2*d|0*~k>UEl(Zbv!I_6eSn9DLfj41SoN)(
0;OMrSH{73xS*XVRWz%YCE4}k5@D>)dDkd{avq5&ylMkc`<^4_&M{e0R)u;KNZ)RcnIt)v3@zYcrMN!q?ztNiK?FJQZRAr8N$un#P`W_%Otp^=uc_O*J=#?1-1CNg<+b6TAU~ZAvj2Ob{6-M4jsA;=Wxb;u3r!k-
w**RMGRy@cJNeUmMv}@Y1)in~V14RW@_K8X6E%3WBtKAIpmM8`V8-}oM{kXM%il&a<Sd9lC`!eBP4vx|F#~QAL*b(5lq(ZVs`<fJ=!07mHr}#sWd}Oja8XtLFOaO^arb^M*FPtMf|uYwDu9paf^Fgh9hz{e0el}`
gTS-3?9`42x1_{}z%ES(xco@<QWVBp)@I1km^k&`i3`()xixzad4FhJ?S^Zi>x$bNMx)>N=rWtLk4uy_d6w||Z9u=4K5lzM;Rof|0P`rgb79QkNsF98-ADvU<X%#Yh?9R`WcVD*sf#z?GdEWngO<Gan)?(^%c)VX
(rb{X2>A*Xt#x_}7Mceto|2;a)92VPux}7|*IK5@lbBvA>&;@tc8z}o70~buaoOT_d=0(Mcj#=W6sUa50^v?!dvX<EqeH4McS_`o%f4cWOv&zsywHR7TbnhJFM}3(_siAw14jZa2*YF_+?SMH@R4bR$68mDSADC}
QusR1F#$0jiFR@9N?lAYB_QMaPSEaLnl~ue8VxC8M6p_Y_+yOUBQ8tL{bf4&0C4m+%s7YGd<D(8fb(Qu3flIHYu<+VK4Z1K@KcxtTks?4wzAnwGg_M&xZB%Ka#Fig{Hd~;TG_G%--=9ARs(NKWjI2qfriI573$eE
4#@J2>=Z9$JnHBBV<B$#*e)mOU47IKwgCjoI-z#HbQMWWgslM4vH5`$qk#jLk%Y-=^m0QZQLf9+tT2I?Kzhb+T)5kC`n@_FLVnSe?b@8M$-PXIzp1HzT-s5fpTMgE=FlV-G-o0|i*iUkd;r8t)WA_RP!7z4Bq4C!
m+8jPqQApgziap;(yFOO<E^E&Zof{B2I5*pyQ#OL7&^qr(~4m*ML$07GET3+R^ronqqM0)R>nCww{Nnj3=TmiH1ORL<+ZJI0`UAPHCE8M2nV}4K6!|43ph?eh*v&xpp6fVvDmDY%04?Z`7-|$sE`C~Q*WHewe(1v
p{Z(3`N*MEm0k3X56?EgW+*y4Tpw?4JHJBMf~G+y<Pz=~wwS06X)F%?`X1gw$aKK_b@1{z)L@RA#EX<ga!+x@dN00IZ7npyj=X@|u|3pW&gb2{Tr_wv@Zdl#H%%|ICQDXZN4zCeQ=3&IG75j?HsHX`hLY-3Q!k6&
bt#iw@8^_2&k@IZ#7kA?fto_+d55wW8>;~)b67po*4qLPN75(WDI4`$I9V_!6+E!sZe9#tT?7W#<|i|0o8<j5tsfh+TVhI_GX#1Af88T{QbI)zXmev@>(Aq7c>3__4%m3bs|u@+%d6<<2xa+vl2frHiQ?=7uqq6Z
dOv<Ufs?2A$~GOuiN{+*cZCu!U|@D>oFr4IR5G`FgX*GpI8F5e0A>ptO&o7cmA8NfK1rC){RZ|>R`<!45vsvfUreBWk4mZ?e3}h_8h#Xs8Wf&Lfx~&zA3%r4k*}7_jnF}5-<D!`8FW}Y+Po8UX*V$Af&N^vwc*O!
#Te{PnK3^2^oPV*iuyB7--r<$bMH{#>!WLXX01dC2HPn!@M|An)<Q6E<yb3rtRvoZX0}q#k2h_v_!Hxkw)S8OD9>{%*%o`^PwtRZT{YuUODzF=>@1F6lU^jm{a-iw1q7q`Y+f_6c{W#%;XTiUDciTv`$GS>nk<g0
wQ0U;(G7Lll0Aa>k9ts96}4<esQnKon#0+>_i0zIGbTqbCWx<4Q*FYPMWg(G4vL<A6d%CpP_*wT93!Ey@DF?emA`8bwJTYKO%c9y6%O1`wqHzRAvg7z450-?)Le-6uIlp@g7YxiV{q4d`YMo=aGK$zafu>*ZQ}A?
NoQ)*WIhjKbmSm~ovm8XyU=C%j_E;yr*AtKJ*9ZM_UuSrFR|`kyKpyM3xtm)X6b&xO!FHs*C(97vFgO&_*k>9rI=)qbOY*DhOUY*#K2>)c<Y{K-A^&06nuylS5g~f7S2BJX;p%cOdl|u$G}mMiEgP3dvM$~l`0M*
K=`HMzu4)8t&NaE`^I)~C1*9DZ`v3j38{<(vw|FcSP#(#KY-CO;;RMCjM9Bz^Xw4Vu~4Tchq}ee;^#Ob3@b)-iW*}+7AZ+HlAZ|HwKKTfq0SDJ1v~=I7Xv!T|IU#pG2V*fZoF&sqtd5YbSr~S?gkHDDv<&Y9I6R?
y}%tXY=3#Pbx+s9?w0`J03`x#V9Y{F<S7p8HBClFP^ZeKezBfA6OxFTV|rrhM2~wq`k*Zhv!kiZP@_hNo#wa$+<uKW`L7GB#{4dh){_*_8t`W_gfAcu0ruSebHsL+9fK5p#(uv!j$d=jHpjI5j57S2DSme9M!Up1
rSuuN(2ZF<-g9FB^kv(pg8@I0(QJ%=R&gZvMx+NrId6Jc`&xrV8+Go`4Jo@ATK7D{0_^XwNP?$roi+tzi=Hpc?)F_X(8y%ax$;gno;G)h!33$p6Ni*3yL7LUC&^Q+=2MML6%=mBUJv<V-q(}^D2H0LEm>jp_bJQ+
EL(hSA}=*pb5}CVfS)HSQk|66CT%CV&}L8UY=@{)DrY=eU^Q~0os>PWS6B4nAG7pQJWx~a@n)N(+ang?ka8pfz^(Fp3NT~rwKW$Z(rU}MWtd&gjLELwp8se|!nPw3abgUOH-IbJM~w2@D-pulZ~hWk)$%q5atrf-
n&JUYmDJM&qxu={6p_6lrlt7|O&PaREpNEv2D<)u8H@9RP(mF_qxjYYq;kkgh9UB!$lXF^CU*)_8QEp<DSnHxaiJGBqj#g-$a{$}Muc1B%Jv$H3TKmfSP)5xltCjhyB#Fsu1l5u)df(PO{#y2ehQNSTjtZ4Ro@Hi
i@jlHG%y}*dD@Nv=pU+@BPWn9qitr~722CUn-?;T`_i!GPX7k{dpx;ahtiPIOSUipOW&~UE}4e?lVz|5>j3Y$3Kx+(95p<MLos6se!-38o@qIY7rBfNOK0@gD%YHGcDFy!O~ucp!lqeGAQ<4+YCvc5U!uNuq#)Dx
OI<jFss_7*>+cZ;2w;W@kw!($T44^r`qi+oIH{n9S1e)$UWNvvv=Y|Ho{AX$dq}mn1h_B_T(LjHcqpPssY-3fb>NIt`^VV0$4tY=%@Wg<0f&q!LPZNkzJ3b}U8(A>u51E26cw6YUUxK978(l-9{Q3+idiuaZzcWD
6typfE<DRdyd}Z!`cYD^&@p=~T|6fr4GC2#DsR@>OcNPFaqQFSA94*Kg<V*CbfB;XIol;dvxC7OS9ns}6SPNh(LuR+iA%{<oPF}K*%JXv4KNT$u_-XsWqtx6eF!>wAFZ+lL>4=j7#JNT5C%?omIi9oSzWz;Z!HTQ
A63n|g2N3`-{;T=3E5A<X9Rm%TQcPLFj0OE%l4(hf%M=WTH2%Y^myw#J%%I?j|vpTIl_q6o4-i9hf)+^r?)-8zt@Tqx;U9+41Q@t@TIk?;7qnZ(D}kbf4cLC&poLgW_(pLt+?-_<6KOR3ieLxpOwoXl#cjG_@p8`
EhY+@5Xl}4C88QmSe34!gaU&Jkvc!~L%%Xfya_y=CMYeHxF~;W-hn-*TblQ4<;w|4^a<Z*548B`u2hTR%$p~&BRX9v+7X4Tf>>O*L4FcGO%qIJnM^M<!^xw1z+JoTJXGYcl5lQ1w|P%IpMNKzz<j<A3G0I@!$%33
h9cSeH_Sa4ukb7+&6@Z!!qvW-J09N-dCfyb-m@M7MbB{j4%nl?@z>d=9@v2PdL&UPRGQw##p^!=iaH=V2tKIg&56(N^0air`<vZQZ;v20U*1Yho6F>vCDr#wQ@W?Y3cANgiH>5e8<=Zv3lCCbVo*GxZ-yvT!w@Xu
i}5RKRu%j)EZaj1B1^gik`=KE*2qD;p<3$}1OX%|Zz8X=x(2Z)zZgC35BWn!a!(m4j7LeApO$-qD-q)6sP;5EFwTnVeB+Y!Q2T$SwBq$-IF2ry+B^L`#YV?XhS`YPVFy~P*Fr-%h$kNl7w<!!Cz1xkS96vUK^tY?
`wI9sKqv0;@pjOWgX;Vf0MPl>JYMV}vO3-;9SGA~{rGmI4fcZixF^&-5UeZy8ffzUG5mFUP5=8)(VRT$Qs>yBNr5<jTuOy_#v+O;*;(13)A3mNIWqno1{ne%sFmJGqx}yr_`Q9tflhKOg5T}OT@55RJT69V@0A{L
Z&HqWS3OiKW_fN2=P3?@Au)($*oZ6$0tAE(AQ)U;JUk3Hj74+=YlAO~<xG!^dh1>)CNU8Tk6Q{CABy@=Pv+Im7OF|shI?xd<5bT*)wXaq%UM{>Xf|?|83t^X3VWuKkW`$d_B`D0A*W4(+-BrkKV{3gpD#g_`DpUb
n;JwHM~bZt>_Gy{o0i*WubUQ1pNw2;{Vn}Wr(N;^1qR7r+G!>uilhIiydu~U_*|Ku18RFbXwX(Q#6p)Rrx})WWZ%>6pNB#xfHb&C_<absko<gx0l|iXIN=;ejWBv=#A);l>U;JQiX0R<`!p<*xlfYU{W0gN46*^A
t9)$6pQ|}6r+2J;(Hs%6bf{QDQ!Oqu(}SxK)^XH^$3g@^J~8$Rc@2CZ0f7KCJ#E-6Dwv*+QWdEG#3U=h&kcT^vZHsqA(vv740{nL;=(P=MMDuEE%&&vU1izuv=>?16VYaW;M*w$J>%s;f=gu1dnszIxNc<Nf`Sz2
|NZ!Z{%ek!FMaW1b-pE}`HWVAHmTgxt?+4A&=G7=f<FI!79BCkAD8XM$rxK@k@NT~0f*f3(9B@9y%xq5>v5g_BSnM5<an-5o)5_jTE<L)BG#a5#{B@X!`kWqGdGWtahOg^dPl9+yDxNkk3Ef>S22hzuA2Hwk6(J5
CKaxW0y%B&PpxhV0mBapdP$dvW6HsAN*|%)sGHV8o=8bY5&@np+2j2*_L1TzCtSlmA-}fsq-p(blM=E)B#>8=HTv`I*(|LJ<?6dBKz(0ywpN~5f|yv@<YIdEw0%qLkf}E527!u%sZrJY$dC=9X7<Cjw>_=$sMf#x
KuPEs3N|2+^5e96(bG}e=l1vjsT4qU!KdOGxy-){MM5&JnJ!h_ozjb$TCE1SJiIUhu#fasfvdYJ=^YJcjALC2b9-cZxmmhqMyhT<SOeN~=u#gk0drCF(d(P$*&DQ5$1|oMN1ER{j7|*@)O>+14Bi{(;He@iaTC)(
yGP0CXoJkLW2sUuOo2Nhg)V0KCcfoZ{K2|}xul*%r2(7~2?IYJl=L>5Hbwp3bp@YdGE=U_uJJNyG}}!tc%CqF{<3K3`NlfbOITipB#QWE#L}iDmuoq9Ha#Hgw{I1{&OH!#1B%_vdL55R`fPN7ml|U#DP&_nNTl@o
P%8>7Nxoo{zc*;-Yq#}4Mwg0bgx(J5@{lob8`+blcY`a%J}aw_Y-b}?{RHhVif(*-U1gHLo~_kAOv178ysBV<`*#R??LV*z_$?vn+a2b!nR|O!{xG&7odeo*z&bVU^QfD}Ss$k?w<<GYA|zg65UrQAC@xii*hylF
Mr=a-XrJsYF4e}1{|F3tMn53<^WCfj9ct-Xj93j6ect83)oz5GH$_KlOzkozE^+{$7Brs>wk^pFw&j5aN{LNAQE}UnVM-D4fs?1>5Zvt!45U1$(JtoqXza>s0O@bk%!*m9tVbY#W?-&6M-X*W&U|FKs3pQ<DtRQh
d+`48X^Eacf@<=QHJidPJoO_Bqc}ATlIB(L2(X+SC9yqW%C&!f;GBSm_|z^BVP;hNO?Ru4$t`Kp02_$Ro*Ql<Z(fTF;9oxraf1P%rtb+wY(^kVNC|`chxQFN{Q&+Hn$4oV+{hlerhzB>yhS&w67t2s#5$o>gk?mt
n0<~$$`2YWi0gglkCVc`0>HjMW=4QbqKJq}Vq#;^AQ=$w8t(=Yr3SbdcnYjKmFGJ+XR%vX(g%U=fRdd7=H3XM<-~>K8x3SBDi^b}_%X$a!R=~sp`zi#G%-L;!D!w3#2Yef3zs5*lR_16FxfGOEFMT`ZWaA^Z4M_4
Ttwez`=tEOJMIJG`NO*dw;>}f`3COc%+O9ZN<<I+ZY_Qnom7Bbe)VBUH`P0&BmH!rr!3)b)=tq>S>Qyk2sAZYltzeK3335P8;sW-o^85@vBqSBr3^<pD?d8_61f-nIwkx*+!DLn#}OuTGbkfTm#~}P_#yw#MiU*~
@!$E-`6k>XMWa`Gw>GZh7AszR7b9{s!^Lx<v8C>=g$jBUtpwB=9^JgsGa<b-ZgkPZ?#%HcmlVBKvwS|Bepn2#hs1fwk5MfcbQ`UZy{NA$7vVPYhMx{c-I=?ecrQyIRt_}RqR^>%A&qj+sI+#KJx3MB>Wf^u9{6V=
?7`xFRLP>5#M9iKkzYdxW4#>0uBJx_AJQn7COQ5DH|YRTd^i@;`~>ExwbiCHzCW`c_b_)eAAQQ+G`$i?+0Yu(u`Q7e2`;TZUH#)O9e`YJ!8u0wp?VxJ0|y{}F`tMfE^1+BHX+P-XGZi5b1*W*DQg)pRtP*z*y%Pw
#<@Z4|3~?P4{w3qL5`pY4cR}-jc(SkAKjNWOOzj-W(1Nlb<Lrb5hp=WYSjXX`V>IonpSVZISwM{;v9FFB&4!{I%QF?;1R8qgOEWNv!>nI%)~-hXbw3dNUs%ESJ0FfRA&@)91Q>+0a7_!ry&VMJs%}rSa;ofI+ZPt
V?Gn)#OxZLjy1h8I>U}&RlpqrA&HPq2sJ;u8dbX8@0ikMpc3d<Vz;4D6_}9<5wE-+4>ln-%pzO<+MCl<wMBfOJ@>r{F_Vh{!G+(oNX1gzej2WhrLkb;Eqz#bbf(8vt(7S|y>V$$OD=vdY;fLR+alP$pEV>Vvq-{S
AT~q|pDdE%0@O^pV%!kMlZj77Twz~j4nS`sT}>)zXvcfDl$$s`<sgc5DYKw^+^vzr9^L$3)C`DKcW0}QuGorwqWQ?!*At6c?%Ag!9{V)h<DH4ch?*Uq7QcUoX+dWx)?%e<%c8mcp<=nlMcj~47`f`{`G~YSY_p})
g>TaH-#2oiSYJ>Uzm~}rOsFRjr<BNLr>NL;9OYCMtq_8>&R<P6$X|?(;hQzg)7$H}HUNDPm3fUzs@W$|{)<?SIMC?ha+?QplzM$JCofNAC+3=#bf$@>I{9>l^hMO&V$I7dN(shnT$C0w)zXu4aOSNQ0!SrRJR^)X
)G(QzUSZ8uR>{|mP;nA3Y59DWBWGnA;!QTMAPTh638^jJ*t3D5KDstgb@4o66pFTRXIcP3d|TknGPAxL&i2Ezp_4bK-?dhPhvG~J3xm*NBf$jyvBry(bJ8*S_|T0{UbQ08A0Go(N}q&br3JOy%T}9mAAJzt8vZ_Y
q{2Qr#Z3p0g>&#9@yR&aGPd>hv3vwVj#u<{|2#e_M5!GcNZLyft#-}Dvi(z+5*B*4@Fw`mCm*9{Ymu7M6%`~^M(gx!T9VKDnhhstZP$*F!Vc(bii==PAetVapRR(YZa8p3Je1+zAy)!%Mgu`(C%f_@^}GCUlV%Ek
So6a4qo=wS$m1NXdfOq_utmKu{GCx^kO!E;JR?EqUKNc6prP~<dz$hk!K7V}Z8oKjJ!L<LMPu8z=c!_AA9REibbnq>5pnrvp{Kh1kQ=Bg4Vvkis>`suz^UcCDFDAkR)>#Ri+S2n+m2Ryia<piM=~2!S)u`vU|<Po
9MN&FtmNnO-~lmRGtw%M0Fv0Cdj9W-M0mI|3jEy==%FfW1NE{o@*jE@<w^)>r{jo)n?`-b7fV4qwiAc;Ho-v8ECVE7!^70EH-j%uk4s!IdE2i%)}IS*DM@XDLzV9-b+nR&&yclP$9et`Z(qSC<8rkD^cG7CNHrW?
5UIpPD2GA~FVp~!_V553B!5i8(?MVLhYrePZynD71s81ig&6T*-*g!|)iT79@$NgJuR+0>d7fWI>Ve3zb;vX=ZK<TO)dyQT@{(v{fR#seVMf*IFB$nD%P{~tmG@_HXzqbKc5=<@kkfR}f<nCnL@aKyZE8L93{mLp
I_$Dy|5%s^#brIC@Jh1`gr~?>Kd)qnM?)gy;>4Ok{ZGaX_jSyAIU}KEEo?8io`3hc<HV$5bI(b<(cbe+G7eO+>R+Yq$_k&RB-n>GygRbXXc6k)nQ?VkUVh)_fegDzA7X1dH7k7VXF{}u;(0M4<tq?cOaSTkB6xuq
VAB+E2+~lRsYP_5qNv@Up{L&N&Lvi}2o$ioKNHUs+i^6$h3{JSyV_}l#vt^Xkgm-qXa{ZmAxOxceD8=pJ#)(Zt#P5t$WEeQgR!(#fll%ac;Wh06qeR?>y*NW|MX(y*)gbtUqMRMTHGlc$jQw|-x0E7l$A2@c4@=c
2PBNyp+^oj=uIyQzo=&Yf$jnr(PHEpXWas_p3akb=K4_A7`sIDU<G<q3A;#M4D{QxtvOQJ8k69SsHxQh*~o}sn4fxL@gLtD86IN4sCILNR+S7Av?YVGacSMUZP;PWD<dwQ-6IUmsUyURGxo)8>{FwsUKuivpb72M
bLdf7l7g}r$B%k4!L&40$i4fwZk^mfQab?vgB%+Ifl&FC>3(gY&WN9~uyA0X1WC2SCK0&JX2Fa1kC%JHIHNjr-E60A{^eo_Yuz4lcsA{^fPaObjRtkEoh;Z(qW!p;WwZ>NwwCB5Z-!!+9_<;^$;%uOKhELF&U<TL
$>vkDtcnr&eHL9yStCCT6D^oX2k2}5m5gwEJDWxUQud$ZYwFJ#GC0;@PFx@w2LUD?At6ZxlN5v_EH`Pn%u9&jDqu@?jsPRNYLA*wD-9S&5A7b0PJdyIXZc52h9_4^K7Ek_FlaBQ7(_7@ODl6uZ&@QZR1Z?8{z612
<fb=ZS8iErXFnG+v@fR+2_g`&QxfuCbP;D5v2DH>Rq{JTBPBdLQUqeEd0?qmXbw>wsW(w=pm6SEk34CpplI!AZ`~jg961Dgs*9?=eT@`fQMxd0aw)!eQ!96$b8;y2mE|n6ts@Hj5}M^1p+(DPtgBrJ#1au47`%<t
#R;u<gAx)31)}dYxJ@;U#Skt54iQoH8O&CwdY!7$s?BGbQ*D(tafpl_bCXhC#ebHp3V|W7p~f>@UM;c(%9iV6LM2_KXQwO%>%iM?XGcfmj?Lw{K3Jz4_nVEgdME%4UqjTkrDs?jB#IV}_0>>s@G;W$M*A`NQAw2n
6fpT7?kiKCOEB|@^H81IT-Qd_bu4P_q8l}Q;#wRX*d!&3xOsn2EFe|=Sg<PdQ-}8<PQT^_V#Fxh#EM{K$BL1nXEOzy7N9vHdb!`FuC3!lt%OkMp-Nf>@lOMAsA%lhPt-(TO1~yldnC`C4AVDAiX%PgG>~1qz$@89
M5_j5Zufq4ixFN*D9IX+pU1hA-d>_lcCLDTV9z?Xs&{@Rr>s^ip(lE8%RXOGgI6QrwgMuELpAS=_x~9A>I1Q?a!!%IkfzdacHpoy(?TR+AKMCfYNVK(SCU0UhgyloS4=pjzKR<u)zNpTU3wS?Pc`k>Ko8N_N(#51
rldAsSe|w><fYTiMIOPNq(JNSXz{uOm8DznSLbKAvu%?(ML`)`;k7>_PXWP%W@~$PY0QM5sxIUyl;fIRTa`Yh$9foU9Nx0FX-?4K+|Iu&HKEsuwZeR&?aCy?l`Kds;zo%?WhNpuM@Tk$8?#fqfXH{qN`O7{Kx_wd
r$$Q=IfDT2C7G~z2ekEAT=TiJWkbK%v((1YQ)0L{M~h7wr74*)CWUNFrkC(G>q59Q20_D|=j|3R6tp05SA62fS(`Li+Z}IY4ytl!cxp+n=lL_)<7sQ+`U+27Bu9T`R#nUNoik<^xL#S=c|?ogIr3Z%=b{Fh=C8ok
eJmHG+Lxh?Zsn?hLb1rFevZW+G@eu{HK3wov9h>@48#VU*Yz4XB1ewuU}vn|mqtLnUoi{U`^+ae=BqmwIHPyv+TLVhk`GCCu(TU1MzGv%{3}~Z(&j#zVQ}-nR7+%Wkw(+p)Y5ekVhfI>dcJml8@`0m5s#+75<Mvy
&V=gkiz=$F!3uvaa1aOyF<D7%*b!moF(CX;(<~ondOG*cVk9@D!vmUJ0LP%kGl~9HNa=?u)@<;quoFbM#Y;Ey45ytkewSb^zK<Az&EiuiNN_`PKxUW*^^kvND_xEw8yF5Je098C%t-rN?!VVcdAdSu70$0UQ_Qzd
*`|i*lt)z8R_`tl)1+yDYm^0gX~@^lSSn=pzmkuas<gsH<TNHm(UHYOP0Jt;oL$}m@Ga#yZK|sW$4cUlh5to#e&M}7*KLK5f6Nh}>bIz`|8+N<+N$lF5+~<I?fz1ncoWo3&YW!x(fCY-iZFv5qZ%}|6qei%vdGdx
xpIb&iIid&V~a7~>hOg^C~#?8*3A~NB|+0JI_Ba~ahcwfI7I|N*7l2bA;t@?$W-dw?9=?b!ocfsu2L4%10$869KaV;t-*J`Fjs;T7$8(QN1Nt@7Rli5nG}+>#c64+WTauI+ASeyy6U9;_YL{d*Nk)ew`dP1{Bzg#
Mg=2YH9LMS^YlC5jCg;&oH<v+zK2gY-T06-v4$XOhh##z^lUWR&^F%_CIUkC7WoS=3z)=Dp*N#rNoR0i9ThsP38ga|jMSF_1fv5bXCrjJbHbAGVf}0meO_!BCcT!CLKLi)`c)2+U1T`UzB07&ojo9DiSy^^zg96E
6pWQYzE`;<UcW1`?CiinnYn}cq^_n9N?SB7Zs!huWoTf=C}Dt=rD$8ykPm1Wp+FgU0w`Z|%g>4BS!OxA9xXgXhu55zJzF%$%M=j{k{K3AYlC9GnX@*fQC;B>kf^FEu7c85g0B-7r$@8yfPYit)X3=Fq3gx_F0?+<
8}Y>ipe3bAr~<%0vXG~KknceT`l$yQAB7zn)Yzls0doU7$pTq47MEX?vgY1)%|nVw8umR2Ili&ngGaar;!3-zTG8TBVb^GF6IaZLGl?2Ygf)3=tkHmb{9&Rl!3C8yH%$Q#Y8XG%P@Bd~tRtNfNg}jj&1oq``%3w?
?SqxN>*EfhJo@pm4lP}oIhI7MP*=;nNnrvk-b2!bkzsa?r%t_SVM?>>Vsl)R!u*95n=<g;bN7T42Z^amTXsc=HU(WyZ9H6m0}IdPU{9ZU3L@kCZMI`TzQhQxg8UqUiA1H(nuk>q9DIV5i3HS=6Dzz0tA*M-M?4p%
c)sKn%k-qXziNDeandXrt1z4>voz5NqCa_WuO%o>13w;=CJHM5IxjWli-^&UL@5!z?;y}@B15wlxgxSB-LS@apf>9ZTkIy)rVxA%M4yLaWvbcT_JnD2y^di7_}~}8;36P>>9)b~JipXHmAEux$l{UyP7OH{Tj>K|
4r=1P1Fyf2bsSEO!YnQ)O~I|UqaFiu(kiIZ;6%8(%WhtN6WQ~4R6D%pTo$jGMp?6oM$HyRT={w_wW%;3;I%F-;yWxErvJp(HkX$H1h(N85z8phOO_R!Ra+oJirqOi@jC8=)8dJI;e=D3OHsG<*tBTj6;RQ5ps3(3
L+F8;>L_U)0R#?Dw`TwXU~)@~9db^^Cd-u~@sUg)F@xEdnC(12apolDW>SxUar`Mu!3VzL6tc`mk2X~e7+XsXjh5(zhe*5sn;PUnAYr^8V*`T_3&GU5$or3e2^*uoCsykXXe35Cjy?d3uaJHQ30F6vi?ka8K{bbN
lN@Oo-%6Zw`4{sq%g$>8COt-wu%DHnd6WttrGbm%W>{NI9|(S*aZGoo^MZzz3U^J(#qt#Sfzbs_oxJtVMDLdXT0t6GA$W$I$PT!NbBBxr2+CKGJS*a^<}#67gm2@LN16!0vc78ByU-81EiH6SD&cCLoEsWI+zslx
N&bqLzJO2!7T9R7bm8etkY9IUS-~<k9iV<>O7}I>ipgdV-8)>=W?pGK64~c>SESGmZq~~ukSE#iEiuSgWC5Q{fn(vl%8p?t(Vm(Tg;+wNK|0|$(t2zz&tTnKv(8>3{C%tZOr#Bq9mM&i^2*lU_=mZ0I8<sjj&l?2
pgwatYlN7#<vM{43i}M-E2HN^7Nlg6wYF3SZysW2Em8Ic&eVW`0=BU`8khIKVSj8cZ`33XqpPlvQ0QbD=4Dsa>k9gyGBg_|SuqbP;0)2Z%Bdkl{;I9?MKo>h9a-7~fO@TI5Xzgjj{V0+8q=Kj>x>Sa#$H0T*FYpr
K!T<`c$DsP)ZZ|A@B<F0c=Y@tIVd6EG{V@&J_Oc}N><F!QYc0zyedXGT8H6&FqV*2_k3%iOOE>P`qH7yx}|+759=@XGb@^QDp1SC=aOnAFTvD`r!6+944hGt^;s$rA9@O5Qs3k}+_E0TXIoy9GC6clk0-uw_%oxn
x0J;JXne=7>b&hRB}m@S^DS&|$W33fB3GK_jE_(?T&!hf$9ShUy-~qLc`1B*!+-VPEyL)#z&B{vLt=JS@Z%9>nZnP%zjz=FrWTcFE(X3m_k<kZKZyNQy7J8umd|CuUzQg@_FpDpCk|JFSHIu+WkxqxJ~%3j{GGh8
o-WBsnHLv&OqGsn*E?29c@N3UD4cKv>nXV-g5PvyO!@>=f?p(ptKzZzXLw3IqbC+U-@rVv&&cwVYzDB@Y!q6pPaC2Fh0k+-$^w<tPJp0Np_L9*FTuQVjNcPLSw7HLTnCOsjv6d`jQEhMemQsKWtKS*E)(YlOb6d1
)HxIxTfsB=lviU2{i=nq5tC`AM1^1kYCk1>Nun<YUTWZ@ynm#_5^^L$S5YQWmBV~K7sSK!VInk9TDJZH{Q^{nsI^k}-B?^nt20`uY%FF?L0cOUR_RBEV#l74!(|cxl05&kVgeIpE1X|XM4NPM<BbQ<(3#BRpd&S!
A&73~)H1wyKCc>+N%&@xSMO(b_{(BJn#9OOD$PwmW-{nc@~5t;y$g^Y3#pf#;><mh{OY>hyq#CbwWS&xwxSMahdsg2j~bSwnTGou*w2ajj4=wV8_8JV1H=b>l+JCE3$$+qH+7L?m7qjS=6ZmV!ImXP!dpNg)4_Kp
zb{HeGj0UEosD;LP>&9=gRw4li~4v)I&Pl{l;A!8KABAr!oWHW@yATtpL)eX&#MlAX2-&Z$E2U2$DA`#hP1909So0+mD|z$w>dUvy3z-%_?-3V)C6WUaZ(0jU=LKEDu4gMFrr^>_k3}LHsb?(fIvILBo$<|nlN0m
pC;^L95<f7Ma4fJ+%IUi3-h`o7D^TpWr$Pnk<YU#@ZYYH|9zAYD!!OX&6Ii!UmSp%{cU<!(7!6&jU%)yJ0AizFVT=64JB>>=!VR-2&sD-;;c&TX|;kb%=IJoq6jRxG%01Ojo@^bv>Q&>t|ZufhK=GjG#mka6;=;L
m0MeDbes$ZcmJNUL`Xf9MU{l9gQ01Rb`E8yY3}(uoVA>fuUH)#<R(j4gHS0k2WCVw*b&KGY{=Fm?&SsLBq?j!P-Vak&w*M#u!#`$tyCL(g@DQ1AOKBS;^*+y^Hns4O84d8a)e2Q<exZhp|X7zrwkr)i?|c;$a`9>
imUJsf<>g*ou{G!y-X*}IsN$dHgyXdHzgu|L++^qy)L!^29T=!TD%b7Zx2=AuF`Nu#9a#MHmZ^pw59Xo?glP$@=g{KTsDj6`?D0T+DAy>9^>$+%_wvdRyQ3*CC_e7@jO!jmEUz!5dRY!BSEAAdGc@zS}MR0+ZuE&
IMr}h7^u?%F}_^B6<kq1tInSgQu7nIttjimyrWdoScEwlfy#gLXoISNhe=GwjUK?J4U=z=@DT{F%;tx0+1H1-dc!zfDm!rO^VX&}KIuYtpX-tC(9}6Zp^fdU8=kG_A+}I#07__S`N6w+bzNQ2Df+Fx))q*%S0)_i
;OQ(^0Wu|-!0v`l!9GYSV`y1zS8g1|Y92!*Z!+gY$6q;fM8dN_ojW!oQb0}&_0$C=hBVp<Vxs_Ya_@OemrPQvV9x>+JV~un=y_vrj0VGwO-Pg$aAWH(WORf*eC`6&T<UoI3OSukYKWjZk(|*R=+PiH3Z%I<ybUm5
3p~3Mk)1CL2BYn~0Fqxd9SwO`s|B6aSMZR8Meg0!Z<shPd?BX>yMWO5O;R-9Xmn~SvDK}bC|4<7csM95RVMT$S4)f)s;5dI3WBjrhhd#Q^dcURaDc5RG~?J)g)wqP%URUVhH`!~$u&h|(J?HEA`!W?f^5BHm7ofT
p>IP4>OKSk14bndFWCuyQj3|^a0VW4Rt5dEO<6QsUH9byDS3o&ofCT$ZxL<x4lW6&0E8z|s?ZZx5jyS_3s-s!I09SCx5oH=qSy*1OXW_9HcaU8XyD(l4=IesqeDg_Vl_nv1kX)CfgV9geq39}ByM}`UFiW-W*c13
$Nw9$Y=d_K*RX5YpeT?PUWp0?1tVMvIDB<Z-S-NBUy%}-#o6dD$Tc)np0KfPw!rtgXUunFG8BuesAF4-&&fx^`jn0h{3?BFzqf(gu|jxGbP%BiEjnXYMIznK0>B<LvtYg1OuO9PjzOW5l7W6){;3Lla*UiiF-MB+
2nTCq#Juj)AIU~l@+N6dDjo!I=0|6sLegR2<SKu*0}kqEP)rgKd*9C&$$9P%*f?{OauHX$nN^GC*gKY?LUpT#B5VVH_{+s6VL0XDb$ytj*@|SRIb%S*JU{%dBp9S~>p!Ps*=IXQ8jt7Pl(CNxYy#Op7@MZ?sltJ|
e73t3j7Qz?O6%ciMJw+qI+wHk=nW)pNo`$fGwmLZTFHQj?j*wdPQ?GdJ@IOvoTZP+n*PBX6Tmi)LG{-MB5Qct*`yi=%VsPP;Hwc#AjC<+b5~&hVE3N1#;WtP-VdW)e2p+^kW^!8$TI{Ph|^$85RH>n$CtZ&Epy38
l3oVbeTzF4vh}k5cp62rV21W-)FGBUk;5G5te3$R`z1qZ|77ivJvPMUI?(2;H8~Ch)fD;PZa)Jblp@3??^KR~r_QHD!Y&8Rl}dFMps)j$7qSsS$^*jpu0iBaiQ4#9LOrO31-=FGTYwkzcfUKntDvNIZCytj4oNDj
>pkSyk3UiSCo`zGih+yfgtu6q7!|xC*<m<jj@$mK7hXW>9D7w@9uLfSw>@Zj^x30`<xux!&jP!l307`UeAoES+{;yUbAxv<yB0oA626ql2F4i!O9c^zLk@66hX5@yni<)icT#7DAbXx~Bz7E>e0Jz##kH|UG7P_C
O`kPKMpNIB?gps;GMRV)lz513{tg^*9swL6#$ch}H!oDk-UFlPvs#4*TG-r`UI>;RxBp$o@Zc(ZU_YuhaC(f?M&T?`2_;hcpFE)LE0jFs$iphjT-Oz4C}78EWlpeDyI(2!*8h;uRRvma^$i4=FwKKRb93gieE(lV
kAB7Ul*y2n7B)ZbuYB*mmr@3qAWEkgWMD>TDASO>^ebSXpV8iavo}f+R!;@CRSoBBO;_uTT4!Qyqw!!d<$^b5CO2`SGov0(q{{&|sH8QKQS@UJFMZxlW-GU)S6)XIA^c7oKP@lc7Dt<C#eLP>pqPM@QlKRF=IXEr
4@~>Jm~ASBOi^Nle0$Y&Z#4aWQxWEmBv)~ZBUuYo=p@Yh1D<sD1LpFDbA+d%lU+!zpNKBz!&sD&9r&?KXFL;gXA?=D2CrCNiMA5htDpUdVnjN<cc}UcRQtFVir3IX@!Jbn<JUE4Ih0{>+r2ea{@Ao^$Kdhx30R$I
QJZe2rx({<DN1(pDwwA&QcP3z7#AJwUk}hWdE5#NA_VIjjj9t|e5F9pxT#28&i7p)zc$#kN==!JL#>O!dA9fmRWG-qkQFh}?g(QGuv>j=Bj)~-ed5ox98tavLaeS(_0%H=Y<BAz^DJMgGWA7bR221i{CqRt)E;cU
KcqNR;)ryb1yK*2J!U&lOvf=Oue26ibwC>ZhTs43f=<z|iBF!@12#u?`4hK#Hk(E_>P1mY1O5_Rv+V|jWt`>ivdoeOqFbj1(Y|SoBmTPqb*yLR8&?fuLaUUD;0m$FQEyfacg$xJV+IXjjK)NKc@QGCjR~Pxf27jr
l-&r+XLk}YxalW^YH_0-caq0A$84gpeDswa@mQPt@mHq8+)NUopUJwNY(XCOcL%;LXSnrQhnYPH?^bb8uB8zs^cG9=cq#1%Sy58};XP~g1_@3e-ji|4xqhxJ4!zaQ=yS2A#S1_@mAT(*g%aNEe#c!?!nhOMR`k<5
sZ1XDyTDeE&J&9<<Cewl<&U`Wk0G85R0~yKjI<5q>#Q@_C<i!mHKMlA6O^elPJ30mwD3woQEOUd*15{!9!Hy2BpgN0W~Rn<<!p@BjBfq1X-d0^!FGZ>Gtd3NLoFxJsv0HnGOJhN472kxob;_HVcKC2pSuRw#fT;+
yy?Db9eRR{7<eBJk^OBY1UmmaiIw$+U~(8y=jt#_A8>0Zk?s<0dQ=Ouu>+)-Rw1VubA)=uL;)|knI;y<tYU|J5SA-T+Jd$s^-lhV&w*I#JAXUrd(W*;C$bch!eXkIuE1*KuePf%T>d*@8ZQN9#|dWa_HG-fri$^7
&jDz0J}Zs;Adu;np9O=~#;Q;A#?_L*(pjUt0Bi)4xty#d4ImoWED@=@Qxj<E9(}YF7E>0w9I0clOo!TbV-*BEA`d91R1qF^!)(ZIRWmpl%J~(RH<|HCwPOsQ-^*)&$<D~?rPnjJW?uA1<QOd>aQ${NR5W3)7;7UA
h6AtkuWc2;sca~C8aOFTJ>K4FDNiJSL;SEu$Y`cOA-)hBXkx6pq0ko43|VcH1Td5+2}I;Ni+1t~H+;AWjYVvY*>0my`;?c=au#o*p-!V+PY#M|Bv+>oS^qUB{xHW){0i65*s9TqOQk;zAUCyAMV+uR^g#{?2uHI_
32En?wDVW+FQWA*eQ&L$NCP{CF9nJUE-(qtlXDZ?T*JKblC+YCtrof(#9M!<cN)*36)mp-Is}<{XG2Zvjcb%Uqb;r7ict%6XjN1pLM=?c?|!`ZN@f%IW;|#XyDCcS!ki@?$<cLHly;WdrVC>SZ+C-O7k@%&;;*>l
A)-hYJ7@+At#q-V4TR6(Y^7Q%No=Lk{Th*gslT^Z9P5HQAVQ8DLoW++Cpu3C{>~mhqO>|1|Jpp*NWdbpM!46dUjTbtN~H-@iBpn|3$&Zn7+QUinBNerNkvyG6#@lNlTuoGG-~E!4ewx3))>1EXvVzK56S6@g*54t
cX3ZxNI!#7M!o`yh0Nm7-t6xju91-?fkqR=XB<no0~;XUz(UljtTKTQ3DiCags%oz`~<i$%vKB~`#}Y3(qu$Kl^YSl$aPZ+8v|*%^2DOfnvGu?Hn@u2!5TZ6w;MA8V#Eq`opU`BcM_4G5J;CcIi{t|UbtX<G|}4Z
VPR?N0f54OMwM-6_Tb43x}L+NZ4k5iRjz;>5;Kg9E^g|$57UZV<_|XuuG7b1k{=MEA%uQi26ffz%5RKdG=(0d%wq|<G9jZ`RpC_nAD=o<P27Z2)#?&|c?5N3`Ke~ae^X6jys%3)9D1DI&gtM{Mv7pw=k?aheO;w2
#hAiM0ci?xGAVfY-2sL5)JK7V%iOuEiyI$Tx?6DV{n1bT105n}gdNl0Gv}+(717Q|i(jP$C|hrq6rsM5MK9#N-Y{OV1X<!{eZD((3Z)^ykQmaLP3R0j+q03d0h|~JMKr#c!6%_oM)TrA{lbkAV+fF3nC{0!R-}+I
h&T~(Qyra<HK3p6H{*+*NB4!7_@|J>7HV8DLL_WcatQC)9|?e+-$s>0q<Y;H)jK#cTP<r><yT&>?<USQ4x(7{7*;j^U3k^X0cq#?!gD!5{_7MqAC`QZNV5$&{)H(jnanlU?MmtmCQK>+uxQA<4>*gW*V=7Qg`8w)
*TY03Tx1|m+##0e<?2VWi<B!}Z>#~9;LP?s$gG8Fd^td#8GMgN-M4RCk&wS$Vgv<OI$<<oj^v<FBZJn#E1EZ52he%Eat{*%*Xq?$M;h;`73Ulew#2At6v8<d>z;2d%R@xn_u{SXyvU0>I28c{1EuTQz|6~1*P1dP
$FiBFRkdv`x4LS3rjjbF>0BMeKcjSL(so79&@8C;;CChk{1(!rh_CsDJ=?Q;cXX=<20m!r75%EdEU{VOLsjC&0y%S&VcS!;7TYDety<5Ou{LoeT}PDw$@*udSC4L(iR~@3r45x`#4Vr)VznUk<6OTTx&11P5dvq{
^!c3uSEf@zKlpn8WImG-3lmdG1Ee7XI#}d7Pma+m8)Bu2@J^M9at;w-F5JW2kcxG~Yk=-TDbW{r4KrH4z~=S6HHnU#l1gvp>uM`2nQb_{GPkZn)h<C>GrrG`&v99KG#Hz2C|m0yjFO_FH;CCpL1mj4tS&(8PEf5O
rK68AN{rEHXZJ-1EsXS7_);vFo`rMiovbdHpk`21x%wn|6Q6aBmWl?psmmw=ypoKP06VT+jZ$t&i)PV8Q<~36-b2y}7R$?Ud$)96Lpb$lMsW^pIEO@KvzJhkhJ9r_&wV{NofXOs^rw`0neh#5Zwl{2CBoHN{Gz2m
0TTFDSPSD{R<I!&%=qh-Sd3VqWFE?o^6-0WWCE3QfBBHQITHnOf;gco?Ismwz0b@)Gj&6i5{M1dM%7(@3e@72a>xoIa@@TNyY|@XI<Xf>yq;c7J-i5ii=<N>K}R5!BFaf&y0v{&pWDW}pgt_wL}aSBwapauPKV7#
=Q{Viz5)C;H6hzrmP%X<Vj&eQpftKg6DFlT`}*a|tSa#IH=h$V_cUu=DV})ch(&=6BvD7&<M=mLOmIwV?5U-11E$e8*oD$I+r&Cc<S3*R0nSARRI3yrV<8+noyPq=I0h#1Y1FhANcHucE?z_6H@s3^{G$6fKMTNj
g5Zi?UPz)uI*0rMwQ=xu2F?z=L&-_Q#``_d)O@LrYMU>Tc%!-rDu2uB%<Z1av9DEz>^MbC5FT0GF+6ZIC80twUXx-#gJ2Ppc{V38du8~QEsVf}BqOb&u_z{lcmzU{Q%wj12MyDOgjrRAh~|JTQ9a59XB;mUNOzR5
%zg*~H7130R*zn*NT+-RjSMHKB|E93*QvGH;Dg9HtuS4S3iT^w5uSCXQ4X!Lr$i*iC>CFm%ry;M0LRNKWglJ|O%<^?wW0pEG|KNKJx?n|u<hHArfP3X-~mDY$C0xy2O&QdN$n14xd;L-*&aY*(JZr5LqKLN6zz9T
STjoqLhM%rb{fW64_NKn>h+xyT$873^fe~`!N!Y{(~V*V7w{3CxYg_aNpg(5G50{xhCMf!IW;!Q7ovbN9&0J@)2SfRTRuH;HlEL2RseZ#4&QY&N?@RUWBN~#3!Lf!I5|1-8pZL!DJON2VU(!%H_$iAgzCzPy_5=G
-LDHYJ6=pBW%YG>9Q|7VIJvKItr)tH$_yX=@%p^4^u0j)FYj+Q@QRE}w&g#R56!-7ox(m;wlTH;Aqr!n<Zx0ceQG7E4<FToNgT1AgCS=L$9VMy;y=*tC{caKW;EKEQu(4XkLV&eo<6^M(r04k)iO*rCXwx0&G;y`
!ET1-cMOWv374x{kx2}C9;Q5bJXhXz!2&6KHU$YCmKc*U?$%oa0TRO?C@5Ye=>fv^H<f!_u!&fQ`>_@0KMe`XAF8tcbh23Nj#VS{p>>i7ZHs#M^wj@0OXF&-UPliL5grcT2w?S;a1a(~Aagg4X_pHXa~o~fd})Q3
qm+68iyS@Lj_YYh<1*YD18iX_L|6g>|EcFR>)bcw8A<n<pfR<65le9^rLR`6#-k;WH0-w^wV*I0R->%z;1%cU)@;m(j5nnIX&xr^{aFrvBItke+1=X*1P*<XW$g}vo|NXW#8w(wCU`A{lZqijfJY(Xw~iSs`ivf<
+B~Jr4|E|j7<`ekIWTJ#W2AF9yzSM!TR%Z?o*4AF>H<dht~*0~5@ZrxuR)?1zq;zND|H|&qU-k@tfns`{4%^D_Pf*$;(3@E6(enOb>Tx4O1t9gj*dQNjVX>mPiZrnr<&V0L@6FevV%1o6(JQwt<qsozPq!+q%-08
k5lJhGACwoy_9FmqPvev15PBl9mc!7De0#{A0k-t3?hi`cb+i)m_t`Zy|1=m)0Y~RrQ%}R^EnbbefXzjhl4T3_vvlk-Y*JK7%iB4HjTIjKBTHhqY4hSRlRx+J6^dV+5ch5@e}>3UH{@-2r0nRY^El~Bxxu%r<54^
UyEn01F%KjG7X`tsLoyD6I|t!8H_$Gv-e|Hsz-yJ$S+f77^6&C9?VWeZu}qn2$VfxwqloPtx%*3YUdtVomu@kfXg$~V&bwCh`jAH#FoG@Qnj_5mPv=_U7;}}^dDp-iQzYy0OplmtCXlBBmhu<%LGhtd)z8Bn=VjJ
DHqqRKXD@wBkMie*==>kf^pqw79>!z$-5jvH8FC#ed~&m$z8g`NGIx@m#OfiUEX*F>^ww1issq`;S9u8_DGZV^N%$Ccq&S2AcQ8g5CNvW8F5Noj_RRY&i*Q7kS|ox`?qQ`y4HgZj%?F{k=Cl}11)-j%?W-)iJymh
Rdhq+T2~Wsf>XvT&UC(m#F(x}hr5x3nJT55+rNAqGQ30Qxg8;oNwCOG3Hc)NkOzJcaaodl3~rd?RiMgw143vYQiIJQ=W%FMAGvbXiAZq~=<necxalY_J_(k#y*wTauV!u9SOl;^sT!g~W}&J_6mp-3SG6cagL%1>
UA?$`+|2!W54yI;6{T_=B*LhNxGyUrR#(KFCoVY?YwS1q{oa0ea&j_T4MA#CpZM!9hL1NCZ}_w&{H%-}p&3WnMz%O@6-sbZmI5TOIl0A@R>e)ftein^wIBcz+>QU+9-!JQrGd7)VZLkN{@q=TzMjeyfpit~z!vQp
9{xV~G7JnvVrO<%5USQ>0bUR<OG98cJispvT{}uP=&aasAjL-`bsov|S59>ce}`#{4NPn_gDLnGCeS=8ZIrm&;uSiDO4i-R5Q5>?W-{9qN5h1zXQqSLylLg8d3A=$m9pe}Q+pLI0>45%Lr+M|(GNpeU9u(w6$t;}
l<3;wq#eH@9imzjODYA#V=d0%r@KYnuqOrxUYJ+s9Q<Ht$tAJG5np|BSXV8p^>x>ne|&QV%5?*-`2bix{HNwRhlGw^ky${lt+xGJNWHal72?DEG*AROh3j99YNqE8GTqrk0tq<n35fUFe8XNXQ(2kXtbMb$Yy;y6
=EJwBSC)1+{&>4e7hl7uYCa{Akfx9PYi=?jiKUn@TwD%vn7FFct^kTy?lM3A?oy@$C&0?ZT3%LFmp2eJeFFgkWfxtmGxnGvOe8uA7>xyhr3L6|BV32rH4St)$u?ujCG&{&ATni`*ozuCzz6);`P@8QhPZ(cRO!LN
y7%qFYBW%g9!4Ob?&F-snm+;@HDU%dO6eI=ekXP+y)gq72$6g<N{ZZQKqOljh6_Q8$it!ql~E<zX_qVbmrGzr!9KcPZBTK!vl(ukWRVoU0l*6%h4|y?t?XZ|!(`JR+@i=3Ti4G|s1B#>+~8a8H!BiSlk?zgGC5)R
rjKJm;B79bDJi<}qn_dl46P`yP*zrZWSOZVZ+>m)-3m_A#qVq_4=K9uixAn&+d1!=4j9=MePnB+(+IovO*SOSb8=AktzCR)I`N++g`CJpaYahz8vSxLyM$?3Gg;nzTUD^;_f_VB16G%{)%;cpNK8r&FQ&&Nq{!uU
>k_oS7wO$ho4_;Ys;Uf~NV~J|02jV1C><+_V<l<M_1ktW(F9a~;mY+N;eoDXetd;y0W(vx%~sKid8Nh!C9`}IvXF2u+@GFyiLAn16DZ_g$K2A|8KmjORq^eWhjA#kAvP3eF>D)A)lckL%u0>IFPnh0RwfQw**GK~
CvR$q%?VZss?98;CF5^<0at-`Yb+m;Q@MO;aer8ni6LH2_x_R_dcx0+!(ecE$Po4G<Osf)s7gnn+@<C9N*O*~b_MzYM<>Xiiq5QRgA_kLJ2j|fugoM7g14nrs%-IaKW2it#Dh}X{`f63s>nEE2W*@>v7&#M=2tIE
yNi!MB*#ciLR+E!#WrDxzO#>94swY9F*Ug|(a9fu))Nlt$Kt9Bt6Po_quu3BKedklr|3`8tm$~~5o|D@Q(dLYkY!c~9EF@kXjNZETYIK-KW&)yDZvAHFm8^GRTLfA6Mus_BMrDNy=SC2el2HS0oF|^#m4^Y<mZWD
e&z=cVfMG38B>AbF=8b4Dz4;l8IcZ9W07Ar6$*?lP6UT^{(yJGuP>8pPrVSM*s16(re|t*@Xn29WT&yNbLn=wH`w^Ve<c+k;|3E?7z;5avl4qjy>f&ls6&L?hhE)1BIr&Rfh?q7I!~_S2(}+REHuG8QJP8{&!vc1
^e7z!C;=4Z9ZYp194AScurYk>-o(8Zp&j77ePUk+R62vid<dwiYcd6cD{ZO>E%G&Cavmn>9Aa`;7bzHg-Aa@}9y-*zBFcfIK*dB0={#-VVlL4D2}LCy2nTFG20gotee1*(I!6+}shgo$wowJwR>)v%nZ*(VFTJO-
V=R4H7Y=QhyWYpMjbv=POtap{y}S-P3`g9+<x@ZxzZ)+y|K~Udq<2PZMO+ONikBtUy0SY-P_M+-+^%Q`G1XLaGvq9Ch&=`>hb)~8qaf)eeAQ;AWnBxY!H>miJ<2UJBqb(MA)uTil7bB|5X^7unSCP2dq6^S`QH*~
jN+vBR%)gt-2pe&8eCE(8?;gEG~}rzm6@7fm)=LOdUyRw4WUO4*-B{@6*0eQAu@R>h+Ea)91VUU>Z#U5P{B183L~G$Ue1sS;R?%4FmiiRIkR!r>Udy4b_$c9Lqj{{?l%X#OPly*i=(mlBR{1|GO!g<%y)AZW(G5)
GG&P!XMNd8v!qsX<8dyLV`?+~ib*$~h~hT=CPf@Ne3LvJ8k?f~urew?>7s|U5+*Jl&B<6f;s&U!gep73*^naDXWdm&ZzE8;4h0=!NiO+;%b1ioc-ieq;r~VAD;Dg{LzO+cGo{{*zSb*@wx7@##%nz$z)B7Ko^fmT
LTky|YH*s&2L%tiX>O-Vrrjj_aUl?G_@qPNE5<vGDvT?=l^bh(LGK53&C0}v^s{E!o9sIw@MyHhG!Thu-#m~ad0`#D)LGovWqvR6rBAb}VQ~<tS}OD*o*s~HA7-L4D>!^kI{2@}L;n4oni)J8i5RhYpJFb?I<;g%
6R~DLXjn*g4Z*y4>s^Vo@>)C@r(>&pd+J(>`oenXZ$`I#|AFw^J?63cNs`UCUz98zj4DOB_lyUt!7F9KBui2~3MM8JZC_1T)Wtf3$Pf;I+er<8Vaa|IE0~srWq2%8UMJ71!y<^WhWE|>+`+14XH*UUy3uo1OYvTd
2Ww}nfpPeG>_Uk6+|XCmneVVi)na$4qZyH$cgsPD*(ZO)dM)C#16H)o)(f4+D`}JpnK8vNxqj4~K~q{nn(8X|9OX*zhL2)4%7Zmk{ocP*umg6ZK=(|_8&6+a<n)Px6V+<f68yJBAsR7;md{<I5t!}1j_V?lE@&5w
9wmTBU<)ikXszuu676f!76_->ps#(Beu6acvJQ)gc51l44*aFS0$u9aV(~5BJOmCm7etKA+fCxeE%zU9mbQN&N1S`+1*bs^SYjJ%cxLaldZ2Ml#k>$%s0JU8&aoLXQWQ*4JchfG<;^XzQ(f=@)iPvjs)pzDrQuc7
*J+(3r!&(Yl+>o0t?35q<?rvm%9tYPae(lcbpzt>>rR^2&@lU?{s_EO^7Q*zX$S8sl;3Vr08rltz_QO3sy`ncKPJNBaq=B{;P~?QYFma)JSbU%HTy<?)&zPG;3>%O_=U(ud~x85^}k~K8r=>&6WU|Vw={C9D;-7k
i@YT-eZ#rl`?g>DBuE?BEQlGD3U^>L;8A-)L>0)cyaRI|;XwVR$WnOqy@M4^b`&jPf?<YF-*b(5vF%QDFK!58qO3c_#r&?NsFgP&mV=Tu;_(FQbis~>2j{Abz$g@-2dz>LWrxl*qSi~Gut!O4ykjFm(8iXZ_5GrZ
Kt<8ZjfITaC!PdJ#i9I_b>4?j4*-uklcfvPDKO%jW5k5=%#8W%&~dwKY+<wW*H5ewcC_RIYh83z*tL%c6t=o*5_p?$)aU`x_Des{=)pz*B$C5<4<gZog$c1>R%ieNZDu-RfcX{+pRpMJZxfOqVmngj+6d&d;dW}&
|0e*Wy}Y}R#b)95QUfqknBXBBG6R&7NJ&*aL)jAKD7a`EuefnAa@9_c6kyY1U{?}s@S5x-y_+!ckRQy^REotbPGL<I!yZ0wUkdE@BgkDP?9#|eO`Lre1e}l3@Y^#n9zgNOr6|Dtf~06AZ6#}6N&LU0V6d*Cw1|I3
*GVLFMsqMrOy*yLPOKM{N)DrkiGIw4@zYHkM_a-exaNkGmiPU!9Z+-7FuN)U=~j$kuPK>^5l<@X5@jTF$lq;YnfEZ{b_G8Q!dRBT)a%Ep*|jqlrx(*yOt(&Q+)7d9ubp&97t?U|$fto3URAihO`$dvq959o1%WKa
ZoR-=+UdU^xJP?hs(e>gEs=$Fk;urITLTeL-3;&#79I|1r_^uy)tDAp;@X7myq4txW)&0gcUC*31DB1ngYA=yRir;1Hw-E^Gg<A3%h^Eb+BQ%~mW%PR9jA4+1i@Tqyj2Gg=mBJSCDnbuZCbe-(jkD4Z8>NQ7k5Mo
FCu(=K30%Sb{t=y1q%T{OBpXF*twX|2!2shjtFQ}d}Tg@h+o1%)IDCq%zA{wM)N@nM4fW&%Kv>u&gV28RM>o_qI58mtD9;P<aC=~0IMaEB%Oun;gYo=3_WgD=>aiq6DC+gcr)&O$X+DbuWu~HnKNgCJ196dxm1LU
Ik0o~<-Ge)yRH2YYfj#GZWaQ1*9iptK;Kf?Tys@6!kyeox(eIAbT}Af*60mx5!<zR#DBgS#V7tmn~lh*ek}ktDxEOma`BJf_gSYz0yHbOoD~}JMRnx^Z{X`@rS5NWfmS2(Df#x1;ZIFRo=@wgjN8SdZbCSOIY@CM
<7h;9Kv^iVS4sIgW_}gFxYs(|xa3!^7&uwaFMA;dowG{`H7o=449<lL<ICn)dv<5Nf8NiF6I^z-pOxA;V(Vq-UR>}8H`7KPk5ERq`gMow&f9NcSj9R?h_6s=xwI=pPPdTZFHgO^8Gk#xhq|@&wBt9RE?S64J!(4{
Ts9M$`DnM?0}iA>nzZYrOO^GF4o8U1xghy-^MBT&_YcAPCgUnt6n9ty1omJnpkNmAyaHH8&J?~M;}h$$_?hS0E>Hsj!wfi58^Mz5oYM4gD%Jm8eiG1s_x#>~0E_=G2o*EE7Z>b?3R=!^V7U*R#%<J4<GYXO6>+So
m?t8lhDu(u8dPOej230lsu~7n9z-erl@(NqUl`N2AbsuK|E`MJ-ij=N+vQKNBN;315h#IQBq2#D`+ZcxgJP(vWH(=lwDxHZwKp4Q{UbfvF^<VOlWtgA>~n8KOp-1h8HXBZ({x6XR{NWyeQwA3dBs9%stp2iUdjUp
ktvE5c#CpG6)|XbrSn9x*^5qvPDJ2-Ov|N34q%p}xjO`dNtIo7q1hlNr&-P`s~g$Ydx1ySJO^cn#Zb;Puk|#3*9HRXA5l0<A?^_yzRG<~r0G@tLfbt=jQo9}qb)?-%lHz`%oo^2>9V`%956fLSiJ*LU6!bsd2f>7
B{A@%fR%f^M<~&0-?18O;W?qH6c|h#2PeEF)9kHU(Ia;?MfV9TzUfRi8AuzlhUq-vR_Xc+IH&m#El@q^h)i{Pn~uTyS_<#We6<XAnOa=_@hLPH9LRmjZHU52XvbU<+O***SoPNlluRgw(Y?C;SyQ$53B3!uNYGh}
&b6zuNNSMrmR7{<>*SZ_H`>sC(1c$?E<rog(Ee1oFZg=5z_sO|aaWa8FWl<cGk>lWIDs7|<t%56usIHoK<{CMVCz+&(<7(PU1qF7!wJZ@aGDjCVrt}Vm^?d`Y@ri_owkI45}3hLTG*6wCr0eu+mc_O{kbP3q%=7X
0tL2pX7lOiK6Oyv%gB>3wC`)2YVv*h{}{JI!9UcaUo7G{fI7VwR_!F>>}0$RU;z5*IT@xy8j*xDRM#CfhA*2NJ|3r?K_S%f?1ZtPwmAzrO4C`g&m6jqvU3!KcU47$KV9sEju9??*-s!lwo-ow4m#C>V;u;n=s1Rj
5vSC+S%-GbQ0<pFTUI0l4gI*}EJ=<YIpp9t<!i3`>|*AJ(savKf<1aKU?I*J3<>O21$oD@5UrxSP<){STqqpvp1dkg72dM^J={Rz;Xahw9LDAzXamf?M}}MEYtRIOf83!`mOdXSOY|N=)2Gi(R%&E*{056CO6`-d
bLlhc=g!9MRx;9tEGTR?_go_txNRM+WE9TH!9u`jymfQh{>1-1Af}LgI8{da5VCXcN4i7<OBsB#NPXPmbJMaXF4e1sXgx0xUxVZxG{n4_B@nfnR7vXYb9mw*e|6ir+8iepKteFBhC6l6v_CQMl>#CI>4HE$^$yMu
_1ySCukz~-vWXf97q7nusN?qF4b*PBOv*<!e7Uq09TiBp(P#20L@DL_7<d$q?+;KmBf;4rYca+A6^3F<Aq|E-GLK{L5Bu%2r%lJU6s<a;I4qyaockIhCYolBS|{WaT127Ct)7k;g2cuInc#*LE>E|hwB(AwrAJUJ
JdiuySuY_&4n6@F1a@^Q>ZBK`GXlv~Ln3uD-k8CfPy2@Rr?#jq0tf8O&{mJt4Bh3QInAf}pY!l{aeIP&%q~*Ib#rA0?lv`xVu0}j?^(}_K(m-CEeU-HVOat*wp5CE<gclOO1Kqj(YZR-PPSy(k{@w%g|@d|)1Ej0
$pNYe?B;Wg-_Sr!OiRjk;alb8hA1kX><i{v1Tv-RDJm!I95drFor~?Pm=~pu@KFh%Ywpo7K<#a}Pj+$$u5Jz@v{EL%xkH3$oR?A%ssXLZ&9+1d*h08GdroMTQVldDQNm$GcD?J9I%+2;9~(M~N6WH^+=R;L<YvjY
rFBYrEBb#PehsW-2i$i!U@o*2WV3f|m+m-&ad`m6+UjEU9LwH)60%;EC;k-M;&e25FJaYBWWv`^Rjex2EZ||7uqF`XWQNSRT?=uVRDr!G$@u3I=$xwvdeg$ZObDW`jVDw;1Z9s%T%3QC3|>01hbk!t#!vJ@43#6h
SnUJ+46`*K@_vk&9R0U=slkJGXvBowQU9!fO}`Ar8HdHQ7b7(e&i+}zN>lP6J(kT-^V6*JSr{Jrbw9m)Vqv@U&*4O!XA6*g4+9&!q`ttGF?&8O`CSnXu+P7Vjrzt<Q4|S0W&tTWCSh4mt*q3;ELs;0{SjMD5?Cgg
J;i#az@-&D#+)IkzWOlWR|;Mi?9(gwE|GodN>G!4i*uQB=wv<kpgw^V;0Sy=_DRn$8-$)IM+k<>nvBj*sv3&XG*Adok9ijg7T>1DNkffoOia7tzY9(Mal;8Ii4gnh{>^4(^i&IIg$V!Jf71u;(Sn-=<O)$u)113;
ODbAb4Q1&+-(IjMZc4J$+!?j!)OAp_f>0F!+TC=^3P+2L6C5U}lCN8H?ch-k_Y6<8f%rBb<NZ;UkjWlB^*$2rZ2SX0NkU_88?jnQCzzW;H#*ZmQbF{TFVV8RZ1(z~Qw!sO9KG;K1+ku#9q)$NE!Dd>Cj0ZQHqnd1
CaJR+S$WLy$y^Vg3FV(Peh6lyZj?lg#IqA#U{^`QWm7@K0lYR=uk$FTzSkg&ixVX(WysD;um_UwfLT*3i5x^W$;y=(QnO*e01oEKh5|~ae|e3?+sz^~^Rb>v5HtK<o>Ij=8D=Knk53Fm2TiyDT@%JO4dq>lR7SGG
6}N(R3nAt;nxXx$t9A;07@W;7bX)5Uy8+oAh9O{M>OGAFyhTz)nU^C8>9Yt78iI^aCz!W&&_+Pd(S3isVaZfkbH`zcphvC`NAwBnt&F#2!?QmAzg`L+?vq~YchUU$X<5-bZF)2u?@1~l#IZuthT7SJd=dlj1xET8
Dc{?~0?(n>?dS3e>?{un)dti)3?MfN-8>Go6{b71WA8ZhD)%s&jWOvTZm*Vfgey<9_7Yh<*DXW!>o*v{iv*dJHY~F%TxGyqE6O$v-c7}dXpK}iedda?N_uZ3QyIzTvVs9jl{=ViLnje=0Js*cj@%iw()vG$Cm=~1
6v6Dl6}SdT4}m`CrT^{00KdcgpWq0%MmvF}eEE`iOL{~!2aGq&*l!l%Vh{I4mw+w8u+8EkbY8!OoWkk~6;b{!O;3aH)FZ9KyXttT(}a;PB=z$xu@28g%tPAo`fdF}=*hh*#=Bt5Vcp|CVfJqP=UG;^Z3x&tXV<=k
b8t(;L+YN`Gg`IY%+ZfBGl_HhF?+n;jX|X$cMvuR(0n<WxH^nynUzXct+qODmu%hc1gvf=gl<+hffvzlSKdKsZ?*yVx@YGkU;t1=onh3zG4dVdPbzEDisjtIq5McuqHR&bY@tT*ncXM&a<A5vcZ16X$Hjj^LJlHV
<Is#~-n6OHe#CVLT9qQD_ZMB>=4U$#;l;+q;c@M_{nXU<oIR?zp9@oeeTWTAszYJ>4aN&(JfT59HIvrC`Fc8hJyxoMqNcG&Sk$lnaAL(mrAa0GiN#D(bsny%0U=7v&9(pTZ_4Z5GR3UNbH&zu-ND<e0)6EW;=(jk
&Wf&Cj#lp1?Ath?>p|noeTB%e7(dG3d_vh*A-|j6>Ie)JjQ|ZKR&h8C)di?#Mrdfvd}5h_kG3Cp%zRL0YJj{W<;zUV7H!uPbF!JjgT4MxM)=~BUDjQ#V*x(Cq^=svn9Qz_gD+t@CuAOYx}mj?d+OsDfrYL?rL%^9
R@S!Ieca_7?0Fm>=~g-z3>S#>cFuf56#EoBQD@b%D>1!tmvRzu?Z!&**z=TjFzOLkMGt`YRYbbqTmp|kprlcxSflV+rr-q?n2k77*b>2Li4;^&`4m{W9{v3f4c<kp`H_p_m?@x%WqF6df`5z+p|dnEjUd6oC3T!@
oxCEN!{b{nKopc&B%o5Bt^)W6QeXLmuH82IVRGb;<QE4W<Pg~x|3t+reVwpo2ag4o$CcA6-fqMD20QSZm&PYccKVg<F;u(CbTwMY+YN()2IoPzT|`YSG}XYnx^R^0aZrYVo^YiK^vNFs!sJy$&8#08^4=%A>)Fdb
PBxqIK@-jZ=e351l@L8mYE>Yg`ZV4FUxSMoBz^q)dyp3bD3=mrMmTLfq-5CsgAmRtsiDvWDD1|8e=M<97WA4R|38zjQ{Prv;fO6)O+iD+e)z(r%xZ`lw;k_apRvfTnaY}a`1F(`A%-4s8COHmX-bZjrQQFf|1U(R
zF=vfDI<s2WO7seV?&)p2TZ$l*Iz-M57O4NM%s9%BVyG}u<YMOf5ZH{=qz#<rwX1=h8E_G8XILMiNDsysS`o|-EuJ8?|Qw3fIrXKD&4n{u<H%7fhaWny6ch}=C)z6#{ur1+hIN-Pa*({nBijzag;ZdRzrRuS&fk+
H8duDY{%W-7AWn5^~0sh6p6D>)4)+$uFhEH2R_G|PL5~eLydSH)Pxq^c$Ni$;9VO8bC~$x=`eT`bV4%mijTF<W>k44B9)m!lt2a?9tZ1yeXkSSsn}EnaMo{>RU*(Ia2A!mdgRDy-ikFtVpj+>ac8)ugyEZ!p%`!n
H4nN^$bppz8O|_BRFSKJ-%deuaH;>ICr+%+4UUitECIa8IU$l7W~go}EdB&PG`3{NyPjMzrEkyxd@6^eESwc}CCUGqsc7et^{9^&F253eNhj1F9VbpO!D(Lj*$$aRlo#vCz?$N={_cF<Gfap3H!AqlFMM8>^iYn%
HZcS7;rjk*7)Xfk>OaN#D1=<DIf7twydP-n>>CwI13D`t@qBi_Fy5uU-wOH-bWuZUDLZ*eF!(${i=nes6#L|&yb8aG!!bT~2lT`^L(YU~Wvei6N9*QNl*%o%!LKFwIs7LCIeKzXeGqJv;ast5Nhlb7lD(!e`3Uaj
H9_(Bu3K6Fk!!$~fk2&_PaRMybtXWvjGI6+>W2(Q1c7YGv_^m>dsKdrAS6~Ph;=`x#vA@s>&c~pR6r{MrwXj>SakUtKcjLN*WDP?-gli(Zxb7wV`d$CaH)$n*cV3u6D5cdiYI?VL`Ck7?eF!5H^;9QhLn>@7IUOK
#8n@V=Q#USCpAx0J!%rVr0=?lek2;vSPxv{m6>(nz@EtJzdD~zs6tSwDX8QkD(I%qDZQP?1bfX~Ir(qk8lQ=x(`0C2{v*I=FX-o6>mcz6#D$2kkxXMfQZ)7lQ)G1}Izb7lVe5-9Fu)&xxiY0$A$rwenby-;o(gBA
hO@4E{!FV&UJ$Uyde1nbK9wX!3wh?80=Dp}dLe*#Xv*kC`Mng1J+djySLbuM!}yrJH;F8k1yYt3#{C!s4%2aK<9Ylf-OijhLo>vi7$3{Q5#qkVn>K;jv}GA%x9{FHByM;76klATr3zgJmnC`Kr**}@)HEx+&7nzr
$(eu3Gi&=^>gE*J4H#|DUJyAYMd9}tUNtt?6Ac1K2(n2;ci)*i_2D_>zyNXJ$N%ov>QO`)s3H1o-Y0n@K`J&ea+4US2Qq5rx*eRh>Vo5~d>%bRt`13TuC}Qr*_DI*y)q)XW_9c?5AqD_>^4rCM*~jMMx$LHOY$2?
%r*V`Uq=8L_rP!|<dk;XSw6<kwVn%4elUi&m1Y4m1<b7ZJRk_yqfWIk&pUm5#99?xnDng<SxX?~4B7nlN2jHnlEFL;U)p9ct5|Q>`o>3q&=><Z%ic+Nova_UJ>jAjL9K+<u<S^*g9OXXy@|rht>?bwTizZ@TohU~
z-#BxS<fm_Vx0h-eqH(_P&I_rt#Fb%T0$^qi;AK1hFy~5oJnveW(n#z5mQb3yeC+28SziCcc$)t*9n{{`FNGLiZdeX62@usrb|m!X_F%j6!+^v7!#oCZkH8ziq%kZtl3Z@<bYPsf*dUMfim)-D1w9JJ7)QM&0h|s
vbKXg@L(67JHcKn>!<7NT35JHgj96f?vxj37n2uPD$vWZV->|UikQ-^3Jk?lPA*SlTf!_PGr~^35=(K^-!hw9qUBCxNj&Qxs<(iRlb^{Qd8C{WbG<sw3tj@IXg^gDe-_g)xC%G|Zr3Nq<QTu3n+nnWMWB<cof1VK
Kg}b^_0?v$tC$VTc4oh>`-Fou&;5L#+*uV(%yC-j&>v)ZT}FsfM@8AceOMMKKHTk@Z)I%B5U$j5`_(p17(Yrg$x!2b-q@;$gdfEG9}f+@0m>R312}0+g2k{drz{<)j?|L?IN7vT)vQ74+l(hB7H|&1RtKQ_urXFN
MF>Ip&(EOUD^Kiev^jR^5XZ7oOh^aq`gz)Aw47Lo>y?FN@-Oh)F4u&S`Y-6!3U(G6;^a_u>KZHo7EGG@^bH-!aLgMXUUtlxHLDTPMrX%PFd2Ku9vm5sf1I=6=v7(U=t92IKF_lS7wm$jSVv}>bHp6Cj;68!MZ=h0
YN9$MjElq)FZyRY<zk!?9T`FQBkAf16vH5<Dz&A2jWIz!2GwR=>s_c2{sfnke}+};UY4>9cQ6<Jo&3Yhm2Lc#5V9Z=r{0PzbTj!~X&3E1AwG7lfa$0CCyV%%6t8gLgASRB4>A`X83BhnmX8ClBX8jiIRz@$9-S7U
vKdAfddq$5R1-H@US=%+dY#eH#aODETp$2|it|mrpVLTEC6elM=J^a5OyCuRz9cz{qktKW-H<JbB6>)Y0VhK1ao1zgdDJi9JtXVWnXQ2tV_}8Z4sZ&R0RlBqM=WoSZR&?U=R@|rTs&P0S5m!HI20<VD*e6!cA`y(
yNL}8WH{hAqp{H&G4j}}zw5~qns_tAcDWv(|MJY61^2a~kf@cdYK3-8EVLDnI~fC8zFqSC|0f$ehLkkeqgha5(T=o)llmqB;JcW{wF5{UzNR`{iAc?cT?OOQiJ~R!)9EE`_@>!2Z{qgfILAGokUzY^@LpjWWofSg
_aH%+q8qp773KnT0U)dW4e<7c(0?;Wg3m=e%(<BwOe64RTkNHqR(QK;#un8zB!VT!t5CestbN^N$z)5_DlZrJP79aAN-}!LpEDz19v=p?I8l-_g9-><d)JFMGORf}^vOncOjVH%P6-Lpoi{}WOhKwGU|~>h|C~+c
NxO?Qn)sVAAwELXO)o_X5X825_8&8*?s=fqEJt^EA^Qw7dt2UgPZ@{a@JjYOKNZK}o+_1{xuz&GUkScMQ^OSh<w@j!AhTn9^{+NC>qarzPL2{zQvsQ>pU$IieB0n}`>-`B$l3bA`};QrktQQ_R<13G-(W*JH>C#g
fRiS#4@)fQr3EB*5v9=Uyjnjac%ps%S<ItQ-t%0loxAK9UP8y)>FaLAYRLNmSgTv&2)x#-L3vv-IT98q1g2+3E`uNpLrlqq)a~l5;mgiLS*-bNM#EJljPx87`Ypfaq4X>z0fd66n%Licn@o*XQ6f!Q?!X-s7A!T$
0E)k*VYX+>r;^NM?)ogOD{9Z1@}&%F6<J3Tir4Hv5&H%)N<VTxRm@Q73gV`w+L@?R({p3P@e%mV;!wYfO;MqtGs*462kHF3OLD+>n+k6E%1LvuC36#RCp3Ms-Jb-b2bY5^iQzd>(;MTUKChc(*?eHxMs<5@$(gP%
<@MG$jE)I)$XLuz<AZoWLKT0mL>~cEvCe>mU^%65Mtz}eU49~0%GIXB4-CpApHaDZjjlyCA>4}8D`1o;rGb1l?nl&-K7`;)?rVX+kfPcjzHH(nX569gUK0nzpw1u7EAlcW4HEUf;WN<ztu--8m4^Z}T_8VjQ3;Si
sw8i}#cX;>5!S2)39{Kv7=m)2WaJ5nrIkU*k{YU9|J*?>CZ#j%_{`eL=A4=J?xrRQlHeJYn$3y*>h%j~bc^DiXOpWKNI_JYx|q{B^1NF|x0qdn_VfOJ?#3ml&s|XX`JCy%*2JOs6l3nlhhd0q{bmU1Z}6!u?p%DD
|FE9!l7on>sB~i6++iD@pR6jfvSFrE*X;1pDCLNGrAVRvVljyIqYS+XOOJ-M{}31WMt2V5Z5fhtdZj@-?>Xj)xxBA}b3M?@V8~|aneehtXaQTjS{ir9-OFArtJPO~lIRMH;APJQ&;wslTi-1s_-ad~6B7rFF1^ba
;7ExbQ5HJ&PB;E>4m5{LNg^A^N;;o$KfT^j?7%mbu0n<7>!HP7*`l3g@6>tsaFz!!hp2gFnfz;;(*-THO$EqW<odp_B;}otHxU9HIwoNUn6?b&Icl9wdCTF@bUZ``kW9sv1K(}oXg-vXh^~cmZ7xopZgxzi*^G#&
btB%}?!75&t^q2Hr>f+?f;PHK(eG^M$$njreO1QGFF-?clwAVv)VDx8)9YG&89{*EpDKO<V)n0>3K!s!^!Nyw40~kD%Yf}%ArD1)rz+aiFrzdO92xbamcj0V>@+rK0ZjO({S66ZZufVJ>bKh<jrJa;)22YVS1QU|
h(CZv%6>8Y<Kf1B;gyuzShPq4S;JqxeVO|bD>{P~>wEKvP_Ez~eQ{-tsLW+SdJNhCmCQG09-2|FlGKIqn!W};F_IaMuO_=}z6E>cX+#<=J=}16)IjQ)g#=NjKXjm%>ezhj6^<wvV@0y7L}|2gvnD#|*-b6tF5RIO
1W)(D5yP}FY#%yWGTw6E@Y!X*2bn~!GY`YEgpl7BxbGgH>91n^O$2^a-Dp8&%n{1-oI!J0)fC4lP6Bkr^n{oSo@CP|hCE6}ZUMSUdD5d5*_K0VCpf6-L9g6;or^jGqKWE`6e}<FaB@#Sjx$Bs5n>b7fb+;>CBQj0
v#z;&VdA-V15Ah9<4kco0`x4d6<+@%jmKHKM_*kSp-c-+sp1ZJNbXq4K!1=sE`0PAB?}(rG}d^&<YfGm1mO*LL3bZ8c?flY)6~V*_9iY3y=JVz2<TTs1^iP_Vi};O>R@+<%V06NyEm5A1pGioRT9?K6l=%!9{eCK
+1D01Mz$8RxPqnWjJf(T4zPQNs!!o#UC`>D|7W$7OF?5~SuJ%gWS@Lh3+;gmAzhK4#C8;yRfUApm{_$)-BqA=)fxLS+BgMpfm)$Lb(b`a66CqWfF+(>$N14?`&VCFAb&CoDe!SQZAV&70c;()4-kENuM1Dev*Lx`
-EsK`ipDQL#V&0hb&LZu{wMli7wgJ{?>8d=O?;s!Mv<%9F*nFz_pj97W*v}@xq~KDO5&VF-&pq~81@2C@#-kUClY<Jxtr#^i0mS2sh3bx?b7i-Ef^k!6_&HVyFCftJz;_7g)BEVS!M?#a*sK(hIA0RUOV&;IY#y=
NPJ|th9K)Z&F)#>CS<-ywivEm91!1bxu?$k<2`}`k?F4hfPgQ3SFDnLrT~BATgYvVbGu0oAIwj!;pny#U~I-$zw(4T+3C`J*0+h~D}$c=YYx-*Oz%#tX<+FhOVukc(*O9#XBKpums{SmfklfhD$&=oiB$l*-W><c
grO5D-YXS7BXWKQK?Le#jUF5&mA~*a;%BpGUBKW|^$4C4q|7uHV)-s?TxU?Y;Ym<`@dQkTqKrT%y1fjJK(0K~Y^!<>ks@m6fCeY9^Z1vS!oO2E`YVq+#9Jk*2<D7Kl81WB0y&?<0467|5{*ewAUD0yN!&Sd&<`Op
@-CWYJjS8z1v*zQf>0+raT?F<r|&eNT78NVln*S&nh<fU*Pn{k@7>oUEedVplUsJ(brTo3D&E=cDZIqdYGmvT1)WiayqI;{4RiAhV<T%2cl&F6Ql0m_mt;_7P_k2VO{9j-xZZ-8>H3>JyO9>RW?0jmDQ*Z%zw!Xl
XGqUQMj>+zq1aUFVdrN_G+?}o;yH77%BGUShkhHSvCRiWqkaf81c|#?M_cDO*|jgid42jDwmAeK7Tdt_u#~(Ue>S;l7GxT|fb>_m<g`k1pV<g(-!1O<N`xG^A2Lp+NTKO7o5@5P*S*BqzIk@YdI*ubu(F>YWdA}F
xC3w7BG?eyo-W#vVf0$AP%Jos2Yp0<rc&o6a0edqV?*@tT)IRJ#wuOl2%<JTS_L6&6T%C+LH!2(^n5AHjz5%Rlimn?1Ykw&DHW?_!=?oXuc%GZ3kTP<g$KGs{rHY52@Rqv>0#qCuLWRWt@1>JC$oTSZsG=Y=V?+l
2OJq$LU(+goA|ludnY<N%*#VmT~=4h21{1z!qev;gN&C`@_!}T2Y_?c*6<5eHE9%=_>S)fg~2Oh?Eq5C1s8{rpx5GO6WZj27m%)hp^%>-ZA_Z0gg+7bcc5b3nKh{pGeh&m<e$GWTik8kF_>FKIBElHr4AkfTF?UU
IwNo9mWy<<Y}-9{(eHcSX!bVcCi~Pt1&Jryw1#LT$-`rJ<`xkynj9>Ok#!n~6&eWaZ-Xl?ra|l80%nF3gLqQT)rb2nO=i>Lu*ntpLH0ErkR83gLx44|xaHG>W5E!f!0=mT#rJtWxKtE0^dz$YADTiAurdZ8lOriG
?yLEd=OX<p&&`(HsApPbfj<7W;5st?0R0BFaA25TUbIe!-Eof-p3Jp2zS^QVMAxPiNkm@<$+@EOA=vNAR{3p3h;w@P+GW2g=HvI;MTPdR1{gAkSW+t-rsyHrj)iCEKXo6|F_D;#efk_T&THnn0*I|mfs&4i^ES0Q
y8;2O`B7D|y^py8_o@y)_9DYmR5iSaZVo$y3|eT`!~DL%0)I5^L@Y8wCnd}HGWxtVM-L7}48)ASk9;_^@JR?2=)`zH7e{ssJW!Ql8v0zMJJUyZ&?SBM!$8hTb4Jbwm-9&tRc90|1G-D)(e^0pBPZ+zGN@nIVhYo8
fiRaTX9i;y;4!vmY@GZ;>Xy$cjzhKpo>E6|B&iH4rx<n=2)uy#jkGgV-_%k~HKls9F$=655GdfX_Q+K{Dlx$^AfQidh}Hlf++15GO~$Yh8~LEM=16V1_u&rvH4Q}CB+&PrU{%Z>28yEZ1_Gj2A%NYz9uo^H7sOdY
{UqUGu=nNGw!kkO$Xw=R2@lQ59DlMZwE}VGz^vlJDn8U`D^n&R&--!nK?NN7{OL%q1In``7_3Au80d~k1otOct?IRbR!yZaok@NU$|{+z0S5$&m$=!F6v0p9Yv}*K!-viI^Pxs-s}&(H=WK|y^BD=qHX-HHC@E&a
|IZynCXpp;y^dY`U24&(3{-p0`~^CdL8x4H!Nk9}UWP%Sw?)O~`(bOyU9hb7p@=M3N5d`wnF0%rKeCRvi0%7da5lj8Co|lmr<vam^B!&1hvepT+zBkZjX_|zrq}qu%vU|5ODa|*ZIA>g!+t!_zgg~V?}7bK0GAMj
GhIY+s!#x;Xah#Q?S)@(Yp`L;{SeHXZA6mE42X<;fjl%}&1hRX6-*PZ4GUmH01T}ly?1$EOZ4x6hD6<S92n7@C`JRgFkgkyem_wEVTcB?u#q{nNU;SMdzLdc%~Fd?3sws&j(F8F_O%L$)10w+mJzipu%bEdcTCxM
ktNNXe<~Bs@mUbz>jm-j38{U;P`xy};`gGwHu-BZ+}?2!B&TFD(GGuNS3Q$Vt=RXQ!INa~EF2&92IVhdC~jUx3Lx~r51bC3!qbaHTN}3okdpzogFizTog*}|5gvgoh~Qz%x!vXTD{xkfN&4~9!=fV!nN(GHBmLSC
ry?Y$w_@4Jvw{+<KGZw~XUTStAR@Am-R_8yOAq>y6w7tRnM;Znx!9)mA+kSSp^-BeN!O&txN!PD=GpW(8>=M`5QU%X+a}8pRR4#;Rg%34PPb&kasaWKL<+g<e$-T7uL^9-(BAUG4H5uI0r<iUGZc4N192sI?1aA0
BG&)&IvT#0->iuN0LvJ2acpWwF9S!JRNIr^SGTXYRoY4ok4R@KqK1rhdoNxzJX5G<1XfuCiD#v@pLUCycM0v2{_f2k_EU5ne{lM0o7ftlAn6cNB*ejD<hvF%m<OC{ZIJDtAcpq@xN_e+<FPjt8nkZvhJ4Py^5Gui
5Atn5D->WeQ}IQu?>xFD<bjmy9q&#_E;pr(l1t8nfFQp%3j@J&O56$gDvm8lQxVb$SLBk@-I<NXm8!R5gQTwmVL2XX+(nWZtQA|0x-MFuX@2VAN+|F>SID{lo7JgqO_P(id?#-2Qy@<m99Q@m)K+_haZ(5m{Wh#N
UP-FYcN|GIynI1QQ@2>3LTx@2)=#lkcrM`tIXfd4JvnMybDQgt_(PK*Cv9_vQ41k_xFU-fs|bogM#plhA=u1t6R%b~jT<YS##Qom4ojR5L$g^l^V1sN0Bf3G&9>iv<ew#L{q(VJxou5zuWj|?uEJyhH)H7JaSx@d
I>^nPJb{xsy%uApV*Z*1Xv|i0M^n^ghGt7Q{i@$><8Dj(>OlLtu8+QhiA}mFqM($-08k2gLu9KwegTZk#WO}qKLCT(M`0_-OMU~R@hd1roFQ0xwikv?y(qM)@8Li}LeHO@Tt8S7Ypsgaa4K$*n#SfLuPm^(KeAyJ
Eoux?Aqa&{-r{C~8D#W#foma)6&0MWDtpkZt;bTY|4u0*J8q;-gKN8&>0zJ2)d;z;>GH`S9y88t{C6C%OctaF`3j~F4Y@rA3a^1b*0#%4klCR28FsKWP;SP|D)JUi&HQDK{(QATxo@j@au)gdIR%d=*QRhl``aKM
u0;KTbVru2UCmz!XU=fChJ1)u$x_cO$Zl+(VREiaHnDIpjt%OX|Hwhwi$m4|U`}<L5~Ulo;9Uf)Y$SfqPcF}>*|Lt(wcA62!e>^gvq2;jY*E`q%y$-6%9pkK#6IxflovgibOp5C(MB}lE|nrd8dp#@a*I;Jf<RMA
?!7*IUGgrmAKiaYXF)3p!|1u#&DxRGG;JGPzrs0T-zz^6OkcUQXn0)|G%sP!3ToM@0?xrEIsIT<+n-gp2Wr6GJ;^mwwhingMB?KZbI#WN38jHwJcQOP6Ge-z{2RtXMST?<@SCNAC&Oym7B0RByk!`Q>IJDaiPZ@^
fd)66Nrh!Pvo0-lS8Ehwrqu02pd#2#xI}I7tWA^r9kY9TQoC|bdp$b|Sx+3vKj7i9&V-Z8*LMlg@JC)7glDm2o(OuXfE)!j6-S^PNT2K4iMf$OmHV%e)A>0`Na}-9Ed)jv84?%8XmgEfya`cu>9W$Nu=6n-E8a`*
!a-Q=RO&Eb=?<`S%{-5X-v*H7U&KCtJ-cKbD>X(=Sj*G|*b=}&A=xAxG+tSZ!=)^-t4&_e&G4pK|B&zUe8KY&*gx;%6ds(orJXOxTN<v>&(?L%iva>ow=AJOC~iJ%7FLi<y!KEcAMt=evP3?ADJ<QR`DvE<lA%R}
0^*8fG!53aw~&eXShOBapJcezNJ<zPq_UlMBGjxn6JF2<-9ue&nC9fZ2_K7Y81$l3ff&PL0|C#Ls39bn1Vu@N;whSCB6FYTVmfmqIxS0V_SmbSs23j0QZ<K_ayyzVC!r$zKAC$@??NyScb%|>_Y402H7+Mk<4(gS
9W<xrnPc<_2_+9akzN<UdIoW)9HanEez#Tx4fvMLy{~kf=?U<Q84W)wdFEGRRVVm4kDV_o)>Wzp9V83kwHQ2CgGN?91HEej2;AeVzcQvAlUK638?asK*G3=#Zs3M#JeTsI<QtuO;9XL%Sekht_@+C)oeOmYLD5&^
aG^A~oz5Kx+@ZBlE{P(UO%Ycz+PD>!+6KqxqDvyKAAFhDK|Ee~8^MF}+w{q+Ycex8Jv^t%AgW$Db=IyPWK3qFr>z%7qWASfw*{r$(N1{*@x;93_#ITp$iqg2Jr}#(47q#M3K&8ti)!N`t%drr4N;#CAvZIKDYi(e
KQ22^m{QyZ>fF3~wA0sHz&DaJ0-;f4(2qtmbz52sn(dS*oQkWJ-WbDY&sL*INh<ubf{!OYdylOWavj*CHoBCqpnGJTBOt*WA2#xz23&EGFV+G@OelU2y&epe#o9bS!b%}qPiuzkj1K8LL;;Hy&QfzAf%L-zv44NM
i?nLfNcK7DYpHXH-s0~-jqf7yXnA1Tj1jxC>sK??mL|L0$XBSB3q^2Ec211Tw#=nfpxN`)eG7~h%|a!wyx$MqQ=Y~lj3h0Tio(>kuJETUfDRyVJ#e6FszIz}ECd54CzJuOK-5!E77<X}vKaWgP8GqTK;Hi<IRG`W
v}g8=pKG<Q7jv!7cB1iQp3Z+ZJZnw3lz59Lkwb?3KP$eLhL%_>+5OR}z=8Z0Cqfw;F;uT*U}#6)(*=G*9Q4+GLv0ThNP7OX!HigKDSR@P9JTN*Qb?T)^;%l0)Lg*{*#w>Bc)v>VF#s$u&Sm~QU~cRkbUGz=k=6CO
pj03RZZxMvmPD3yKHApJg@ej6MOAP~kDIKK#;zDmakChd>L(8`NA0;Z`OFo4=>iiUHiL6O^Z~qFXwoIK7DWV_E37fyf)2X(vs-%WMBMsQQ;(s<1nvtRDrMfV()9%xVf|GI`X}-1%VxdWcjyG1VId?fm!%;K+Qz!0
r+E#HrY9hIKT$zcKgX5Dw<oASQ&6_ChjXe<@4nCorJ_|qW)^Fhj@rL1Ant^@#ekO)l|xpF9Fw`k;?_DWJcqA_eG6>(fYwSl@EyNm4^j%G^bpZ61BG~9OYBDCxE#lZ)Fv+)A$=C4MmwX^Qp7S#q+bI}w}BtNz`w8w
b<*RhuGhTN%wqSjqR&%OmYo!Iv-BH<;>c#L;XYR+Tt3N#nOz7D@nve;m@u;{u14HG??luL95pN0(5T`_%-p$3!Tfr%!isjjDy~K_RWx`d22Zc9F>pTR7lRnMW7z?BwsTg!3h$$Qd69bedei~J6aF;9-x8q8II&ar
Ke2(hW$6Q~00gW+{$?0NJp(dKT6g0*hljB8Jq7digq;QgcrQO8mXrBL6xm5VIy9vI(uKZ|{@J;)fkPUM+qzGGZ9jxg_SekR5YhL1s!hac=kOqOBOKDZ`~haw3vlVA(eChjX)N+c9%MdTv91<05OO(RmecmzWSau_
tiP>nyTvV|D@`#iUVVbo0b8xbE1l#`B_)Ht{C1T!%JmJz<sblxtZ$v~O;c4F7R+Y2La@hL;AJjGkWDed#3?R0)qO{A<0S2UP#Dm*)gnCM{hyKKr;(3~L?zF@qaNbnuUMZ>x3yWQ^n?K7Wb#`fOe7r8`eDq!!T298
kf>oIu#<GZbFX~uuG%(O$LRE4P_xR9;wrl{qi8z9Hb@sZWW)msyfiC{6ZFIjC}1Up^Ww^M{4?JRwJz8^p_=@5MCJ#dXAu`rv?g9L&4lkgPHju?L>Hg7u<r=3J{V4KW-y+{7fr!GHPvw^yfFbifvP4vmZC3txgXC7
il6n^ZrpY_>?|K-yNU=(u%5{Bw|jY7O~UJOOj6_<gY$*g42xLm_o+V=?u&1!^MLl4gQr4RCzKXb<D0nB0YB_ZEi}X64zc3HUx^1Dl)*3AV)a*C#l$GtYpZSfC5N4jQcBW<OxQJ8kvebebxS?+(FMruoesiqbrOF9
0;Zb4njU3(*%%L}3k1vlEOqAksfzXI3a|T<zsv2A++r)ui`BNq+!cJ=fPkvAaHK0P%l79P1F}mXzepRgXdPMIfb=H$9nJcfc`>1x>brYl<?oe0R-hK?8i*PG0w)gefSW>LyiP@+Jt^n;L6&HSJJuzaRi~Rv@>(3i
DKY_ep7{%SW+No6P-}GdZCGl6Y^@w~6AFp6@<aMh{%cY>MjWS~TmdB$p>X`)OowW+n|N+7_%|MZYjQvjYtcgS4hK$x^deeR9p~02@7gD&xE^JgwB8E4S<l;xi0_V&Gfm>1qzzPozdTCG5&QaD<Q6)7Qk?t{wNL`q
?+c^}H`t!gYm=I1jqXuBR-qD^w=%=}6K+pKr2wkyn-aOxr_;_`FM^_WCQ4h>f;^BG=p`&cIU;!oFyxBI?T)aA^qr6#W2pn;^1Bi52Y|+U5NiE4?L+`_w4D9nZsay~=t$FtOiE6>kCZi3kW=7q^x`^;Z~E@OKtd|A
(H~j+#;T-U!*zFVIH*oN+nUP>M&aDfk{8N%w8G6A0K)&URx(;iq|<Op4z70aRHC%a4BjmD!rsy!)#Vnkw8h4Ch_CseNxtVzUB{*u->Vz{*M!SX%WOD_{;jvB$SEYlZL=v~6sjl#@)Q2~jj3BD=@OSp-R{R0L~Pjt
xrs|$W05YX4m|=Z#FzdO{E{Y1;_aua$-?BEqz+A#oe8i>4XfbgQuIiu&cIgHFSm?W`&Y>9I@VOx<|_!Q@K|K0DwkS65dgUMEgy=evpFA^K+zsQK-&*o+ql?0Qu>s6q;8OWPdFgoOjw_`dPwO%>)vt~53<XWd`d`y
?$C0UbAC9;=RU!*B1--q`oVXUvAN35z!u;t$O&p6rp1;HI1x^A5-`ZHCbt$aF*KBPm?rH$1GfrAz)48L(G%J++4v_b32(@`D)RgR0%MG$AIl?R?26eSiHYR|xeC%JFmHR;jao9hG9g3@w;+;7{)|WNj^;o3#&2H^
c6uFM0!ImY9(Y~>xt_iDsj>;5vEdq-a?TLo8Pe!SUCdB8(c-v1#s@=hUM&moG))LBN($YN3uDuTy$4b5CwY$^Ny2}Q10-!mKOPzpu_y@e>ZUET_+MOuMvnZ9S*oeXZzd1Ucd?gYY^~J0II7CO=Kf)v&42nzl}QiM
)a*A$DyJs8=lE9?+j%cGo%7tUqS+sM&}rxwXYd?ZDVqq*6r8CEu6hFy`lt(W{yH_mTMuqk8_Cgui<$LkVVv|e9S=}HFVdb?r4IbAkOp^Agi6X7cIleAy5SrfH6|$la{-n?_GrQr0RowJixDCIDu$w)PrWv#O^|HZ
f>}71uDB83xq2BKsJ@hXQSPUC5FqXO{2M|0;R)OT4(KAi5s@E>FvzxMJLg0ZY2yLC5BD3!!yiSJyEykfuSh^7`G`P$49WgRkPb(w0eBHQ?r!XjlZclBZLlQ)UD7QsR@w-2A7aloPUcbGSuj>Z;4ecA^^}A1LJ+<v
Nf5Q2{D@7h2GJuKF0yz(yu^9%-HE4*-xP^ItS6*hB!Vl;q%<k?RAHY(J*w%-7I_q)d!S9xnjP*8>070O#TOYdTl?1lq*+>8BO@#7v5FVBwl*k_`oq`K5y1moG{V4H#=g!<OGmQKvxz-f=ZcUwe(J4!*CU<yp!b!a
GDKROI{NnA!U+c$>n<|YrwMr`8#I+kuGk0Z#>~E&&r+hAJRrL9y+8j|3zq<%PF2n|_!)zg3ot+EBn=kF&dAE>JP%#_x+pL(h}~J2-LF&HNew#H?c7-CK1>dA##+e`+9J+JuWfbSoZp9P$g_}c!NCHhUDIq=`&M*O
JPd{F!i|5Ce+5TyZ@b)UCssGC5LIL>jC=vN3;f#1F3C8J%N_`VD?A?|1rf6LWM)6TI9}G^#_;*FvWW(mvP!eK1cA#mS6QJ)v9Cp8Me5p=Pc*Ok^YKez<3_oN;Ye*9`*rFH=={YOZd`J0WR9E1UX4%>hY6;_w_t5u
(eao$pRD{k1YkX}Uh~X#>KNE{3Jh7tZ`(402-`ywWG=xDI5+Dj3F5Zi03&Udi6)6ML^<W7cOJ__i}#9cqOwpE?`_qdox8_#3~TbMQ~@*~yGIHn(T291=II@vF`^g~rv*?J^oV_ZOh}W|12ToN`=2%{c5TcEW@cx(
9lTQA(9yyVuQ?7n=7kJv>N@uSd~7`LtFwMr*FDsQaohWnkQ2X>1#-P2Ew^DE@f2t_D>DPrQi_c%*}<Z8q1c!f|NA#8on2gAEY4G9zhVHL1hq7ueNKx+--&e$y!D7AQns5$IgwP8nHf!$O<8lcW88Z!8lXwAzJOY7
AsKT&Zk85hH+_{w?hHKTv?kLnsQRuk2(w$6b}hoXj<rslme<zX^W$E0JHTMtQ=yxr=YHY%Pr#t6M+SphX*BAYV;AL0zLydi3oCeIGH)ylVx3@2v3t-}g~sSEdq5BsZGLnwPEEEwd3r()Ct!Zg&RJr`@3O?0(Sc&f
>T{kTVgl!3UWSjMd<8pni)#Ls?{TA2o9Raw6DCCq0T3Qfo$h)h=(2GGX3qrm9?o~{Gc-x5y?TU8c=aWHhg;P|^UVBctm!_tJG(f2kAOT?ZQfVd&v+n74oI5=RbVrWK??<)*8%nV1U2ZIVBeZuN-t9&pd~WT4v}mj
=;DC~sIvblEcY8akcv+o?p(G#4KfZJr18DtM|)h(A1!A3F~=S<f)WQ)o#mB>^v=pBmoKQITLN=n^q0Wt2od7;O%fC_l})dP5@&(F4_%q@XOLTXdbS6{?$uF6Pg3GKzHWV+Fcvn4vfVAyYi*g?_~x>R7^xO`6pHP*
bUzjG;<pV)E7Py3z$@Xa`PP=4XC9WCJ8O3>E^iIrZT;+u87|oaKJZFw1uvOxF1oJS(MQ2uAktyBF3404(!R3ck^3J}$|q1t!AXy!g%A$@vwU@Q*HLd*ANbn~98~}lt%98gQ(-w5!8oM@Dxf+!UEWM*;T+~ollxc>
E1^o`WD#<cb%IKeOKuA~@FPOgpaZ{%Zh<2+VtSAoSskAplvd>)W+%d=;lHgFSPg7AOO_qRx+=i^4c8TI+TW`%{?$N;!jrq%VTZ-R@;&ByH<fZlJN#TfUQI}p^FiV7X0jv65}6y|vegc94<2yXl2*t`7b5{WvZP@^
$m67S3o@=RiEEq>j*za-0f899<&AUZd~S6ewGJf^{~;pYg&YbH>+Tt`5YmZ&v)yOHt9EN;i*+leDEtTKXaE>-mL%S*r~@a2hi8CvP|{5zh}7IG+e;9o%-qdLR+bgY%7Gx*)V|((!Dxq@NEMo3nF%wKFSRdoj>ppn
I^wZz#M1Ueuvv0kc|o+-ckqrrAKL~n6;Y^tg2WIVPtS>&N>0bSL>VZgz$gp~O}jdSTi$9Lf8Rf7KLJspUDP=J<hgRE5|>K$3z6y!1zTm`h^kq5J1JToukuZ|5L)vR>Nt+b68mfm2*0Vty<QJ?17HTcJSg+m9ohHN
8K@bZ5@k0Y6=V*0MdZ_0g=b1>Q3ZO5D^eWd_P&IR1B17|w7Pn|!<ZX@LOtjY^;j&o(~1tN8B~GCfCPXYSz2lg2RZsbiu#m!orq#RmV2*@YSQtGIrpPOWH&^BhcrhWoF#Hx+$&Y@7C;^W=&V*4z%xJ{CW54o4tah>
qi_B=0IOyyHVJBY0~9K^OX)5=en>%8v`rBTHSZ=>XOw%zLT4R#HC>38PWXTkDKU=@<jURxAzKi(#!!w-9Av*CA2;Eb@w;6u<+Mcdmy)J#B3np?D!3+x2eGQs`Tn%*1d)0wvR9-C?4l(c9+QQL7>$8>KILM{y>pM&
D;7iNQ6LW>RT;#o+<&!%B@k15G_A_KW)e?P<?^urYR2IR<t$Et#%#y$8|`2q_ra*p({c+=tw)@N%^|n{N^ajgbG?g(oC`cO!s$d+CA1E4aH|&7{Qtg$Cc-4R={|7Pc$|AC`dxbrBXQiP)q?ily#;u-3mR_*JWKA6
-Cc-Qmu}`YScb?n&iyV;hIHBR<o^$b`k&3c<-C-RDeZPgGGC(ku^MYBvmCoT{^zW_Gp8Sn7$P$Y8tlf^EsI;l`2fp}-*p*`!O%eJM$e|xiQHmuUo&em!F}nnNkFsg884HGlkDAePr}P+L*P^{lj(W|UID_%v1}{>
9$1Ax-C%YVJ7FgqX}w8K>kFIDPs8=NVlLNEx%H@@yn$>>h9nzN_2fKU0_OHjBggKu@9_#2W|E+tY5ka#w~K;Mu=?80aeo?_o`Uk39VyTs45_+*af0rA1h(-)*L1e+U)%a9Y&J?5!)AmbW{+!mD0?$n>P@^kwgn9X
LpqA@29|k_B)}EA>{zyX)#^mR>L@Ajvo1H>@*3&sn2?Bpc>FvdsG-NFBG*OCKaMvpr$Yw+Qil+X`)h{@L%0Cwz@3^E%(E{5Pw;1RCO!`S>8VAIj2ZnT?p*X#?z6T>171)>l;ZGtL*&=fVpVTma6D(6hnPjD-Vsg=
bz0P+&XN6%N~A@%_&*;Dy`Z&GH9OXkms}Ce*lg_u`my*=$f{|<x@|gtYeX_F0nrP_u5k8B-)PoGO1{O6fFC><$~*{GpqxEy^JIAE1wId8hDR0~BB`PZI|%d#B73a^Fe_9;kttC`Kh)!<3>sZHnUWFc1J4(e$2ZW$
U6x~tnHWn%g(|~jGEBm_y)A25Uwn@axd3NBSxE%yovkk8%<q>`YG%m=-UU!L${`P3@x5_k=9n0;0Ld`bHcJM752I{fIpj+bGj$I9djbhArifRHLv9#2gZDp3$Uzh?2fJ?*EV)^j42`H;WVqWTXLT@YaGq>MeP&kK
9>9L!fZcZ3^ab({c0W=l_xg%od9-^m8ngi<nai*QfdyCACmYI1mlflJ{%UDQpM{@!$yn~@i~nn)s43gkuwzNNa?KW-=|H9})fNtFe^z+jKDrkh2DPl2WO+|0$$jz|N4qK-BDN$3W~Iyog+TN|u>t+|Tp`>Yq`Caa
A6nGwAYtL-T@U9X!a4~XqQ!?rt2$4a)!;+ZhI^Hj8M`8W+xnlxvAs|%zsei{A_b4iBsMBR@|z@kT;cSLwq#=t&_Rfz)R{nmyR6AU4LaX7E(;17w`jN2A}&AjJ;G*`oOlAZ4{crpEC4z!>uI&dLnWj+v=vRbJoKy@
>xEaoEy;E_i%JIvby}x3;9RW8+tvy?(wi|ux`GB^JW>|ou5E_0JcJytPcvf^u;Mdk7Q4b9Ln-{Jt2!a*y<bS@qb}<$RaGJ!GCPU%(=t}mkaAD(qfz)hOWkXgoo^~9vei7QQ?3HF%db{RNW-`PJG!>WbqO86JqDS@
Ug?%P?$4$ip<Kfd3THn*MV+FU>V#_O(5K2X?u5A67HVt#Q0mb+?xvSZ|MWsO=Vcop=T(8`VW5eE!B9rpNc+DqIqS4Is@GLI&9uHDwlH{uRE`Mb1TUfdrh_9V(D_1>8C^FJ87(4nQAQ7sM~*Yl$&V!DE^?_w;G(bQ
rHLl(WfL^)a<aOrkOs#+$wAMGnvy@ga_BTtL8*<{)rIr6MPTz}=pwk~xn=Z~#yEQxz<FB$hUa(>2+ZVbl3P(USC1Z=pC|KiN!QVO^iS1*%8o>Y3A$wsEO_ta=6_8%J23}gyvtD){(`!>K=ADmh+<K(Ym6Z+Wr3BE
R*+h@@{H7+#S7#&hEhT=%Yp<(GbIhl`Vm0>d-O@prJrI(<C)^8G{WY3SF8GoSSAnncE+UEy(vNps}H6bcPJ^<DgP&ZS|+*KIgg5`-GRoch5?dPqbodBNZ}@A(2Rz#S%5<EWG6tnB<xxikVTX0#Yv#|Pb*KJ0zfw(
bm5%cJEAM;O+0c`laV_%s^@>`39kocoQt1Zy4gwD;AjZtA6B>ssAI9IoCAOV;kA;^d{^Sd^p9Zt5r{DSlJa`APdgO}AZx=@FK<_Jwy2+_5RWAM{oI<zZB{UD#+Ydz##Xb&M^Iam2;CN6r$?E39$_Wp*?f^ShGdTv
ftAD08SO+AY>sWkx~Cggjc~~n);Jhi7QH5Kc(bxVqL+K)A>j-mHUKTmRBbz>iDmsk%^YeuFF}P+7BORQjg3ovBsNac1NewWm+{nEGQ_G7#X+kCy8~IJfsV1eFv}IL)$E^iekZ1CX;dncr3bHO-<DJ~Xk%mKFVc*>
aCaN#2K$p7$^|1U_`46^hvOjG1;Tn_P=pj_hzGac-;zw`+xVL}lW6FHPXZo4(zI*FTnwvKu%-LwVxBs!YV8wxcIgVf-KV_m!T5FS|F2=`br3+*U&F2`x>Fy%Mz=Qi7A^17`90rK-r>$t?(x+VD)}h_L71T!_B+V|
M_64#=4);jM<m8u1$I<}k8g3(UN_mUlIEs9&xjeDVvI*6E+x1Q1JYe|RL=%7ED9hTuM+BPegP%bC;l|d#K0v&_jC?4y<>L_kXw-bzu`*Q6Qch+5;vu2(aBqs4wy%|3>jJf^)6S@O$3Ipy!jW-VN_~vkP$`erw;Nk
Wll&+Ir>WJEl9E>p_>om@a2rKoiYO>^0uyQc!WwfN>;^FVKyq`4$v(gVxBdKItTh8YGy2PVessq9YD1HD61ke@G(_)R3L9SH?%BJ35p<{36cOiwA_Q<W&AFyATCDky;+vuw#9NzX@~(HpPjYl=^J%8*({MuFZD7G
I%;%#M%Du_nx$Y<N36uZ-wmfd8NTlAhG7sb@MirDZkdomfs&IAs|h4hHt4}LCpd`)m)uyg2k)bO-K5hd4Q*QbSLtFnQx&0Zr;pK^G5ekac`B-D*pC<iY=FJplHYH7?3doL3V_iJ>2f=(o&sh4BF<$b^IcQQb!U~D
q+AfJk^n<SU?e)rEkRK-+2M<85Yi}LAAo>geBRW15*^oRM$$%Ny!70sAg~`YJm%AzB%>{*a0j-T<UInswtDLcuJ}<^c}G!OFF>%k8{oiW&_N(b+3cm6XiwUl;^czEUfmBTf(6I}7HVvH0s9oTE>&KRHp(5R&H=Rc
@{VQq>*c22I=F=x)f05wYqa8j5*TWEQA00R8QjT*=s54TDZ}Ri+)-gaS79q#+J`t#WZpt}XX1adP>JWvR4XBelPrUbP@P*UFdqOeAXT@7u5DX64j>G}<%$Vyx=@S}504-Qp0uQ=)VBYbi56cc+VsH}7|Tng<JLm<
x{~8I?Joq8b8ai1A9W?cLlmWuW9OJ3<54YUGZ7VVWwK{ZXRZM63MOIDtZHy%Nm90;aLL4R2*%~k+01IUT|6`4#k(usQN|BsJ`EMk(dx}|R}-e?*_nZp(qx?#sU=Yl$Vm<r0YPKVEbJbSl$0KOPqBbKIOpsGj8}A~
%TPO<@sQ4UfL6wDz@C1A$*_R3q;KhLo~tN?$LHTIq7qW#ICxoT3uMMt33-L~W&cBL`7%s@O&rzdHbCowOF^IFPf_<B>av~mtT1NKPpqhpEwuj)YOa95*ouU>i5zuaNG=#%lvYj~DO4{pB2jjmhg73@6jlxvMu;o!
VF6WU5nfaXnqs8p=-Lv41rafkqWZz31C08$ENtoq?dJsr3Ka<n7qx#UpBR%5Q5&aH^_I-+5BmKlo7wM6iRJ|PJ_7<FL>>ecbYyQ39A*}VB4#6(O9KZ53IPFDn~gV${E#789+pd=#>V?F_}~bY#kW^)+Z^2UAPY}V
cO;u60w;;~=j#_B>DKSUC=w$jDJB5|4KO}FI6p2GEI2e$9T+}TUOPEJxSK6U>S3n?E_GTZRgGnRoe)G@jg{AZPjjLX4HywRCqRm`eAbFcdZ-vtdaQsQ3lI+#BnJyeDjEtb5K##v8CV(w3IzlkC@mKPA97cXRmFF;
1lbOih*2r8!?%jO9>U5g?QTdUVTA(ma_&~BbFoh50qe^fgGOzlgqbV{n4zJarroK+5f&OfFbBCKr3*2h3%Nr9^#;JQ66*>hL{@>~_CO_xP@VM&N)uQx7+?Sk;A0c2LLnB&6h=-l2Nyj+Ddl1RXMRsDCwCq}lmSu6
5mP=aJ={)9sm<WI<mCWCcgS2N2v(~>gsFo;Fj)&tsmB&RR6ad69(Gxmk4}-F-Cd!0a6$o!ZD4j;`~E)~6L!m1=tHZB8<6*5O)>xkuE8F}nC7&QK2um25n44U3rYZAM;SJWu17^C2Ol;-E-^<Th%1_9FMEN~iH}4;
JtuBFM|r^x1rBOwrd7dsrW45mh@_M}$p)&Kx(n6;7df9vMS6b-$zcFSkwc4Wx)bc;z2OBp-fd$f7{_ACdVC9qhYuhNF(?O%6Ta~qY5?0R5bz0W|HH63`2a?TACY_fTa<;p4ORs}Di>r5G5w$t$7)X=<To52Ed&ZO
IwZAJ9Zzf~C}3GTMXtTOg3Ov1=@90Z<mjQK4acG+GI*v<BqynBbTv=L^v`ug^ENmaL}5ZeFc3;bg{N+Ty6j(=n}>4`g>znXTJ;KDAtIddn*B}2#ysQ_OMf;5Ahq=h)`8CJoKs<LCLn4xFe*9$Bn>WHrmjkYTwEVR
Pct<?9Cs(BlUIqK;fJ4MP;4!AGB<Fy2_jv6$uhrpbSaBMa?tfH;x0>oV@v2M#)^^!O=>d?l3pSlhcf@LDogtr2zf=JNCu+^DIN9`86TP!)dB(-3JU~R744)alYUOxF%xRyu`3_Co-rnprQr6E%6}=o2ood+8Vg0F
YQ(n{qJdKewn_;Y7YhLpAP|*yYY&)`tqdPmkzs7fLQY%VCs-16Sh92?Uz@gsJX<RgC3~$IJQD}rr!u!#hc`|z8*EWSJ0ej97h6Lhl)hOpcY0qXG-zT~RtHF^ICo{rQx{k>w}{}lZ7*>NL;nIAtmyt$@GOKG6ggKp
hW=ZTelG$<uf}z7k##^DXih~>4gx-2i&<B$;eKUlYj!+CJ2qFJ9;VB;OTJF1r@!RQ)W&nZ=@SwD`>*1C+4wUby?AdsOOK*b+7sWUk%J%YT0P1vbwhilBwZH>9=G5VPXcp&i5;Ax^Fzk`vEv<Fglp2_AYSQAlz;)Z
bj#o8vRk@}2wl0l16Fh=HHl>mjE*lWkT<>@3pr*-5zE<4vJH<PUPL{=wrEV8{rW9P<tx9+%Rmyxe0teV1p4GkmGH6`sY~h={4ev_2_gX?E=Wxy7*q@)R|ys{AC5>Ys4fpq6DK7N-Niu${(+k)hSG~_9_kWQpnZIc
P;JVIa)xDf6`pqz3tmJ52rejCPpMOSNfbFgZWJgmVq_^OS5rPIS|$iS!$l5dt3XL9D1uFEbdgT*qzykZD#q}9KZ4-@)VFR9kQAL#vWny!04<o=Q|v!;CY1uT>=<64<(mZP5|39QLwOKz^W-N283_Oc9ABavObY=u
AQ2lbfuF-!0g`7NY7O0d(PP<0hHqq1CNnR>ZTup7g{UZmndt@#vsMZ@i;P-5mi~RGuoI_JLy`Q-YnF3;yhA4#4V7XF{;BMmJtDdUbwrp&qXy!=LDm`n4u)V6L}>=_(uyHY?|L1nT0sc6i%O8{HPkIZDCIy8P#_L#
U{-;YpqEKu>xdfVo<zCXhz1~enoUg3HDZRyVgUq@8kt)#XHi>o07RW&UHj_RuPkfWi6^;4T}~ThE2Kh}!XSQ<u6^cLGfXM!Y!Jy7%|G6>KD97<XfQW?u!!OG1pqi{j#=CV>c0yl+)`ar{=zgg<PCA>AqRCJ&?xpl
77-H&3T~C!pIZI*v$-T1a($1=n5+ixE?LrT##_R1)Ki0wLKp}$79_CZ<D^GRNu8GysIpN9D1M4mR>fT{v9uml>wT4crqk5IcRsoS5$XTnoL+Za3XoI1{6bZ26C$mlg@dp5jAevad3m2gITgD-JIlnjI+V(P{@1+n
vUdi1lZQYpfldWp19I05@#K9(`MeCQM%QTcd0eaw4YCB=FMgDp4tN!fOC>@&NoFd~a^m{NjG8Ve3*k?Lh4Pvuo2qL|##WcUvhyf+xd1pxV0{i1M>yPyf?ra7D-cCDoNxBk-7LD$t_~Wc$~-AfW(t^)H_`G%$Nkax
`#7OmxNt6!E}-6dDi|Rg206$ZLy{CO+Zvu}BxtX`7>5;441kODVK5d8T=lgC9|r|15RH$0$(!aPI<Hdmv&u9mDQk8+F(c3P4;o#yU<wne--=#gyO1ZLT`Ro{<lBoUtRm{zi3&^5j7jPKC)cO~iZ$Ft9>z@~Z#WAg
t0xZ~1Ts)ZM<qPS#J_APmRN*5<<39J&=GIafpG>cu|R9+jitj-8t)<wb3|ctpK~mq+H-2v?-qUrbslqw;x#cO>q{nfNIgd+WPpQFCzF|uYC7IE{GSq>z&p*kCVk!A)2X#jLn=bpl!{}`K41#xTtUq!vir}nl^vhC
%X28fKep59w4Xs`sLwIVZp=Kdq3A4MCHn|9rk9>0i;=*J+|w)j9VqR;ic3IWatXw<oZ4zh7z{r^%7qB`8kuT+FE5I;=01y@Vj>HO*pVZ0s1>xt_ZJWn6LE-^|HYF0e+s_av&2Z%r}_loq%S_qftInM?+RVVgmX%8
Je2Hl5FS9Nl8H7PZA9V{gsE;FDP-YxSz9VRCyI+3W<w*SXrb!Im^P#2hZdG){s)j?c>$=A(LDL68oZAhfe+1I1#JV5&vc~UV<Q_#AW!1ax<?1x5nj@84XxcW2~3T!W+ij3VsEsZ+PyY2r-;{Et>DtPl#!p_+|>5^
V1O9UQNr!J$WQ!!3#Zh=q#r<9lVc4BA(015TGwJaIuaKL3INR}p04^xwz{w|zp5E{!tK;dLl5y!)zMWdn>dqriB|~(D+H|paOSGwO0Kpx923z;2q=DkNdS5uJ8UWQPV0qO)wQGqBa4_q7qp47?$Pgw@w82KIFAP<
_cU<Cisr!}Qc<)0+bu<i5&_wXK`@(#R?|yj6xEz)i7QL+Ef)LblV`S&P2a+9ncUn|LK5ReVV*i_$w>q=g3U-s9{hZ8W1mAG95g`Ih76u}m#{Bb@L`J&0^qM;ak{^w3}%yrIiOU%o}%&%Nn)wQrdQ4hDl_q4d#%<x
m#OjAy+4&olr}yK09O%TFtbjXvat%D<7qZotZ8K{@-2e&%lx$1_@yW<6%PQ}<guQotm7ma4`8bna0chP8A%SfnwV#LAVVUyC3kBF2S&MiiWd|I7824|#jCGLXD?3D*Kb0h$-bSOR&~FQsZ*XiFu#c}xKdGvuqOlx
uPA=~ac-`?GB}Dmq}u-8vTIf-+HT;yhPU34Nie=L5ii1wmkP8EiwAR|7`DW5!w3Pa4)S}Hl)hO(*>Rq7Mg|yz#0Nh32z^kwQgZf02sM9ZUB=P>OcdY&0g$U)LzMP|v)rJPdKk%o4`w7T5LZ;Ao^3cypCLI55t?#(
gsBYgQMUs1RvE3ve6g&49joBrcpk>3i&}3NN{>#bdAN<k(k5S`S~QMI=DPhlpeB@5{u3ghND6mN2k<CoI<M5-Pjx$F8Xjbrihd;r4gi*67esoru~jM6N+S;A&)$oEKpb#_o&w{nR<G&7-)#C;6&sE&T1MgCA1gC%
ml=Bn<6HbQCV!(T0C!8`cOC)UE31+$51wWXA8C(Z0UXq)$#GewYyDxu!a`Aa)tE+{mSzSq=fLm_@escMll1HnYfx7&xQPNor4NwA<OhJ=j0RX9_z)^pFE&9+PXi!usaBwwh1JLgLpBgLbYdJ`gpd3oq1U%dz(k>l
9${eUKC3)xO^O~1{o0lAIPzq<>|~%kW;GDs*k%o8#ni4Wwtg7QZq92NYiKZZ|6A5>_ha%7bR!HG1P02XKZtkT#}@htQln<|Np!GwqZ?zXqdCmSt>O-?CLatf6aOs75VVem{cW`GvABj3I2c1o5)LEyM-V40_IpGh
e46g2MgVO<XiJv-7A-GQT<4x}(!qKoqgq$45M!YKUnvT602^N;oYkeN9{7WE83oEm`rU3ihhJ7(f`ciyx#d#j+4vkWKB<Bb&iGHvw&NCJJ~=AjN8bFDFZ)_kL}n04trq^%e~OT%|MgJ}xO*y~*RIQ2cr*p@pIOV!
B@A*3{*IJ&n|?XCn49o&L!U)tC%{qPILIP_=tKrE{gP1rH@I#$74_7c+gdaOS^IVtu#8mXae_wnv5hTySs^kP!Gco<a1rtp8kp$x%e}`Gkeg6|#NQTuIYk<|UR5NTA{}H-2ybNnC7b=)Z~`5?u&ET^ziz%65kep`
l|U*~c&nQHk+lhe{_Rn<e2dsnd1kb{cmV1NuW(5&e@RU^Cz9g<B!<m^VHXv$j<<ef<X`V<xxtJraoG+ggtl~2V#MheI#4U{u9RERH>K&O-xsPk50?$B`O{1BulFHBZTD3ONkJ@;B3LNzq5Bzfp}&U57dHs(CXr2C
Gj?Xx0Vt%2S5GOAxeNCtzYkL=O5i7+z}Ho7KzLZw)ReAR568;n3D(qHcFxqe*~e`uL3wU06~lW0g+ZCK_Pg(bazigW5h7Qa>t)3?8zadqG^y>jb%TOPztCa*gX(u)yy^;yuMsykP>Gb}k_A#CVR{b(#pPoPo+{~k
TAUAcz<x`m7xrSNFOF3^r-uw)2B~koc;vn9Q@ffP<v?>sky96|Jmqiq!_Z5#xiw4Pr=lxCUYDTCUaq-Y7{cYUr9%N;gMWFZy=uJXI9~D&gk>$)CuV`_Q)-h(4AMzaQ4=o@yEqom(QGZex)H$nat^__q)$Af2vEmu
WfC=wR>0^d`--2_>yg`MUJD4TqKl;Fg<XsfYW)+R?41C*Qo60>5)9QPQvZowgQ1NXR1oA!<d@Z#wh`PdCG3#Q?ZVG2F&;H33Jwb;)#p12gXj{jPHb7=IXqUID%hWZhG}|#N#BDoFAfPjqMavZp%^1}&#@LiIT36G
N~)`DiIdfVkAZtUbr5Z^fwR8K@bDOguOaE?WUIQ3w+6K=atK5Y;H6FVKU;GmycR;713XRC%dL7H8A2(ICkDMSi7l+8CIHPC9_+3ApUbR`a}cEri65@?H`!Zu4p#>nA|~OOjvS9eum>keRb)l~rLwS}>uVrAOU=hV
UM#x1rmYx61r1RNW2a{gKw_tFf0g=QSfV%pKObdvDvzCLb1>`Fl{gFo1QrhFUaXM)Sa%AcyQ(K)&OcrC9<zX0kMB|>k3caiMO{=4drvrx5L(Ua$t0zJl;)GEwLBy|#}4x0NFx<Vp@M7_Ge0^WZf_z=0d}j|q_b}*
0$B$#g_l>+>?vE<>^}HUgppdF{l_rl?|eGX=1JkKf#$M9TSJVl99ZCr-XtoY%KjuWs`Q-=O<3vg$c{onc`pos4-~bqF$5)`B=I{(An)}Nvk~bhP$nDuU5!Aoy<Z6?U^G;N3Y{&=H<M;2K_@_jg-mFs4xD->tCOvR
_b|3{In3R?%ugsvDeP`R{M$Gfruy2EtL;N_^VF^W9gBDQJzOv@=*18^rdb^&-%}=_XJzaJqOcI@#&`=tLHi%_N7}Fk9w1y)XN*urM+{y&^m76dVQ_N1v<P7Aa~}0WG7Rd(^JgQHc;qg%OEFk$D(;y-Y3MRNQ+k>g
AsjC+Iy_o@FN@_Ogwxgf!z?4OLW{Ro^_)|{bPEA&AR%M;vls$RiA%IxaM&cEQsE?{yhMN1_%5Xk&L;Ka5|9t)UQ#H1a_{470>5`j2U#jXXftt;4U%=>Jcpv&k>g$Xdm9CNsOV6Kaeo&%WskWi8fuodGK9J88QvRE
VRs?pqT4dVBls^IM=Q;UeJrKCV)s=DFxV^RJdH5K*1K(tSgn!lna%=3Xr9@hBMSjReP(b}m7y*u*10vj>k3Z#675%Bh1PIf>tM6ny163z6+$rld*l5RNrcc@4paWsNs`LP0zDSF&|y1>GnNLXLK^K|*I}7p1)a0D
ue`+pIvkeYtS|a;AxMRcz4OnT8Vkn9%&@#eZFX`?4y=+6=0xr?JCsKEU^Sa~I3qW5_f5zv`Lqr*IAIbGM=<Tw5EeyG@6(3|woq+FBhB%vB-C~B4RUWz3gK(qBisPojwz|jQQAHvQS+|CN~%y)rltoxFc4jCydKU3
3h+<6iUkQ-aw{p4Fa<;<<*|!u(|cNr-i0|4uYm<j8rwU=YNbfAZbR=Dr^L4x@%_Z_yts;>LIma*iG(U65Z`V=T4&)!`p)tm#v~9=fqx6SgjYIYCRK>DFvi7U83-uF{?B9Sq*7F^XQ9vrY<mcJj6FuP%xJ6wv+q{K
36xbNZV)=8vt?jrfkbFb?c!3e?GW0DyR#gz7Cb%Z7n7t5ie0jDb7!LaQGZ8CvI82hKpbi<B=4Frj1l<CiCPwsT1tQdR2bN4K|P2HH$x=<^8ngkn#ez_OST2()Ek+dK}7_&O5Ag&CKpY*_%~a74I5>NO;BmyPgY6>
L-s3|#1LU~_36XYfFP!Ne4h$zrHDiVU<sQE^F(zs>**j%Hpf(uK>YpYdkrF!^PVI=D`ZiGfOwxL6gyi*L~JyY(B81Ug`81?)XX$kX$oU}Y9f;rxa8Layu#;A$s*uC78F{d2gGbk!iY4At38duMN$Azga{V9ZoSe6
m%kO1SdIK1grGRJGLBQmrX=Y1G!8VEpPdaC{@E(VSZ=H{(#tuj{;iF2u_82YTY>|~%^xe+H~JNE4ME|t9?5<)_>{z(tswhfLQu?_?>@dt;2vPBWf^N+7gz$XT@p2?!>gPC_k%PeR9ZN<zA2P=BW2v6n}_dWFBoUw
ChO6KbAd1VJ?=yRf)xpp6Y3-POGZk;WWZ&ZJ#$W*RSLA3MR*dEX2~QdcRn2hp27J{31SS{YS_k-Hg5C~T7`=kuEZne=bnN7t7mgIA_5+=B|ttoN1O(xalB#EzgAf`ZFrGL!RgqXw!_^oPPB59PA9S>$<**hqc%nc
3(5~fK*-1qGTOqC32q!Y5LXKGiZdMQ3M0nd)moen@%|o5yKRL0^14?em%C*+gWWKM2o<E{92#18S<bVN1^cJPa#eM*`Duu4Hn4iV8oFz1DLA_OJfb%@_{tt;G}U>pT*A3nHXP;p%S+1IAcgbna~?`|(=`!6J{4lm
oPc??M^D_qXuRp-GGg5XqMeMP`}ymmPzoEvXrsh;9oX6Fp#W1gV>2Fyb&md3W7)cEM9P1jl?x72D|~5^u8QQVMp8h$s{$Jb1j;{X=u>>yZ)vg$pTu_B%KalxRI`zl&1w|<dfN$8jE$%iOcaRLoH<Ze``!{TA3y?Y
9uhkTMGAiWB3NF)_$~yrXwcTISr6cRw5ebDVe?cJn;@5xk{2}^X3du#ZsT<|tcY6r&ch}1GW+;LK3{AU1;$`fBTZ%s!^g~4rFl`XAmI{A#~9vt8^iNo<vdmmd(F_2=|Yp}MDhpX{wWWAU~k}oFpG%QXlz980*K3O
0S5a-5kn*jYCoTctjiUSR&rii7rG;RwDzf8#j^R)ZW}`xu$@z*(uzUDJ*KYHl%3zabu)VIFB_$Ye7+Q@h1wNi%u7X2DCJVdC|-u~cxR?|M9&asXkwpq@LEQ?by)A2Bt7ub_Z$n1c|wYIW`=}(SZn37vx2QMCKSE7
x^8G8rztK+S5vQ?F2(t;j74WZxRzYAWWJt^8L!wgX&1|SF0gH}CD$0ZvWf+sAR|EvXiB1|zt6wQKRKg%S-rn>?l|Byux(iIA<Yd{Hf;z7nZijYv;40d2WOCqI8K=9(Dl4<VjyBQgMv6GD>yc|iI=#8{khtDxFG?w
oi)7n!`rgArCTB4IF(-ic#a*P0=M6@a;PC5>Lrh}eaa$vZ6F;ppReCorWRf8vdB&(mcEz1(IXGI7g2A17*A+4{dn+ho{zdH*zH(_jigM8%6TGG7)*zgdM^Ys&~Vm|d;LsM{!Bng(vtupW<|C*ffyLSFWo#;&U6?7
M<%TEBay)$|E%n#7HAMvkqW8wlp0=Of(t796gqhPFK}S|j{`?y!6<@}NCi!el{!%`Ol%6%dkJ_`b0fi{8%Oo(EAO($k*WmQjI=?XQT$r<M?!{G_%SytU`>v~n8>`MKe`A`CQ_0T)pQDn??XlclP!lL10OUv2t=Se
u_uq=|K$6}$=;;75274S1x|KN)HdKfRz?tg2{r_dC%>CTWI~W@6);aa!ig|<$=se4unr>=7#U4pW(c_vLe|*kp-r=CS)M%+8!Fnb-buFUqbJ<ol7l8Y6h48RD)Proqv=C5a*tzGN)}m34>WgvPeZ~RkeFm3CNUW;
MqJAfi^nPxSDB9L*7X$Tmazzl9X;$QV0JhOJ1eWiLuZYAT=^4Ym7R4{e*#fB*B2JM9A+cKtPl^Ik9kjwP$FE)>pXh(T5VEeb{t<l*9TG~F_G+F@y#B}L+=DJFeOeK8)D2}ck5*z3PklJfH_T%pnHm!0)06eOC#~2
-3!VQp=yPP!pmYH?Z(5I5PA<Li>e<RdvBG~WP*~x=_corX6B1VlQz9A(oK7DG1}Np2`>{*T^Eo^G=3%E!>5-!J-aU?X6iqz!=QJ(h>Zb)W~lj`@ip3rXT0o6YP#@~J3GE2WlU+z)q5XygvNQBI-9Rm0CkOMnpf`1
8NCXZU!m3)m24wtFy{clQv~cR(wn+u`bs09opkb~0K!%QK0ll{h5}aSKbcsFLZTF2N<NGOv1f!o9g2f>TZ<OY=VU<t=pE=Il8It-owxqeS56t;*6t>k91q^swXG{m2QnEok>K+<(rzKJLe?dybP6S|sUiwncL^kO
NZg?Q^w*~}$ZD-B-H7IpM*s6z#3gRBU{Ck8K~gp|>q#XZM1XI<gfS(TR$c}@v^1}T^~szX(A}KMn_2{SER|XW3mZ$U5{Av_i)`Q@YP4Diq=^#ilfgGd7w(o41Q#`D`zMVp9LgjN2vSqUfwm3kWLNZ_uvDTixLO4P
H$>t^zE@Lqa^>YJzfE6FF`Njk;8VO?GQS^RoxDX=PNz?^Xiju;LOuJ^7SmbyS!51eX$B4`Yxld}N$~v165r$xOinxRo0yY;?~bd48uvUbZ205(@#w)bY_-CS^d&8R&<`d+q!W|(8ZfRr&_s`B6HvC4mBC0n?b!*V
VRc^z(dPoQ4?#^K{_eOZ-n;4Krm1kR&?fP>8sZ{X82nWWFA{HC);cs?yHYbzsds_KQ?=4cJWijA^+b*G0=7QK6fFD?9_MIh7ulN4ilVBhK~iHuh(C+5So2_Nu|uSL&*&5Fc-B#wBG=M$P0DV3yWsd<O4Wj*TM8ed
DfluC-|t1Tcss_qnQO-x!*>^JGx)3GCVf&{ysPdt&>Wk}g*PKyw_TqmOpW12-@m2aTL3~Mcr`%SBTP7Z@@}4e=K!pJlp_8Mnr>G80iPvZ`FbC{;3*#4q(t>e{0QcR8)VSRcvvWcC{MMcXz{bF7RM@C3ZB$-qAcFJ
E;9-YOy5OJF-S9Y3VUe*xIN8W_Gxxg^7i`)s{a5Qn;9cHXRL7wF!l{d_n7SmEg>+%Z`qBFnEh~ej3yFq6g=i`J9m|+%*N4`&{0URHOqhl`{Z}lcY5}37{j{RR;)Xi;HD;ftUjiQ-PP<GIYGRNv)o|=G!Eno97?1S
VaA(hd`FxFJl-*jBt@ch^oy<<cxV<Y+=eeo<dP@ZP;;R`ZnA4;-az$EW-U`h#+o7|_AR7X!SzccOOqk-XL2uH1JzN}VaX>iS5kF36Ui$H%r8IN-Y`<~aT=1r&lo5bA~@*VokCj2p#G3M!aI#Z#Mbk{)k>U0KA#vB
5^%DCuet#b9efY4!D!y;9#SyqL^aw27(bTs!#rU1v0+&oUR2mY_nKObLNWDEv#0W=f1ri;*NSCUZ&42(`Urp{2H1PH_xuk13Sd(HCcv&DP7d>1`uv!2^DsA1f$ObDhxriCX>Xl`>ikuUEzB`5(oX!JEddoGi;Gfx
u_xyS^aB8-1pfO!zS~0s))7^X@figRVw+PG<z#Bp#?Xe(B*7;FIqRCF3PvN-kiJrk#C{wp*<}nC(t0#DQZ>80pFT5hXAfA0$%gG)#a}%c&Q#M51FQKSEP!}kRAT|R0R-$$4Z2K;DwS{wU#UM4;x`vZ&LzaiXk%rv
aT+ZF4^$+gU^P1OS2n*9uOT!nI%J|(7ZOT##$O2`M3@)-PXyc+6w5kSV69>ep5>IdQ_vY%5EUvZWnBu`O@#q_As#tY1_qP=#wTU55Yk|czhwRQA(o@ly)tw#FZ6W%9=h=%@#DNrVlP7uW<Z<~l%Vx~z6&KPo9!Gb
nI9j1`^ZVs9FhVjz7KT-MFS_{(Amx}mT(!t(u0zdwzJMkUL&FZvY3(rog@pR>!~SzHj)XbO(z$6PudgQfFxz5G$)1fSA{Z=N(Rp$xUo0{M9jN5Y$7IzK5+=0VX<CFgZAqmCmhh8(x)(`SZ`N)-V-7Q#MOHyzkt%}
=^Bq~y~Z7z9T4Jb1)Tis{2|rU?n6hM@5q~iA*wXk!+nSjC`E^<bD1{MkyFHdtc|0E1>&i~uSN2~X(X7q+QhS`6bEQ3-|zy~P6L9Ue8<e{i_6g%vH3WnNIq7L(nRU@6DqE7&QG1ZaL4(7YrkvnG)+HpI@skg^^_Sr
5Q3%$h+R+L_i*)t=CLJ#^OgxZsW`6?9vB<Nrx*Ox!y!@VdSwAc-7k!eApP+QGo1}4$b?<~SOriHRD8&Vi((0^!JTJlDX~$D3zX~mFY0CEZo|CCO&moipk}fpQZy`kW&4Tb{w0lbC&h9gBUfr5Dpqmc7nqc|0A(}J
f3Tnsf5IFo>z^;~xp|9tu}yRxrGtXCWgXyjH8Uurz?zMatbP(&QBXz(|A@OaAsH9q%k{I`Z3z|C`xDf`P6c}s!$XdVo=G9rjs=H&rCK-_cjEzX&chx2;LscCtpqU^P396~ER1NrYoEZIr==(B(6`04h{|uvEVt)V
K#)kX*Nmm~OodKe<;?U5yyV;*+-Gs>Qri~^KB`i3qq`NI0zB_1dN-g%I!~IzDGu=zabaXR2SRCCP;T#W|HxmREfobkqI)V3OsAsGb5+{?2^cRXvc4e<V2`tC#0I(R;cx>RhZm*q6&V~>%)h*P5)LCIRgaj^pAQAq
Y1x31%&H1bq*COvbR;(r1w%cF#0G%tI=$kXZ0I6%0#&D~iHlR-=+vre@F)UZ5aw3uhzE}}v8oogSnJHYKp^>bJq-8ojZi?2J{O}%Rs%UDpF{jQUsCOVxg;%0m?&zuPIL$dMRRADFdr~RH3~|?BD70hoU4H?8aED=
I|Nq(4VnNr&J6@T2evsX0_WOsH9J`^$2cSjmpU)*i!@0XeL2<5uTMRw)r7VCgbo%2)obqv*3dNo-P)YQ5lk@$MK~x-H$M?YoNm~NjQHyuc1CMP2O}c8DI->;$5tlE6efd=3Ro*aJ4SOJxgciGP0QPOtA{(Uk|L)I
{+6{1^?@j714K*O4oe87bTsl*?>_*!Fri3BO2^Wg1qLoafl*f>K!1d$`p3fK{{V<)^#$9hxwkR!2I26?&EZoZ&P%qUAfWKIo^}KaI1PPMU0zYtcZ0~iwyHg3)g>xQ3KKieuHCK3_pScLbEeEybmOVg3zWio=v%S%
3-ZtX?Zl~b$h+*zVMQc#fJToDC<75bv;-<>U;H0LAm*Q1YjJS`kj^b)`qdpI!w=TzEdU-XHx|PHR4&P{?`<i(dk-ZWKAhRLtX1j@l2fvFrvS$EF0;gJQ`<ZYNeS&k^+>A4w|d!)4zMB*k$1c~7qwA2C24z=#)W-8
o^BVDF^G)JjQR#)uTG;U!p9#>!BHb=N=&M4unU0|WE)Ew?$C>!@7eX}RXc<DD`+C|XAP$qKW!n4Vzl4teIf85MB-0?={87|_}&mCVGm&vCRIB5L?g3v3tE}9So&m3daPl@@(u)nLZU4U{KD)!n*y7+Q|m+_f?U=P
2df3Il9*u!nCh)NSj-V_AmbYS8ZMMZEqxHCMGR*bx=DUyEeIPSBKRQb*Y8me!83~Iq%9028O0FT!apDs6{bgAXF{o-_F7TnTJ5zGADaBa4KJ+)R%-;aGWK))8Fl+ET**jIEg6%OsTm(#qWEaCwc3nmj6CWu$gtpN
I14q{U&9-C2j9YIS53vFxR<Ukz8lV?g7lRAfnQ$rI#QoU9YV2PqtHMqgxC=CYQ2RFWEyvuN?XiX@(#tUnjs3M;dbN_sTWdFQAOR(QQOsQU{8dpw>c&`tN4m5i8j1872exZhD0vY@jV<*XMy*P#^9{L2zCt$+GE>Y
!jdK6j>&2?BeK8mDy)_RkQ|BSY`|FB-Au6+J}RZz6Q%b&!y_<LvdSed?;4n>W<~%W5*jQW+i5t~ztS~iqc37M-2Z1F8`3Fe^vTus`^6dioI8*2jqm#jI(0oi*R;G(B6q+;@7eD-kB+jd)hH3`*yY4&TK?fZ_&2a}
SOWw3&Po@XY_ysf!*bi<121u3p!wtn4uNC_PBe{kG!vhiF)7t9sdp!2Pb!nBtzH2aTTLu`Zc}k)a;03NsZ>U9QF#ug0m0%s<Cr)elc^$f_hxeCX8(|N<WuX931Azi&Fw2q$1S8^lC+caF;l#DErrr4Xnc|hEi6P<
7jV*DxspETU`SRud3oYD8Ios*1a8c53N3Ygi;a&zkAo3X2A|)$0ie;vxm!wt>N1N2uq70aK&4x%j2JLGf+|~K?Q%5uLaswv5M{PLbNw(R=Vu*0RJ}>sT##ABO0&qqg?quLDH%!m#CvfqJJwZy2j%d|AdUF~hEqR5
Nc1(%4owBc`l6H0k{<?NyX2PZ$jIni8I%VzG!}@W&f#nMF_`bU`rL_A{ySEHm>M?7YiAJXs=A68?kx2leLuA=@YA1jQBI<3X94)wjR6Ll^8z4~yVplVJ><KhwV%k0*s0eYKWj-RN#8R)W2OZon`!f2%+@Ia%^ZRW
G)pXI0}5Kz0SPU~BvXue%JyJccl%|TONg8<4$d3t&79<6LhrRF@$u*R?H5>aS4}9@L|bJ$63Kt0A@Qh}X%KPR5L~&;ut7~Xp&{3fLGsFA!KP`h4tK>SD7*zBIcsZ*3!8_mJ@&}Cq{0WUFat?8a&-zq2$U^fYd$`R
nLp${SL%}`uolhiP$W4O%-NGeLV%FN`RmZ~<=Gfj*OujF1AhN@aQa@5CRc#vJf$lFG>Ew^$j*;JmQZ2&pMdf2jl(~&SxIb<MWJ23C8U+^QgeQ?62kfx%6Q*06k<Kl3$(fa_Kp`l6shtd1k9SGBZEV2mRy%G(h?*H
^PwOfL=gQfU7%TFC|bR{s84#}<nKLAFG;1NLjd_B58KQ%zS$<C6Ceb3J+n9CrQ-U_4?V{^U!<B89?WLc(Da$eTngSgiF%vO*~-Cw^sMX-`0lE&i`lKkCjwSVm?%PEcAlXh41xFAo1ih2uf_4asmsR@A9Yrw5Q<Xb
wM<m6j7L}Ee3;o@E7QZRG)>QUB7#LvU|#$*_0G`JJy0`*9zkJm(k7*cxAeLb>X>S(5fU&=B6$!~4m=e#R;}^@^<oqMrkP_eY*zrwxn@m;O^1B*>YMtV^1dZ_B1r%48c1_ex@gtg_s+z+R|jGLwP)5s+uk2pO=Cf|
*iYyqK1zAPd>bGXJs>t07?%xAveSZwJtk81498y7!!t>*YjSiksuiy^xILe{0QT?5S*SNQbR%q5)6Jfu2birL4P-(Xm5t)EVj3vD`Z);=1+oIF3rf<+3Z@)<MHPh{duy``kSbi&<1|Rai>PkVImuxCu(UWO?OE44
SW)tjOI<b<C9Khh^Ih=Iy&l6)n~jqMFqB}pLyNzqGg>77W72PoLH+V^YQ5__8lH9|{zRq(cme~14v)7)hz-W10K{E{SF@AKMjDqzN^Bj&W0YlmKVXfGe?*Ue+(7zjXUz4+6ZrIp|Hjb;5L|^n!7vgo8S{U(6Kjq;
CIC(QE4q{@yocZtur<0~FiCX%)pn<s`>Bpy>8b;9jB&&RkkPpnqp(U(Fo2|5$Vp+TrpHfR1t)@i#leE<Kb$hA+!u$EbSie7%LM0ZRtKhk5)*4C=m>d9u5}2%)&?Zbefon*{jN#4W1r4!P`q>*Xk109U+F0i5}6jR
<;)>e?a%ySfJX{QC@O56dj-lOc|57TtZGZrHc@6_tZV<B+0`{9@$VdpZ<GbgMmR=Gpyi=KLIT{x5vqSdDr+9ZS+3yTlpe*)rrR{$#78^}O>4zxcx_nUHvX+iA@bU>+Z*HngZYbg49P*N&GVJ>`@JXvFJMP^CJw+$
KL<&Msro+#<JbaW18AX5+VO{zD^YIJ?hmydg#;J1kscq(%2SeaD?&EhmCuHw<K*ERRjQ)U7xtC@D!Z@|pH3K4x2n(<Zw`{N;OSq(le=|?tJ^AKm6NjD1*1)=&f+|KnbZhi2{V0c@BIWXbDqW@Gq5``NIXD<p@Q@f
m4Ee-H~cX^vAmEnu#oJVhp{m`1b$0#{5%MMhz-vLX1IIbvwa$$F9dW##eRZ=jr)W#S8Srdm>Kykv1hTY^n>#n@Z{>BT6kD}6)pxrT?FoW*EKJE(O=TLJciVeF*Yv|d{YW)<cv=Mo|RUg1A^qjKlx8!gHihMj}aQ#
Ag)1X)+`a6aHohJ@U^Hbo;}+5#BB%xeTx6|W)~mNbe^_tDEBiOpX04mi@zE3UIfOu_M{6!kzl|6$43IPzPMz0IeQWnTLTP^Q&l`uCY8wRbR{VyE}5?=GvQ@tORs*e;n?ARSDnV3;hGO{g|i%1_NHv6ti}3}8kXYi
nd2%k^1wS4vIxvRnYLD|G_8PaKlE#p_|m?@*%B*lw9oJ)Z8+xCLuvXMU2$<lr|?BzFE$@oR+23kZ}6ZRkf{?sh|rCC-I2NjSu75@U5PL?F;w~k9_<3sOQ~F|MD>|I)w~4FLeTYKbOEsx{3G@<M)iHR&jk`l{J+HV
n=I4fB?<~-tD*PfMnq=07$1u!%-R-F(H&G4wJ<Y4Hc7=;kj#tsAy>H2M>B;&S8jOPk^G2I{$EX^jJ*Ykt?L|~{8tofG>{>P4HQ#yY;vO^*wz@OX^-_UQoO@ef=?A_8_sDRf$*{ep^)>WR%_?{ILHpJQ0eCl6ba`f
VY4X6c|yXg{6ZK&xU^weJYk^Ul0I9~I0hjibJ|M5!Ry0~LK<3cF_cY1;8`XWJa9MeL0*NGI3BfL#MZc(4KooWW$YFKs#Mo|25AD1g0ui!_0u2p>wC%GR7gKLcV`E9v#NDvYFZ(MuUYTT$4Tg%3(nkQ&+vkN9vG+!
l@feKMkzLg_?#1&Gf^+h3&!DfyQ$?Hj4}ushfT67g;Fq{iw)4}zxpZu0W5|e-`M9e0JkU4Sq<{ox`4u~7Bj?wRb1c_^xH)AI4)}CpXWZyGLgfR4_sKcId%}Wt_g`o8dP)N*SJW2W4Rhak!su0DBEpyZ6s^EZkX|A
xhWVqc|r?A`nsyN$Lpa+zekD}m{IwpTAP(vohYzDo(h?%Vqy`dl;OK1DDBIyjImPr<e39?6+^Zz*yauF4E+M4XjizrO(*3&w_wH61b$Y(=kp3UrrO%1?4-=BN4%TreDQhRXp!fnMm*}4@gD&Q*U_t!FbndRjU<ga
4E$@^u-{W%7vFkdj#Wf6cp>|R5TQg_c1{~mUOci^hjdk#x<i*<IS+&axULp4>#2isk8AL9b;Hd5{38myk&K+22}OOH=T^o0pQ!*ETxcf~pDYq5*Q%tGj2+GRJ9Lot^PUYiY_CfDBe{SVg***Az>WB|LO~dd1hbR>
?}o2N0VDy`;*2lh`CwsU^ZbRhx|>CPAerko{IBUv>LgrXei?6!QapeiKyndb{O}Ku9hxS>mTU;2flET9L5!Y!!|=F0oHvMPbtEB24!ij)^JCBVVI7zCZKvU2V#S$=HU76j{UcPC6~xkzywGYeCg>F{Y&Y6Le-k(&
x4awj3hveS^_X-%6kcy=S+~oD)oGL&e)*1Dn(Mt?{iACy1c4rD_?AaWkae(%Pd9*bJePLqt2w!fgc*n4_QLF^%aJSc&d(FHk3`970wH;|nfd>WyXmvtMEn93etCcfP|BxKPWLMT`kU9TCq+brUSV^JEr@^sNQ&ys
;hASWFwvqVTvC8{U0#d?EjT0m$am6+fv82qLf}t=9|lT_!B__RK=F3vZTCub{gR}A`v3RI$mOs&JPDg^d7c9=GFF_cJ<%g2338459W2JX>d7AvIvNL0BpUCyih~O&Qefj_zMG<O5OLRTXd)N9Wp@LzOf)Q5gpBpm
lR6WM_lGEeno9>89m27FruC9$_5(g?o7<P|0AC#Og~f`R3T>Y7Pd_a-UTd{$7ZZFUtBrJ>7yZdfSh3~|Q$L9Vd$N{<m=>`_$tSqt&Ri7oY=A%D`KG%nWZkUnM10*oQ~+Qa%zR1i&*eoivNugMMT`?|T%cP$nN)X_
SeZsm^iH%ty>Q+LI#;tuzP~mrUCMV`11TGHloQ-VoKtKtMGpm1kWO56s)#Cr&fA*e86r;}FC!P$&2Y?cbgoZM_3f;FeP~KW_x#|q_OC<|cL0wm2Z(CG0D00sg+Ip=)M$g_A28ob{rcc66ljrRz5?8fP!JikQjw7u
r8e+WY{Ym+bj7$By$FihDMp&k28Xo=l(GuN1?hF{Cqruq7Q@h*u|8=u&Ozl}K|wRN#$&C@$cy%s=ZJ67Iwfct&^BC5K!)~-+HOZv0yfR_hl(7$jSqu;EubUh+ho8)sgPY_YK(PH=ljrdScVQFRtaSb>%~*;jYFn^
5YSlM&bge7JyKM!0arD+kHC0n%JqEbAJ8NV{dvNLZhLtlBjIkw78jUN%aXY5T4tB6Y+a0DMlf@ce|h)ltm6TgjEI5#NyE3P>QL`qmcD4{-;u6pqmYd^-a>q&E2pXlyPb^nP?<h1wPaeR1Js8JvqoD*>W?XIT&vHO
e=5s_3bns&nnEpzec;QRi!vqq!lOp=CSve@n{RWJE&t3OBwhMwLJYp;3E^j9A(GmJbw~VzSCze6g&IeD%<%bY1Z*ld!;)DD8fvXK(<h{Db5|911IkiB8B2#CK8;2kZaw9{WrT$S8*2-jMzUJQUa=E;^trcI{6D;b
5ii^=Mf(kivQhzsh|XOkOqc0sn%im<;mqr^$rljmhWTZ6lQqks5n5pYJz}NB#-I)|T;J8#5coRu*b$J*4+8%?V)0?MVIjK-gAbC$P@^Xd;+RLb`f+b8C8%@6+0bY3ixM6W=>~M?is;?HR+Jgj(N2_TDN-_Wwki}x
NY_6g$wmS(2N))6N))LP-%no;)S(p(#4(8(BQ;lW1}h}oaTI0_I9hVGVcR_4M|s0X5Wm#>7&Ml<Oh3#p({w>7P*5}=lWe*xf4%U=#e1UEB`_5T&D1*-DRffmh613kBuVm^t5qo_V3TPe0#<wy`#Qf;)-Lk6uRQ9%
#|}Zd&$4zv0R!4$&?AqHScwSMlJwDe@_o0rc8k$=J(kmAIt63XKYc0;2l|hE5mTcnLwMO1Aa@@YiFHLML*jadhuh^rG9e5-0|x;#?uD&!M4-3yyIfEHG#%fx;KQhZjck{bQldJ(ZRB)N7(q42mCASPm4^vt*n_(b
4jW9kTAq<2$A8|pIqYpaDhyo}x8)pdfhX;cCMbw))JG1#{wf@l9m&gLo>}0-g$J?_Ydtn$Z$wO|#rENz(=tbpIw3^`XBq@drr!fq$Rjma`L4tj3IKN!lwN<QyvG9Yv6YKF;=NyLkp@{9t!&h#pbx}Tq)2}B7)}OZ
`iq-H_B?RTOLqUK@~wI8vl(3HMQh>A&dYbme(Ad;bfjGP6Bh~|GS$u4yjh(ji~w28Kp+KmF|_C$Arw17x;2q^5f*}5c0Q6T#3NP_O7ogJJEJ&*3Lz<wBNPv1JA-3LRbP?LGqV^}iD|S7<Vf@1tC)CMa5)5IipaIB
C-{g7swH}_3E<a@Eu=P##`BtC4)s_Qw&|42D{p$dd<N*ezh}|sq~z+==F`n#KIts!cBJYfLEjA3qFH7T{)gsy{|5NTMvGCjUxMvbS7<JR*`6epHO-NiHnEh`tP_wz|5*FtwE;loza#gtDc9>k&m(bfF9Ok!6`+EJ
5(*8_3`lG_+Aw4THmv-Vy(nk63uG{?eLd8R8bN0ku-c6Ywsl^fp_LisHBFr5ep<9$OKx}XPhISj$|jRI7@tQM1wIF>0yNmII0dR>1I=0aD)LjuUscRf3$i~h@UiclX@?q%4vQrZC5o^CFDr$0fSsByk!uVKjdNk=
5O=8vUpc(V6|!Qs69kLUn0f3K*t4!%C=H$>$G@TCHPJqcufb{Byt1!J^lh7Y+F##n=5e!`Wgl~VVL1d*h^+bvf-76K_d|4RJuI>jCPYC=QYLGn<SW!DC2)o~5g7LT^4FR6&}+hC7<~qs!C3+p10axi`dPW`c=nAm
_htw~E!ii#kf)f6ND?MIBaXl?`ynQ3=*?4+_Irq%sFcJ_ECX~Y^#{YbUQw;@VPbTaxJC6V(>{^27aTJl1wXfcD!unaL`QQq0rG98IDU45zd$E9U^Nfsm}74a*h4T3FvbE@y#D)QGEcA>wq%r)<tad8bma!P!7Gx7
yo_K^ZPnTVLy(@_(yPcqNeM3Ra{|)e1%J3xtaTpqa(~j?7=mX}oXw|<(v?Q5U$&++Le}C?AoP`hQnbi{#hN(u3sN90n2{w6#B+?6Jf<I7om7^nOup~z6N2snWMXC}Wx6UI0>HyoMe%UKO=+1bH=uD2trQVpmv>Vq
^2zy5X@kN-wXOCQVTo|7?m`-0PV<h1{%nl{PQ^aQ#or_~?{#F1eLR*5wn5^<ycw~I;xD1>sr<x#e>wjuXGF?$L`q;GvQt8yh?15TFj&k}u-PX`<=X@khe&pdO;^zq)qze4Z~Xc%NE(r)4<Q=zFqMBjaXL!1VNpRl
0c)iD{R0l??tA88pX%p6l4$+O`Hc$0XD7iYpK4-?-K7Pd)Kou9pkI+t;9-*l+c^96I$5Kd%Ax!4R`ND$2ko9Yv!RP&OfOC$2jt*!We=^$tDRdWDp{R8qkIlpkbqBSus~0yZB8~tLJzxaQA2h*lm7B9qB%qet=X~{
MY+jseSi5WW|*J6LP);=V>SCY-$K&EG!CS(pJ}!O9_JdamPLj~LlRQX<DMv~9vNSXY7Gs;VE`LO9oZZaS?R$M$nzd<>B(zm;YDnfdC)Be5Aa%5CZ=#FIhV!wtejqY6jw6~pN{Wd>P!wqNCinIKAoDAYObbfNLjXW
8uXb)GJ2q<SueSavy9x9Mj6=$9?m_WouNvwP5{VQX`Xgt?TC3hfF)dbvq{TbypF*m(V=JJ)P&ZL+Oe^~==~O7m^msGFRQX^{g_t^vT|z75{<!so`bLO#&AG5{fxAP1p^_&mYu^ORy5K~8RktpKN7`*4lAjdAN}&Z
WIuV;-H3T$PJiRkB5{W7U_m03mIs0>BBkLU1B-om6A|EPHFdW@V^%c|TBJy+OBv!2hddRQ^Bfkck#89=5R$>28$lOer({84^Wn`wuD*?(g6*=a4O21C20%XxWK8DftpDEfGr?>`WtL}xcU911sSVpdu@HS_e2qcb
gQ+u5Ts?B!kP!plSbE6DJ{P!SVSYH+-^}r8(}jH4?X{o0HO6xNYwno3M;h2FlFH(Cjdv($D4}{SE?|T#_%Q1W9`4R(0CUVdFe5{=(hg7oXbR!`&Yu3{xV~*7n+Vh^W&QvN`uF!Kfq6rQBPCO(0SXi#<cmH;xym&E
hY;fAaA0^$@=<r|Iu43Th@afO97FdN)7ez-G{17u$hb-dQ1rf_E>9k5>)&ZJ2Af%5d}S!uv^4YYL>c?MhmL1!Etq{8955_lK6H>@H;P?pB7Id;KP^sXF_>=RE=P&KACqX9@C#oJ;57d{tJnG9V!<u4qE1gaKAB)p
X#n|n1T-XWJ%bqy2_vEik@AgT14pe~O>1*{Ial|vNJ};)8fU9+aX*l~8)tM0Y%D`131kbRt*~{o&xU)Ls?iAA_*6;`vr@RTncmA4KUuYw&Jp$P?Yd(na+iV<L~u)(I<sEAlQ?Jqkp!{X($<pu&k|z6yPzl~F2`({
6$Uq@c0&kYUwjWN^jk2C0xjh)0wF6LHYqC!RgnrrW)TztA}b7XheG2lC0Ae{#SpluX#qL}2nTDgdp)ciKnWuzZI?wrQdJq4l0JV^fLahPZvdY@gdZRwgR(3)T7js&NOVqRmQWvWIJq-w|6nkuGFyqxWI(S~)18fd
rMA@|AyGo`4?jbXvWVu`2wH0g_Tmx`R(`hn1!GhxYz{AAG<}lArnXQhPXe{<xnNIfz#D7<b@3-*Hch2bfq&%9`{9+GpMm1R+ph%R2m<aH+*lvo)HnD$RhTAdS6Bp=6J20CW>7O7jER4ma5u_E)ZG%g#K}oTl*wV#
ZJjuF+HWx_ClMM1M3WjFq5mp{$$1p{&~#mhT5T$8r&v|Lr|r{&`j?0Y8xo3c@<}?~&_WtMTCRfLK;VN2EXKZ?$=-op<mprkJz8L}150^52$s!lLn)t-(+@%rrMZV!r>f)EwQ}qNI0Y(2<v5?i&6Q7d7z9fRWEN>~
@gT}Hh4DpuK$*2wMY;gVK{8N{TTTHas-v8UqG?3~7;GFi9|ak8$U$gxK`@qy2sqIeIJMOvVq!=#qg)54FuinkLiGd)r<{;jZL^`->9w@SMmNTNzEX=fk>m>(v;)On$nI(Y$|9c%c69_gBaeXRh^+5t8dO9QK0_mm
BP9VV0xB_Xi{b%lKRv^~D<N0k#M(c2v6u|&$0^K7H3S@E2uf84Fa=gPqzH2Gr`KsFfs0)guDm~6z6dKd^+K`=-+_5*Yp8-`tu(Y$+7hNcR)o^PwQoOFGFo-x8SzMGr0dZ8=w??krs8J(MLl>A0f&(wbIctm(o!<;
RwVf$>U85G9b+}ZmyyI<MVJmBCsu|F!tQ+rK$#Y62uhm%em2#uHFZ8B$`$jo0Dd*a&z%m)_npUIYXeUaca99kO%0@)fbKwVr=<I|NiF2yPir0Og%yGW9L0Dvai20+5!HN7@Hd)%SRV^ij@$+ZU_i|;6*=d6oISfB
DLV7r0eIK5I*G4&E<8VfQ0-gv5+sAJ9+lwvJAz0(F#3Wzeg>zAPd5vFpD45@(p*dUYOY#dcuC}j@HPb{8ljaHRHXBk4(KVn(f$B`!$=#wGaiu&Ff~MsGCfxlPz5<LRXON%2p<qVCKfp)gtAs6E<;TP0U9+4TW)k@
IcjP!kx?&B!&e?GuvSt)MNh9qb<r%{dsL-;mQ}Y$Qu@L;Nmvxq1QE*GFD@t3R-r3XktaHA1sdfP0D~^lWDXt>FLn<)@+@zUCqSrzBTJw9eI#I_7#%z`H9$FMb{3;?M2>D}1feo^BkVF#Ul7N_7T?r)C0Y@)`xa1{
H%V#?QzJnU<D5II1$BU=vI<n}Enkc<KjiO0Lz-IDQ*xGx!8JZ{>dAARFXm{ANDGINA4n=(TlEVQoXwc3CuJ7dEiW!gr92v!T!>y7VaMF9acQGI^j9gQc1vO-6_+g*vBw^KOe4stApggiCvkg6X8Wh!2UTRC>actR
JVR}RdRd-D6=8lDkr&(1q-I@frmNo{wqCQGHs!|1I6O^CYdB~E^neVRo*zOtibCzsv^|ydIAQFGVZ}0SCCKD2*~m)>dD>JYXe79CyREvK7F=`YPwMQ^qoV`tyYPyO3joKXVT5i9i#u*iTZ=y-48SQ>tKWEEM>8=I
$uq0;GxVG-)rl$h$GN(gsk$IZ;s<zWnpqm$O}Dd&S{#rh;!GZrs+xv+RSPHXv^Y07_lVIkNTPAiN@>M4y4Tg*q5{mF#up`IMijtO5-RAs>OOQAv|b&dU<MG9HT2br)<evx0|@8QHV{k0wLtcjX)tO0_5>O*-3eYC
h=`1Y3M&bKJt#IEm_S3R@t93cbAXMH**2f(@fs+9p5Wz14n5GFP+TvG0SX<y8W`Glqnd#rRXUwuKpE<@z9>L8hTT-JWB{;JHnLB~$qT}s?P7dFdI?Fi1s*=^ZfOXvo22~WDM*k6uw^0MQ}%24>e)uh>AMc4?yIV)
lX{#29I`TV*2G#NPqs988fMFIN=5Kj1$qEQ@Q5E}KONd08MJ!VNt$UHvlj5Vduk`ARe4>mqmWU;%|cSx-ZqY_g{Xfdv;9#N(~*#>P#4vCIKaacuHBXXt-!B$A{ZjuTWWRyToyW(-4>Cu*VIMI10~{0%V}!Ojx#V^
;p}Aw$BEWFZBx`H(*Z;dN)TIRQ0>T4C$4S<%!rlFTJePGpCS=&Ca=-_h=GA8$@k0NgX8X}NRD`sp0EWjaUED6PPUk+>t-;B6FYl%avZ*304TSX*6Rsss{jz&B1mmS-!+%mTqk-2+&f#{T|T{?bQ*B|$2V=W0I*i>
adofXBLP>4;bw+)N5Q(N;Bg`zn_CU9^yZL3PZ^{n<2`WefW16)!M9O6c_?s)Fx5~|$oie}X}a_MZ|7y>vy08WnB3rareIt(1U#dXQrQ4RPI)fgHS2BAT}#2Zg%%;2hWMurBgqF#giv>x3`(0m<jULczgB*KIv38V
i5~Gl9+MmR3oEO{JS3g)ed1n7s2p}=mj#*UO02=7SmzaII<eeGAu`SeKL$w;odj|FMqoK*A$&#k1kh>J4Vk!-pFYYty@v7)1e%>F#>cFf*(Gpb!KJOdy2P^Vs30oxygB=9&lVu5il>J)Pgq-c`PR&R+r5X}jTQWY
QL6w$u7f>CM{?Qv^oly+Q!%M^N8UaAnQ2Adgs))=TiG=UBDUTGsm+g=u4>o;=lI4~dNKUowyk$GvD}HSU<<!x@hMs?5JWLA<TQdmU|PL__U;DanN<g0S_O{$e*HzckrAC1RRz!yS1-cmPQf-=?XoYzD6rOS2dkAW
9;EnIz&l^&H$79GpmsBF^rVrs!}1;OiMV(wUxYYdlyto1h^A%z<sj%+{){K!6NbdD=UcfmHUG)OkY0m2Rs13c0xAM$n1o_u!y217C}2_kO<NFr6X9fvUS|;LSsQsuZ9gCcCj9pqq}403q#=u?3Z_tHBmpU%7YxV%
2ETR%@hBX;S%jt1si<-8=0Utr-Joqu4e;~r5kw?OGM2O4yn69^f3ptntuRM{lpjZ)4j}N-R^h{S91bi6A>E<1XVgH_r+4aas^!|1Np--Sip?z|C^(P}C6YeROFMlVVAJS=tUg0`3xP56-wt~DqY{ZDhGx1M*i3kQ
W>Ny$%p;bv&=%D~c8qRpqLkdcT+<o<3Q-rSoI2)W6l;;t^)OwEjSZS<7=Jt}(j;mmLS;0j3Ios7|LDZyc5YlF<0Wk|1wG94=u_jBy@XMO5S1^1K<KRlxr9?>Q!veZmij?`-c1p7|95hm*`K$9Lz}&k@uH5Cr%k`D
Nw6(Bhkk=bIKmfMElsXq^?4)9*4{&~y5({*3m*(ZO`Le3pDr*H0!_f-Jzr)zb<s6r3yCy4j>pX!&3=`gdLL%`Tmg+hHaXV}D(VlO?uOh4i|+0Ubg@?atbTzqiwp`{(P*DyLX3BFq3HA@66Fa;pqj6bdoY(1zQJf;
9T6S`JV+>Lqm(i%wtPr-aEB4(w>C<~uOQmwFr`P`7auZ@f8C2+gR9!<#^J&q$f^By@Q>_FWJvIxFSxG9x|<3@1_8=!*~d?R(H(O;^g;<TVZ7(zFjP7hV~1<Fy{VJG-(eq96BCvTQ>p|-t8_+ZG(VgWlWI`%K*Vug
ZvoRZfox@6wXI@7KS3f+D`LUrG2|fUPE^FL`W+<>cX${}Af{(;?bxIx-Q$%<0)?F35>6UpC}KlJs9hw;^iP}iHp2Oip#-Ed(&&oJOL(3+8^9_4(2!V-Y}M(T+dQoH98kD29n5hseF{14043z`dKjw$!^~dx)9M!0
0vk&d2MF#XKk2?mBMb=q$@>ey%1{lK`NJ?cz&vz=OI<8ns-887;}&5fOtS2GUBP0rkTP#NV-Z19=Okb#0wgO(LB$OUn|NXGvEz0T`Jtag(cKFRy(eXE1kXm^P6{O6x+MS!h$gor{UrCbhS-c?Q#p&Wb5pK`dJ?P(
vilAKK0_~lCz1P$E0F(1g*!cIsXH~H%VZM7gYuuHAZr@L4AWB-#KYKZYy6&3?o$1H@Tt%_67c#ygu!Y_i%iR>Ph;!hn-wLCJ?nVh9~G2MCx0DV#4qx$SYEP5nC;&SsqKW6PyDF%Wc~XMYEoex+fb$Tr_%|PIe1as
Bb~lH@NrrhsTJd$F$o!D9V2YCX0&Te9j&^V+o$r_5W3N0M;G6XAvQ_g&139I6U5fqwvNKi3+lT%9(`ppqNeU(VcMRw&H10s2F6I=g%teG%E_3t22rS{NP;tf`9(@Uyqo4~_U`_7=4069b5~3E-A&f;M1SB9th-wm
2ls74e{qhhBX+ilwEa^!Hf6Zt{G+OM)kZXU=IBO~c(gRrY1f#PWfbfAKhYu!N!g;j8ma<7zn)@A28K!irsTh=05wm_%W!`&5FR0ORk=zBu|oue35ihhF&NVmYzuM}bW614=UMb?m-JYY=$ifRSC>#He4e;JtGfaZ
&TRZ0v~7q`o#zbNZxk5nlIx(r+#z1K0L(_TG${@&K`oyxH?9PVKmfYIDi|BBdwqTQ+N!h0vlE)OqaxAeQr(Y4qI8HbP_a#!p^`EdS#;PkSZ`0?nSog*9>f?d5L+FeZ8SWfv5A_dEnE6-Nm8vXdtH(hRAr1N=^*Zd
Vh#zsPgW#rL+Iw6!?%;&eU1cka-vYlhd3l(Re`@8{KbwI4U&)@s3AO24XPL%9@eH>Z@(-O>FouXJa^+9j;yJEYfAVkFfFtIY#U>`&4}LoVe)aS&ilo$M>7+MN*m{dPTbvOmH&~oyvsbVlAw0ecnkZfL3In_Uhx9-
iX75Ox-m*7mJ>EJ0sE>YACQIY(#1KC5LaR{A&Wz23a27~V?*8<80&A!r`b|~APfLp#0*UkjC*e?qSLxwOV-k4a{`Ft$K%r;wEpmFW)#sS7)xxG**;MOAW!I5W8vrc#7yH+v2(GQ$#kfCZMc7NgY?1G?E6Qh5f{jP
(&49<>JHZsxrgobwXHz2=%h9MiqLoH_sLl~myKT_+8t!D$ZZwKY?vy8dRJmVhj}m4Uzrg3wsyTaeI7-z{_ov`*SoYW8ESZ{E+OnS<*aKlw$9#|%@0VfLbU{{_!!IssAc@d&&(05t*A07;;B#z>uo_D_b50rZzw%Y
$iC)K*EAh3U#?H;@R6{ovg~qmKwJ6&b~THAR$-TQtuY{#BZk_8al~5m6n|_Ns9(eqFT#|4RNq8_vSAjb>zDVt{d#X~FfHGO7zQ$DS``0(j|PeDBlIJ};TYXK5KBO`1C&XjODn$5DZAu1t;^2fcR>--3cE-bp0InO
8xtas4)blxm)ZrSuLYz<9kmYK?5K>~EU>NN^l#J7p0QHar;O4|Cp&j|MNqO}XC!OoLRU4#WQEspPL;_=rGkxR6i{nIriGDRjg|*$qp~xl1`250P}{dE$Z(6&97k9(rEHO)9;kk_;lsXuzbnJo>&#hnj`(o$z0Eq_
A6O5?$3`>AIjNp^6w?y3v56B=4C>k##yL)bl&{;s00^0l(enk2kP)g{p$@$><KZ73GZ8}Igv<O-n9Xaru|K5$jFe%_ygzC~qIi+I-IN6~$|a*NhckR`m*nlbW)cGp-u`m4^Xc*5UAV8#f;~^;zS3x#z=;&cPFU*9
-fza`-}!q1v9=z*5hFoWsg(DzaZw*2Y+RYo|6kV_MzR7^2Bgs>N>^5dCOCKD?lKSJKuNe`%0&lym^&pRU3|<(cArt{MTNm8X?m5oUJrhOo&FdJ=(fF9UdM=q@^`f6#cCoTIo2JP`2E$r&J4rNwgLQ=*aJqCVM96k
-%|-mdA+Tz%ddGCcg@VKsa(|n-wa;oHTi@0?RnI`KJe>l6WuTS&&l$k?&nnX5H;nCM1h(2IabC{7HWjegxUx;!ab!hq|<;&q}}?b776SHd<Y!$#)iwjC(egRc@W=KiU2h~u%MYc_b_Dp8j#bI6SL1XTsABsh{b0|
wpA>6DiFQ}K`_PX)6wHx%oIZ1*P9f}WzC6%2bX@_fQ^{cDR@JKRkQo8In8ir4^u`@q!tNd*~|3M%550fUtb;|TWuER+}iLXBd=3_dG&IElO!8`*>EN=A_P<d77g!;!M=^T?&(7oAL2klzO(4zo_98*RDLGcEH66g
vWn`%v!<^+sj>-^s9R6@MBUX>2RnQAcPO^J)h9o7j00drkwh><PO&9LEjk7UidPhs1x&ECfA@L~l4<SDoD47SP!Khn)_LuGD}J}Vtt}wcycZd*9!T=>W4=>dH_@zts_59y>yv%2_b(e4pS2Bu+YdKrSA?<2?#W#E
f~0r1F-xhT=Y<zGHtYQCETZ+pz3<b(i>1Zb!Kl#TesL!%t6mFPmPCV6u8v&cny8E+VBefCkKi>Pjrv#-7}+~hA;B{LmEV;1@HWqmJ}ZXkzFpcGwRZX2yNIR0S2U+PNBuS#i@iOblWSCh%QN0(hK2EN?Hx2D2p)~l
E9heODYC#6O%#*IlS3f_&ZU(+m0ySgFa1^jU0FS)tgHpC+aCwjTC2($i2zb86}u=Ls*@!Lw*v<<jil<3Sg)N(D^)L$-bBo$lu3&r$HV(3+(#}ro`i~0e-K;oR%)<4={_595@vScV)^V6(*q*~Njh^--1aI{u<>%y
uDPcp7+CPi=<ZHp<JElurH58GHa`6=#ZOl;KrY1!kex`<)ukcGW+zQH)(=frc&N2IVK75p;)X;`6<|c4>v04!(am8DYEb6W4_5-+%!N*IifbEI68pMj{Y8{fl35^CBS^R%<WR-;v`!VizGI~mlP4A#7k7=_93_8~
$q~Z*1SJISq9x{14n+t>#^k4<!g^5!*3P54_9c02tw$xGo8O#np9XDvQYS61yhs{1uBzQQe0|*RH;m6BGTm<;uC4`yT%gYBc$@C%xl&corS2b;2EG*0Ia%#sYdiqciZyTtCIZPmD%k9N3QC)_6@5VCSg0W6<#%5P
Aah2$IRFHZB0!2kNe)Q;Id8RAHRdws*tp-x$L3;8vrRidOdow&K@$k;^80d|{D8m%b5hl`r4ShE*HYaSC4v(T4KM|R@13{0h!d^9G?;>%@<_lB;%{ystg6TH3!4W92;QD?_2#KY0o7|4YlAv2Q&?SkeR^Ja6ItD=
A6D_`1`T)Fx<*(OE0#JWsbYO(Ft66}rWZja!5zo-Zefbq>o(tRc1?YO04sD2j0FqIiH%iGY`I^^v})T!xhf*;i!1em6P^K#7n+@-3R|{`nJKc=!wNjLw%CteSfhI)i0}?DXp!b*Ujx5*KtfccRE<g$&_4}--mhKZ
Hu|NT9aP}w4;NC2afI*atMGas@2%u===9E90r#b8k-4t|_5kEBxioW{%1jmO-xx!M9#f>=JI4t?hC=h3{5HR&NnO&043WfC2O1w_r-|gt1vvKrNA~QJG3!LP)|p&Jk}yMZ^UI^)rp=*0YgeX>FvY6!hym52zLm>S
m^zNJ)EfF@kE7KR5PK1%Snrn}Lp@J0UeFtaIkKiNma^SHno-&BPN?3S;Z_$X{@>!%*_v*7;u53FI^xXAk@@qLglOd|cPL=Dpx2EHjefhraiI%OH~_T@e1mw)K29xUGz0U=QooK;H$U)=UGrSY^60vP=@Z0XfJ@1l
Ql(EZOSzwmm(Xc_)&u&uFL>t2zaMlhX=#wSi9ic5rob<|_r&3q7|(6S1TJH<bd30RGGzZZiLpDCWP^q<HYplR;DqzC$$1aUKH$Zv5#wOqUkG{&YEC6>C@BPK;>vd-4agE0_ZxUWnBedUA3&CJ*rsU}2o~%KRO}B<
ln6;Vac58w1(<kg?7yHdV_ZMX^M}fD4xapPQX9ciJ~j9j&F!9`AViabFhPCr^qqHkt=w$Y+)@&Vv>v+&d%5!y4DL8!U$dZ7&RC=nJr*+?I-}okBw$BCoqquU&wxDD-rir+wOqY3FpENPdGeqDIQh`#NEc;KUQ@7l
>FwqDX(t>R<FO^&sG4$4G>HeG4{0hfuSUsYs&^SqlHGSG=cz0DT2&c~^LoMU%9_qr!^AUgziZ#Z5Il&+z`Qxfb&W&41tN^(@|~9xk!S;ffCFP(8r=71Bwv66D;O&W?^m3at=U%uJR~Ljal@!x!*-hv90fiasFoZ2
Hh(%PLg03Y*BzJ_vQLA~mV#NcIuj?g0z(tyP!>?g%g5gyoIb7xcVC)<ICoM`ej4i7gP&>F5W%K_a4uini<3Ap9p-=WBU1n!l7hI@%AYdT?zg&2UnpgcO%0R8Awj5Cem6lAeec&msw4n&VLfD6r}FY_#3%(jM{=?a
Ur1cxkgyvj)PK&^^zdL^N7>w0NJ(8fpHJ~n@Dx1!u&~hRGYLY1D+bmXq0UZkd;xTr&=AjZSwkyG1nnJ3j2QcncWzYf@N0F*6Q0`I7&nj-=vk+jef~1X-1DFzBaU^{n-FUk4<fkyfYbE|NbLII1pl2(S;${Q)9@zR
VGQxO>(_8f4!3E=eMDFQmajxZ=?hFH&rr-PTgwY%JN$qC-=ZGjI~}Ej`GQ6?dCQ$#ly5qdtL=aSk4x+(E^?YnzAgY%@MJfvN2)jC0-dv1(&O#4&%qcYq~7W%?BSVu1cxQYlq5I(dubP(Wa@TLXDwRf4F1cZm8$Mv
s;Rai6og<8_**s-t<V6RrVRNrk<VNk&wT-sHAdr9bCfXS{C8}e7Q7&6FlbT+aG)I@b%%ity4fDQ#P(pVYbBl1f}o;1k~W&nEbw(9$eIJ#H=r%oU;4LbwLaB_&5Kxt2Xw3W2NZTx1;+wP_0Q2Ci-y8>A6}5pyC7sQ
r@?6~o)*WDrX3#$p`Vjq*AbRhl}fl80ik#H7HN2O(tCOPjn^}VOIMrL3SpJ=Q&XtG=H|guCM{6J$U(6VlN2AgjKQlxinUfGc89{x(As=I0iBPGb16!rlo|jEOtU(B$^?d~urv&Lzh`7FGO9Jj2q+9|rkot`kOQZ)
!1^#7WaWVSS+b<tveBt2LNhUkYEy!0jVN}fy80J!{}V>-l*>lq<`EvPNYf&g;V;|>I}y+&tyavBZu?2mLUC#WzzSD7<q$9mVDDV|ctB~8eHaa7+*Se+vYWW5!Kp9ULNxs0z`$>p=sP__CSWxWdjm2(rEcUp#}JQc
DG;~=z~+!*b5NidQ4mI5a}ip}G8O#7Cl$q$D$$Z=oKS)=A%e;`=TmbYbXh}aquKd?wH{MgO8Hl&NcJ3=d}`}>S+CYtyd873)0k*0DZ>?#xrX=56I&mJuR*hYa3a=&ntP@}^I-kBw@Sha7-EzHO@Jx4K~k{ul8K<-
HLpaD1^(!2r81w(L0-ypng1)}DtkC~YJPv#1lXn+)@XKrdXv1>KmN<DMLJ9B@}rOoX*1og=?_>O>&>A8$Dr4MYDHC-Fuq6fE17hE4;_OXmnrONfq0S1VnHGx;wzfA%_w^G2!0hz=ad&6xd?&*v0gx#sk*u*B542(
fl^;WV+eY2y!w~i61~2C3GMk5dpYAqbYT=XqZ!LLBoUmUTidCF>~k;Nfp80e1Mtx>*@|5R{Bke(3_Q>BjcJdhfo^kRM2HZfJ3Z)0M**sSVE@$&+7tjI1C$^>1s^;XGZI&Poqxg-IQnV1gpJOqLTeTAM82ZMRuMJ7
KY|OK(ms3uL9GG?YyJa1Xr2V5So&KfHH$#v+sff1a+)KwW(A-n(ijda!3~-kOcBk3kH^OE50StQc~LV+08}<HLsK+5cy3=;9wk1Ln7=1XSe`Qk44R8E^|%6P2x52pz$*$EPjp5B*kHmPumwN6RRQonZw?YnVim~Y
28fnCAiH_s0tVYGh8`vr0Wc&o87M4QC{=q1l9dXQu3t1>pdh7Ue8<tvaE)u%A{b)b6J&8!PI#gx*;@l46)TFt2PJ(r9<#~{b)U0I7aUD*9#JYgLgStfV{EL8MA)dT2T0RE8e4^ZPyItx+A0R)SQ0=yr(8f;@*O$K
b`2*M8D<*9{P{{&4&jzQN*#dnvO^|2>I&_9cAF3*o?BrF4LVvjK}bx6IWh@UBr65vDm-Q@IW9Si7fhU9v=Hq+hjMnCXyOPo0*;(qkW6ez@F9UbVc{)|585V*A66MqA(@vCoEIIHP+=PnsLr=6E(X0sq#Hw-4Gekj
2T@eKY!E@O(OFB0O+kB57*Ia_!5l`%3VCXu=(4%HC32gw&cz!#j~sX4R<g4y801ZDvpOMuEj?#=<uuj1w7Zm(gqG3!3em91_DJK2swUIySZ58j&?<sD_v~PrB4q$4W!2YluuJcGvf`h;DfcI+FS<OqEzygIU~3Br
Tg1o{6zn0yx%E>T*B$sU0UW?EmuztG)XmE>b))nyvO>%&fQ?D>6!igz7|9(zsy*l>m$Jd14wv-663BJO(X$c4za#P-vNM#xO=PO&4WKXHD=n~_?Pt>jg!2-i#5?oY!LS~={Vhd9{heJYsFS;3B4pdR!Tf0z&M@EE
Ro9FLu>pEqyd+mPWb-w<>tal>|IRA*tg~8RIP?bi{@W&NG#z>pSAf%k7Szs}eLah+*q_yC+Ef;tW@!dN8ahTff{T-a1`$GB6NGIhw2gm@;)PI=D1&uC2U)Acki;b)i#HSF5X}1jlsX=7jtV=aVB8Ovxh5U<<kx5t
Tkw@S{)q5~pi_sKvljp61>5GTds>?zON*PBEJAe_<exebda+-1)4!zgDf3zev|7pBIc$8Nt=zi~oc&@&(Bw{YGM+V3zc;b32=zh`vG|TY><9|P1dZ@N<69(KGix3UL`tr`n{Z(mSGx~1QQ`BmF+(N-`xJ6eE7(ap
t>OkU&GTdN>O0498l~Q7^By%?WU!vu`8=3wsTSU7Q<DK;Fi03j@x}+Mwx3pdk1^u(h<+Q-?%yc!hN|BMJ|IyDrG^xvYZ&s+8naA7g_1ib{j9(jSTdl~S_N4r(t1r|#ZxOOSqXv|AZxf~Ru-WrAY0*=M)9ChP11H`
oI=)oLke~qnph}i!eD8}HpZ|^^13z~FY7IY9HuxpbR}4xvblk?r{=*$b|Q<;3t11t)^7?669fZGI6MnBDLUBf&NHwUs1wK!fn}0;Pu?1%zqXHwq$^%cIFnsfm%Olvt?W`$Mz*xK13S9xSTP;w1pcN9pxTKzwj*y)
5TvJ(@W0r2?e5adCrnjWB}Gefiog}`hRlriQH@%QLNQ<@Ifufc5}^jMET!gz)3Hn#cjFadb8EweYH(xfckxitM$3OLGl4`pHSnF1{{#kT1H5>@yH=qL^e2Gw_F-vkL}2yux5BfIEJqvk?9-Nmco?PN@@o*M=qY7R
YZkqdZG|OQo0E_``dX|GU#jfVROYaqcW+Y|uN3qn-cMTdOEda<(w7%?7e2#5xu8o!Q7SwEdo0cUol{F3j;5vNtL3+(N<Xd4CsOUhL>%ra9*7>spK0c$XKs$Fm4!L`pmVO}8~9fLNJSizdX$Xp-$riO0-8Q*N_<V)
fO9!Q3K*?vKHM@Iv>RDNe_mZppY~I^j;%9Q_h&504Qm7^ZOmZf_vyKH-AG653yMf^*mhQa_>VYI9b8wkz3+ph5I|mIfaJnwd9}cQ<^gq!ixSyIkDas`5Cj(m6v+7xn_2XKxFPlMCLVC0^9uF5(PPp>7qlY58$SMR
76W~a3Jt3EUXjKDBZnb68cm{Kz95CIQ0;xmv0WX{T+dM=QM^2idl_X=&}hvW{VoXiXm+M@UJi%bI`@R;?*kM&EQL1dB4erHI!u-td=}FAe`Ez3?3nV-BJsW}w>?=lvL64xW|)3KY*=527c;3I-rY_iE9;H_hoW#!
B0$zlR+82fIl@M>3td=-f!Bi;@(9Gr(m@H0U|Qb)$R0azk=3-DerX@-)LShFf7gNV#0vT!s>_3%PryOHh*Bh&e{_ry@_d(wMP|nuZ9tX|NWjd(V;vNeM_$_2)%_;G-vc^m(mOBZWwSsFu?M|K6*yqi_X-EcOk*3|
koj3XltDf-qI)R8ph0Xe`dfauOB+Ly-x6dBJk+N;$mF{PSIO{2M=QjdMPHo$X(eqe7lbZaSrqD0dok$bo(TeM(N``TiN;>AcHU>93=^k%Id2AES{9agIgeHTLO65CPZlt~&vED<!Two3y8!{aiK<s3Ey8O8gjXNV
aLUq8aHaB&N9+qq7HNWdSuUYqcq^i486RD{opNMAYg5oG%4<2FwK-qp))GALoBq8>Hl6OQ{hF=Lpawr`jMrC6x~dI`(CF|FUpOk*Ug&9*<J1Ze6CxH!F;>qvP%=RNDZX}_9QZV;KM+NkAEAs7iRK>r!FRnZ;wo?s
%iLVy=FbMv@c%)G{@a|(^w|NPT4mNd@xl9g08c(=JJ);EZW0gF>YsV=7}XK>9A+5#7tOpBf}yOSY^$gzg5~f_fWr6*Rtx!)SF1>6=4N3Uoyn5>z6y|c6a$pgiU@1XE?;p(egsSWTL8q0!|)1<fJo)|Z?(C;g~_9+
>Vp=SS~D}G1qm9OF7Z`;44TZstbbdJE1K^}FM>im>slgoc8DRmFmBRK6M=|@JMtLf`Z9Pwcp{^B*>*V?_7p+aW8mM9fHKuK=xKY^Oof__4_KJcy#eSTO+b@Q&mc$m(DFt@*X1?p;G}o0wmY=I<I>PJ_`Of;!qCYQ
G0?Y-^drr(<eCRiY=Hhn$v61U8;jDlUWC+iQ1{m<QLsNxIqFBAVXcrPq6Rr*)}CbzQMCYr{lw^{C^xGb^V;Uw>%FuQVOqLFd2wgn*_U9&{E1B+RGUqOIS^`F3x4_FqhDn9!cHeSYiTj&#^&&vsj-Hxg=jUuj7sEi
I^-vHG$u;sv?)yBD1XaLU<a5@O}>){@_?<Y3(lI-Mm2J;p!2h#gLCix02mDc;`T*ID8Fff*a@dIrHLpnj5Ar3lOA<}jxJCJA?%;!h~quQh=|&pI>ZEGEH=FgZ<yobEcg+DVX{BMQs#I;5mZ`~VX{21Nmb3%&LhCd
&{G{D0ZiDwpzooaR8tkFFH5giXo@MwY>Lcv`0IS&!-_V5ordBO2p3CnMQ=*uJWwz`>9hDYwQn;pfz2Lr>lG|0euyEjF(S&hu(`amGv!3)ntC^Lku7fcWP4xB_!COG*JXgdK)uGd!{qK9?^I?5D#>1oo?vx<ma0*g
DAJ9L3I5h<gt<iy?TNE1*jcETTz3Oepe<2wDAAKbhpY04P+x!Au>KQ8WxQwb$*Cg4VLY{VLmk;pY8yQkGuje8ud+YDmLVO7G&1t1#Rct&5rxmrUuqF7qbg9K9j*U>H#0D<vE46U4q)S*Q{_6#N?8U-0Y?$-#24RM
)&zv$?|h>Lyy3xc{M%=feE2*AsWu775&uNulRLlJ7)SvRo+tS~G^TlKV0?O_+yCB)gd1Y25waLIwukSjFDNUy?e-19ll7m|V$-!UKtA*_0>D`QzSt=utZzKsa(z0xg#cao8D=&7J2Bj0x3C-Nzaj0}<6jCmk(c-G
HEQ~AH2`NB0KldEPidZor7oB5k_eT)s0U-Xoj?sq1nc6B73uZ3k$=(`U4<22|MZF*dx)ck6(c8x(|7;rm0*bSh2j)GN)oLwh<=Z!rqw=0t1R-(qMm?0lai_*$X)<=Y+ZE<uK4{XwG>Wk9OKp3`JR#|u!ZHma$O*B
Rwl-oB-9V9^@czzI`b##k!|DOlE_;|DIsN@bXiOSaXPZ|Z6wb%{tURv?k3dSL;92v5Vituk!<@p4b+k{LXp+6F~Z!^AJ-I=87WnavRs%DC}_@3%wLX0^PxRFIYJZj5sKmhctW9qy^ajLt%HHBzzuU=P!xLXDfPtj
6Wg=;12Dt8n>gs-6R^?2&tB%NoEQ%Celkp{`QvyfEKp0>(FMN^9ymjP5ETK+gK_AfKfe{zRyW4q8oe3r6|3#|_6cYz!gb&vLM(oi;|Ybjs-sej-?`eHHxivEH%rI-JFNkpEYI*>NZF{%(A>YXVTH2NR;B606s!l^
1(6V|qW@ZoawV!-#^+##KsZAVXI+8D<+R7|XoOGIKL|}D;Q20Rb$h1UkW<pWGUY^p>;v$v>?H{sj$@Ek0rbx&Ey-ireei#Y1t1zENi`5#1wPgJxBw(?kVz;e1dp|Ri0#oWJrFS2P})YxA8^rjV>mb5)r6VZu|9n#
;qRJfVDY*cRN;bR2h1H<3Ep|rtY9FMVB4M{nnB%}d?W&K%lj=&L|JvJ48fYT`8Ipq^EyQjaTm{TNvDfrn^Y7$?*lISYP;K=4Bgi;TcpSU&P|hpXrOD`MypcU>xj7RjdCXW(ghGlOh5Kc72GCenefy~qzoolgBl6u
aLRxZnlu@AUb@z8<LZ$6^&dqST>A3~W!<wTBSDTok=C5mu^S>dfDl%e{I_Bu85xsxA#Fr?)2?J_<`rjT%R4b@7m~HSlC+kH&Z$$pjv%L*35R+)yWCR83m=HPq{%2eoS@W$*|q1BB<MD_efqYVL}aoVDs*pV)}26#
o<6j@U;@{XhOpWgzrk~kYnFq$=*X{)8A7Kh9Jv+s)*W^>%0bAS%FhK*0M2q6wv=KpWVGs6>;T4cqz~nOQM36IeDK7ykJj4Qv?Eaj-7YffxZEzja2~nL)}v=)%n4ftruY|w`)bM*y1?nWc?O@^@;Lhht9i9X_C+}`
JO-zPrtV8)9N|18n_tI{)|<O?6FP3r)UE}K$x>~v@CXtR?as1_x$I?JIj>}>R;GjVOm|;#4kgwOXX>UcUrsigWT<C0@Z&HDD#@4##{49*B3+uY5(v|g5S9&R$V9ccr{j=pv0hYIApCX$<y#Hc{TkBo#(E(g4ZbUY
(xne=OH<5|#C*S0#HJkmRkr*_V;s|fdw~<vP@src=Q@N!E+-wYQ+Y8MeIN!f2?1kna5ya{!Z}drN{iNNG%jUVKC}N-HVc1~L>mD7a*pF6l?N1d*N`e8<GY@IBZZlt`i($hg&ph;tK0bF+X!Oa){>|U3!mQC6%H2m
?A+_SJS{hH08FC&`0~8|eww9KbPD|a#bKTAh@T*st%#mR=**P&9zuIGmLUroIML3Cx-PD7t*)0DHyM2q_a+2#1#S-3e=|Yuwu1^kf05DU5;}mqlB#CO9!T{d2~$VZkqzg2;tN>tt9IA#A68P^wZWI;?!48^90n01
<GFf$+>X$RhX`Zt*SPiOuJN%k^b0rar>2w?BXf1C8}V<5ZA{M^O~bH{K#x~g1DEmSM{N|U;R51s2h2KzIcL=#rZMS->cR6svn=jo#=U$h0f^>yd5|L7Q6LjbK>Ehn=TuqHtV|QH#uTc!`sbbkY8AwmV(KRY8}HeK
63|2v$AS`a9aC~AEkY$Vk3+j2wuGE+cKExH!${R!9|Bb1IMoXN!0McV^)0}6<IJs&83zgK0-)8g9?}@@bAk%voqsHa3S;pR2N;8BIn>M%tBmUPaU=I93doz~gV4-Xjtn${#+c)28gjdm$wlk9{{ek(WIMgwLY{6`
U<%20rrk|9oXkO^Q*S~TOCPDzT>;ipw7~dP-?3oqrx>Q7nGm89^r_vEKCRS0{J{P2gm;?{V;``*{t@%(ozC$bCa`RBE>XD_O;}@0J}X}1Olz_F4LgNKCITv2o*FIG%e}GI*Z6STJw9wy;){<d!ZX*>nLK;qc9z+V
ga#G=;r&gL;~Mv;&(5l}{dbp*8OqPh8^VI205n(Q>@2DBK2GNqz%y&@e18rB%yvHnAVa>m9kKC(JW%Ry2UH21LJo{cb%LS|InfrAdfuAU-(@Z|%XXmws25q7<lplOjY(U0a94+c;e>p#(qQ6$3foSs*P}Skut`qb
!r;CtQA_!ZX7WWZ8%;(bjNcfLJ@w!n^}V*odVk&kI2$HXEY{}Mc-x6MuH-#%Gh)9SO}aAQp8yTf>se6h0A2C~svB$-2$e7b*w4N90pjbe-Pc^)J%gtD%A8i)MBPxxUms-krNr$-3l%&fQe2OOh^%2FzYPzUInDTz
$xtGcpA2s2#0m&2DLubLmb{3D=3aT93n{5AX+h9J_Tjfv-5h*yK?TpMWRmYDv7G=rc*W}BFa{2A16HlKVtKxQC4xzhfvs;SDD3efp)!`mQ<lO9$ktN-w$PwQ8bI)g5B^oVF_+_-iM}s<)@zr}pCmOs?Pr)q7;f2q
f5Lis1Uqji5upBhou`d-vMlX64pyT5tFfOzMe!)`K)}1Cn&pZlu}K>$?3DLYZA+^t4&4^O&Jc5M=IFYO!7|3`7v{%CnV)ZQnA3TX=3H3yy-~`jrh4`YgLJ?c`@d7*XL{e@EhSKEtXN$~x|sXtgJzHf*_gK5!A^2{
KOd*~Eel(*Z=DOj<Z1!-;KOMMjnO}(nF3VzW^by@fu-ly?#y5-Cx>J#EOxTDrnojSlC7Tl1Vom!p-gb!+apR3)7Dkv6yw<y0!A2asCf+y!KL1z01J_GMivFJxWW_oAG_iVOmRP2aJ_ZjYLEZxh5k66s$yHrt)uNj
Xne&{pckK|m<T-Q)#E^yj7Bp<;5qPL7@e;rMdp$L+vOoBEUGEt`}dh(N^+bx0HlJ+VRHvjXQ(Wv2o>=E4k#&|H!pqaeOwQ+WvT!#14vLBMj|c`?ZAJstQKm}$MO{lgxc8)n}g3G%+I_5!a&URC~lGgXgOS_>gz6w
OP({APVuQ^z0WjzhDVFdUHF&5y87@Of=UEE@Fhh98{<w#bUPHXHDUGsdG25>BeAu_`3S_>OcMe|e>@n&a`Cw5d79`yNgl*rss7S<s=qS1Y*fgx&}n)$96*Y07!1hRv)VvsHvB}Fg3F-oVUR~vdPrthMhy047Gp`|
qRm^^GL3?jM%nS~c5TmCkB&z)SoP^i+_YPui3{U9=tM18yL92-3ivzou@gG>QwSo=)P7d?Syc?izkG!Axg(INM>7j_au(|G_qaD;i0G_RQN(yjfN>I2pY%=YF8+V0aoo$3KU9NEXE+h_pjHp~87>AG72kuRf~3cO
){&~;@U-SZg)$0El4Uv+!SM306+_r;3Bm*!m}r~aV9?dOy@VYun2vi=I1M`EQ(9B+x@$##4X*zqlkJ*n735(ZQ`R9#>B;%7Ve$lcb4F$Mv5XktB%Gw!j5YOW<$z0X{ZYF9D3!G@weFaV`R*^bpDl-QLm*}R<+B^0
Q#J$sR~|NKL!5IL@X~mtfC>M0BmrbVlAQC`OmlxNdG{BrusZr4sFuc#9#Z_~x>B6|EM2gNcZYm9-FN7C&*Y?R*DweTRUY4N!i>98sMG3gSIUx%Q-rQhw>f7Zd|$qov$!q+Buh33(%g`If+r&UBLKyLk29A~Vp0{V
<m(ol8FHy0NbJo7MQ&FaDJdnxNtRRGd^-=fY@Cr>%3PRlD+JU=gM}R`hc~=6%2kUz?j=GM%X-R+)kW+Knz=~}mIounTL1l`H&O5Y-L$Nxre}w{8!gq?nUz^nP-sd+GQDvmHVsK?K$p1q0^n`i+Y3)A8p+f~2T~3I
D`7T<=@rNEtr^dF13(}+AtH0)UW&1d?2Om4T-fJhvqSDsYQgRQB8bE!n(#2MadhR><fhaoiWclQDN!Wz?s>?Lv9eNJ?3WnC+aJ>B4{f$gG%FlbMrz3>=4+HxA&!N{u;7W$l;9KCxKTCBvK>dj(uQv4R77ZSTW#RJ
^Id|9>yxGd3r0cfk&?}VF*pggL31cKUR^7Pq%uu~e%(lB9ivAstn&)z$*|D=JGz**V(@NMTc;^5XZ{e#foEBI87Dn)xrHCz$5=~8dkqd>P4bo)l?;Y_RW&xc*;?w!EqEoVRPLL9)Pz!aK-6KP-(;B}syo4Zq4>8!
aT5#LiZXW%RfM?W94E!f{|Z?Z-qP=;a-C?|#gde0f<?3TQSrauKo$blAU0MJt=_W8XU2r64y<C2AIv0ebBxka%{ybmBzC*RTP1$JWM{T7CZ+}KAZQse?6{{9Z!z8{9;^NejFg8s%F{<@+ts9IZ`w^=o#7V$IFcC!
pQUaIdxB7)#&dQ3yR#1U%>Dh-Y&#2jw3?#)SZwSUX*QBsi*W26M_DA4OwdOI7Q>U5q_Tve2p={8)5Ai^VWOY)AQbYJEnbI}4ZGPK+i*`AXe)m~1D2dxl((wgSczN<+>>;CuqtXnI1p91UTO7-HbdIm<*0Yen9&s4
NW?}Q^9K*OMuDqHdeN;Zco-U)05GAqe%fs5p_hqJfQG5dI5JE}+9Kdb{+w%Af-k;NATQ|97%O~QBebhLFZ|_85+h%z>;U)*_4MO44pZdy5<Hc_WzE*d07=B4(u}rl>=+(}i4=x`!d}<S@wxxnsjpi1_mw(-s~?i$
=Oe_gajv1x@TK3ZZ9~9G1ti_e8kunrjeIUj&e+6Bc`kQ?xzasII=RSq*cO%eJ(@GOZ%TTl&B&#;aP*^V|ETTblrn;H>u;-@9;_B!#&Fvzns&auzG`+Whsf`2g6{0>p?`S8u~ruj^<oo(jvy~)wMuw|L-#(J5ZvKx
xJggfx<hgfBV^_ot$K>4$1&K4%L3(KmMea_@A7BjT7VB4??s=>Fk?VoB~s}Eb7zd<6Z{G>*CSxhfxnWn8ySXog6A~iIM5gn)~ETLU#7EF$~Xen;6h^o^}P@fm!K#k)RL#Vzyq)E&>4(?p=W)a$$ydxf&z5C#QkWY
+kdU5y#hch{xL1pf1tO>rBjMNYRI+CFp-fNhDgtj`*$Ln_TL^epqD&g27TOC4vr9GWT0c4f-5Hi?g%?WYCjjs(r!PkjXYIs{)(w`JFZy}RI27lP>~;eBK-2cj?C|(4CF82Y9wlUw1j=+TE;p^o$4gPv;vVh>Ka%A
oo3CgyDB`p&ak}1+G{keYP?u@dXJNVpGu4j#onj@Q~N8r6w_80J4#tNj#q?47#k2tLLwt#(TOg(s3MgfJk$2Din_bgFY%s$IjhCF4J2eJq?w{EQtO>ov7vo%@Hc`Zcu@;`*vB#Mh~;Xm<Gk@1{lp1h&2VHod0yop
szw>`%D)+cG5rV8%OQ{P?9{^~Xrc;)tva_l0ys*9H){w71dNkfu7;`S>hs@@pxPNY5oC^QrIKmmg$Sd3xu}qnx2K4_%pm%20}GhmZ_KCS;D+t`1aZsVT~4qEm68pH{9Tc+DQb)sP3tY~>$@1lWR@!$`#ogZ!d;C=
3Fzm2NY^3ydkKkid_R7*(-SmrLnn%{a^2n%A{5KZKEidfn|p6{Qb;E06$`CB!+u;n=wY)Ec&c}fB0%`vol?Z8VgvPUX2daiKXEx*bl0t8bnl196rDhvzNr<$xVLie(clrq6;5ZSQA{I+f3&j_k&gVS-m>X_4dnK+
GbkRZj*539e5nO?e#sshGe2aIC=R|_;Xe(1P6ti2XBjgmV%8|gvu|i$Id{iGBE`8~jVV-}$(tCLK_s8<{tsNnOCJo%SOxv6asJZ<X;DQ+8d_eEZSS*ST*4V%yWx_x=7)sdzf1e%t$jL(g?$UQb`j2=&z*cA%K3Ct
oA3ffdsl<~yM<mP2^dm!batwb(9Ds>g>W`OQ#?YlPAVUPlkIBAG}h|$#RD6@YDiEp^T!lLTy#LtR;@L2!C`qCoc@78T@3dAxP#jEJY^zHmX5IW+pun3-8j`yYlG=%c=`L#loQlA3I^i>)@S!4gj+f-6qkX>$^%_s
fjoci{uLD*vwoqTRiwfTYM1-JE4K6jJHQF@3s!F5)q!jM;lE*JwwanF?IKvV^qfD`<Wnvq&08g58;@gtz$!HU>+xPIVHEh7wm~z@t1W)=N*yM$et&=6(X?OwdT-=oh6oi9+NkzFBM#m5a~x9|4OH+#BDJ+Np;@fE
^ykVUXd`y?o?LW6Md)8@a&{J>x6-cn&XHP-e!$0yKCEgRM+8(5n6S~8X5O_mbW!}$uloH8%A*uUf@Vz~X5n=t%l5g-*qwCO)QG7EC<dGv<`6=LwZQ=ICU{Rg4g}NW{lZA50Rieq-IL9;r*C0OyZCV!!YZ;AK97nF
(3T#2p}xs^X?QaZ%1y7(fZcHLv+Xb0H+)3*2*9gvHefMZ9}K60;1SB>@87zCo$7iTB-QzT!e5;`*o7X7PxX`3=?XH0Wk|-<$i;*Jc!6mA7n_lItQ&ey)H+?8P~an1%0uz+dS8`c5+>`4is2{{Z|HeuY`&%qAV%wU
k2Nf(rA+ExiluvK8`~Em-4s+LgzF}V<SlJg3(JlZO3cz-8~XG~;Ysr+whVvLfkyVs%1<jpSBv~_t!(km2~=&~qb@&Uh#Vb}!oBi`h^HoM`Dy5-w{b9A8Ot({<>#rb?5tcIN!Z$fu5M)rESd}1$K=Ph(qgn#;x<ry
Jvyp0^H{iSNN_e2&uJ1-^s=i+DN7F!tOC*Te*HtT-$jBjCbC)JZ*Y(YZ1%OZk5l`KVf^~%CC|dL)MBAxLYyr+VuGH(#!77LZ){^b7>0~~=yPK3QZ3;3fLV#Qqr%f9KisOK=2UeD>R?O=7`XOB%Hs&Jp2T!v0^5!d
ZX0%Y)N5c#D0E20>4te!u>r3UA?;M;hFa%2x;k-`33|ef5XQ66&@pQc$ytNAV$<vV9J^UM={v2&j4?IZ0o}P|V-63k)6MyDQs`|Hjm&f((RT1eVgVEBM_v4RA|MBT)a?FVQ$i!m`yHp(BgrH~*c7v-$?(TqpEplQ
|FR7l63=!e-iQZ@f7(z?P2_7PPd>{J!zN66QA~D^Wg)eHj?&0<1h<60YPMsKKS%lG*eM4v7EagfGmapgeQYa@sg?0=U4TvZAiKKU@coT5v09BVzZQOX=jdnD6`hZ^`eq=K-i#Tryv3H5!9{kvps@n?+#^FRnWqpJ
0q<)KO*61NDr@LtNk>k|f}=~v_^(}2V{^zvKCeWi+-E}4h-azGjH;jU6OCA<0u5R03h}3WKxxeA6+Q!OO)sp5)IJH{F@Ht)jh~&{1JF~0b3t^iED|W|^ppagiV$RTAPp=FTIB+6fw!O{5kN8Ore=P*9_G#WMNbGK
L)j(#YjhWA-De_gn{pr}3#>-|gYOuR3uxGO`-}^<VGh)u)O{Z!<3wlsd$f1Bd4CP;W>0Pi8;dv#BGQ}XRC+nFw2>p(^ZI|rUJ)Mv5x>{)=?3&S;R4brXRqbsa#>=HO8TD4wr-9<wAn^_!)4(@%%;14`PkNfj>$kG
QuT$#q5LxII%<+*b}hTe&og6he9&rn0%FAxD8=oGPt%}yuS(BScm`h^7nJ{hochOA)ob}o3;K<K?6-<IYcsQJe8w4_75S2<C1NC&4@5CX{uCL))0ZgiT#VKEz9ayD_<jRndlnOS3A8ysUavMd4W8aCWijp8%3s~j
Jrn~|+!%4{^!kS8{V!i{f6B)*FXdj<D-(Hzf-5}3+y1--Ms!AYeF3qWIe4IbaVPW+-;OmHl?br`LFn9IC3=iKUI#N&@(5Aa)<mvE#{DjN{Xf{H6Gdy)$u0lI*)GO$-ba-cfjCumFc#kT_5;<>!|;5uONW1kpU>U$
sENwfeE}jGloZS##Oba|$dq=_UZ<hg-*PitR1A72qwH@loO6mQoSc*##4msYG0@pqM&j(|KXU@I6NVSLW<r4EoGb2<#07?Nh^M#DHZO{R=d}xk_=1ezWg37ic`$nuoid<PS8aru#TU}n$)KLgeT~)-%3O8)NpTV5
D^!rYC_v()d{M1NKNJT~t1V$*(V?1F=>4THrR|MJoO=p4-lZVc6>OcDG3m#{_mV)KhNUd!G|I`=cm!F6SM2i}VRC5A2FZ+1OlPl+q_wuw&#ncvQHNl&53W%qV-U=p0mZM1(WhC0d@r07tk*pSJ^69P%!kF5L$8b9
4qG(NV_z`h`<xB4v9>;;hmJ4@GAbg%!C!^Yg>}qIfVc{9*%7>};|FX3I_q1ehNr*&OQx1P*+7_@v}W8k1-pq6$hM+hiYbtaia(2Qp<Uz$qA=;khi$1qU@(83mMIgf92@g4pk#bd|BUBNCAXCVoO+)~np4hI2sb$1
x$g41-Xd33rr~EnCHmD63R_yd{glwk1eAuw6oySVWx9k0vK@<0zowFFukv9;&AKX(gD3!Dk0mIFXHcRqo39c|x5RYfz<?*%H>}SYQ!^Bfn7gCzYbPn?BJ1snyC2>(fxGI78cavsl=)N#^geGNpkO1IQI7a)Pl!%H
S_v4`dgD^ng;cH95rbpiKZ_KW9+vSEO7<eb9P|sqx_}o~L9%AUl_-5|3<G+w#4+HylODG~=)_=0$3wxW#Ma90=*^z`#dD?DL9=G4{>W8eR~g>U>-A&WG^cI+SXS|7sx~bMG_N#6k=Tj!LPXVk(gM!TIJIOIftL+!
zR0JOr+?0#0M0Y4QfJ-35qEs6H*}y*12k0H_|1vD+9S3S<}dEBHf4?BovAb;2N4osLYI9EC*DG;(YDDgL9V3`Dx_0uST~UqIDB(FZ}#5>&%v0N{IKE(%Cu-81yah0P8sqiTQTUNBIhE40XzQ3Xg;S)^=PSWr%uCX
iBEUA=-+-0(C0oGn^qN`(r<M)x-+5z{IF8tyf&X$HU%?g34m9PRKN|<?){04pbR2R20jRpqcG|Vj}JV;E(Q|6_@oGis>b|lsTsRzob?$a>Ujt%^g4u?IE^{xY9g|*9MIF<srFQ<D;y7NkdN)<+0b4Fgmfuw@NY2z
NK;HAwMu8{?aol9Gf&wBFda!grSq22!@}7C*Z@Gob#J!f=z<#`OX`HbbzuPI>=w#P)5W12&h0bGa9p-8NU=f3{QK$zK;+Zu6NI^(Jf&IhLQz)QfT!;v0%@=O`tl8lBj=1W)(L7aN&DwrOMa(*Le5VETf`Yrk?wtQ
bnO1Mjc-xSZ8O6QV0Mk3iRpsco%pQ&76@00>OEF<Fz9`HGZ!KxC9v%yhBT_J>b=-`sHSr3g7Qtmr2W%uLq+Mg;;aQ@7TWb^2X7$oZ;7h!j_XOWNNqa_TYUzrk)gaq6aSShoeg*cMo&{Od;{?YoSzn)F&sks!Nq;t
CeT2Tzbh|1!j3}|liZ{;W|odc!dcPhC)ga-hO_*-Z+~KK5Zg1eXS&f*&qG`*K@RF2Z|7~XP`IwBs+cS<LpBP)-L5vB{5Em1^KmmN*{t>G{M|_-SgrL}%VVY%86&ErBn(cU+}Nw~PtU$c2*OhPbjHW+CSE@!-ydZU
asOLqj`g;j`o<tTXb{{V6<M3Ja@d0+c!0E*=RY2OK9v#ERWhDAfej|L7NBG?&3F9nl5X#b4FH33suZwfg3>LaMW1YavQp{s28_2}Ia?VO=9u47k;t!2vA0GirpVkbWP(^T&pS#xAr=QpFi6l{)s-rcr9^G?bHmp8
cGWYw<A3wtzf6I4FJS3~V_NPPl7ajNuow9dnPDB$ppJxi&~u#R9k!z*JkufrodfXpcs9X1<LqKj-VTlq`MJKW&3oPC+m7EElnj~<R?Y#0;~1VsHH1qQEPl@D(sIBJ>B&P0ez8l;EN2~!FefDWm3BG}J$n%&KKxZ?
bbv^J-joQM?XglH4sfb>>+t|*7;FxG2D_t4n7hqATs=1K?=j@YWL}%@a5Aby<#6H_L^zMSbk9M>$*URVyF!?%r9s}I+1?O)$?<4LrU}73pOwG;$Rm&7NWt=(pF`s$m}o`5G3;v3+HH88<T!yjeIZqpC3uopcc6KA
oxd&Dt!LYSm5Sx*YRPd3R*7Jx6Sl8nH?p}oMZ9+I9}k_%H8<SvoKy%ruETn=f*tQChO^(>d7EQ5#)hK#ND}Ir)Vt>8hpPlc8lD;v$6_VN-skMr3DPEM5RO{~@`&eH1>OH!Rf-N_=Hzs;r+0;<OADxl7F7_?@@Ntp
p8>(8UtQ&zzhSVt#ivtz7@+<uFG5@WIy3Tfrn)n#;Fv@XAdq{%ip+K+cMFD<Le8&99`d6JU&Cui<R6W10#Pf&n`_;+$~o3;w41VncxI7M0Y(tt;pW^+C{^uG!>s#3`aa*r?9A<CMl{(cNtn5e!+xDWVRc3n8HFoP
bAnxx=%Se}C4=;1u2&Z+H>uazX5g!wGc#+sWESsX3IriNLV(iiUZ(>0L5<Uz^I{meyUI%D#UQ65VQI&|*-$VN*xtfWVtf{9r@q~R;?4M_t_!af(?DBih1g$5PG*B^Z8`FVsA6@EP`aKr)Vjjm%HYx#Z$1&8>sAMW
?^d9BkE`z{qc~jZBCw+i5)0V3{b+_Xlwc=qvsP-N6sG16&7BZdOaYhW<fyt;jS@wF%;WYABM5JsQCK&v+sjiZYrso_BsNJwktQ0P;w~9Y5B2B0Y(ymH5RIRDHL8}Gk0o2P7nmjdx^B4Sy`hYL`dsmrsyFsvjUr4L
y0|*KEoJaU&rE`2p<LrSAyv~VuEe%3T)X;#FzQ@M5+=$6*w&m>X;W{VelqrlQ>nctJn(AhO0n@?XjU&nISN-?rK(qk&P{y_GGzeR1FHTEyut7DahFM-{8|ed3hSR~?f|PNvjuT$j~MAZSjymA>Z<N9WL7`)PO!qg
O@9ApY0!ni25w%@Nx~qt6kg{e?}A~$1HX&u0@^;f*^zppU4HbzBR@j?VMXeDZiF`*Emf^?3LSon^BObe+)~w?CO`v{vCOP(AeR4D2V^bb?dex8F>56>;#{qx5!)z;F+~UuyrNGHO>i1|MKD6(6~FHODt3<yqk=A<
reGxWli~cfU0)Hf0029POD^-;!2lq-JYwxTmhYC=uKh^Rwa~fcSco9U<H)80%+&3Ya~U{m-Npsok3gN|9}=*J?x!lQbAG5MaMTS1T;~n*707fV8x|w(2ej=Y=rQh=;&sH*SLrZ&wUY=bop|tG;}b*XF3T!|=!iLk
(Ru;yqLA(X<r`_Gfqg10-0NtCTDXrp8~6!GXjHSG?|EqSO;I{0E(JzCxPqQXxAS}Ope??rBx#W)Nw5iv3>HRI9NzCZmT0B31n%A0K7+rig^RUT4j0K1Gg~4loQkF^kc^p1bj&uj1_5j5->`12*8NZDO7tD8Ze*3R
BoRQnIj9P?7dXUdcv|AL>7vwr;K|L&GR$g@YErQ&6Q|%*P&1`N*mTtQ!T?G!!tyz{mdBR<W)jYpDpmcg^SbY95G$%;Fqhx>UnDG9_hTZg1YP*oK-#BGbQ9gT3GM{{=i_?#6i79FqgXXwzC@5fd;%UEXf#aL>!@l1
7-Nfw|CYL{c~gTF&#o8;ZuM-nlk@TC!9Z*-aYLxJA6v)5A*mp-v&c6D+c*!BzYB%n?#F3cd-}%o*YC@nxA4O~$Zer8^$Ab7P6B=+T(oh8;!z|HALBG4hyS8=5;i81hmdy#eJ`CRzmu6LcyggVAV*|!LIf=FgdIS0
t%6w%V$j=^QqdYGXZC8pv9M-l)bjPR&TwJv&%7e8LES#LNbnxL(StY!L#RxPdtzXU?3=P&xWQ%9>L&SuuA)ch=(}DHZb^?kGh{lFv?!IAWKDVC5L)XGGJp<Mvg;~sR`$fZ1x?YC@I1IT1ke+HYN0ALyl7FCI&0&j
r#72yuoZ~^scj8V26iUY8xX$}ZN*JP9hp5OoWM9QaNEevXw4kWem)edYk0S*-``a^ePaWx>K<K`-aG{sa5N!-*b51QR>#OrtH7o4&{C$^_nOJYzj_icn96hQoQg((6C=7i7R=>&8!qz-C?L$hc;-&?`49uOkDb&8
@_S1;Qtr(?yF|*wKnMRQZlmgzaQrH+Qb)U$eO?{=bD)Nr+6g}G<5zXEu!irvCB_~ik^@dN1K4r*+lR6VoZHG0D&S->=Ufk`ch_zp!YP2|?#sUNXGCtW81%Re;CkTQQ1BVf%a~HgZY)I(g2{GbKG{uk8?Uck<4l<z
A`8Jms+VCc`ZVQZHi?%#D;+wEma$i!eAQ-h%2NAb*xoOBUTH3e5QD+P&_vi?JF-TD<EvX+cVYR|Wr-omyeih@bLx-u1|ioVhM{W;#G?m_Y@mINOliyNzV0HsqVAaz%DK5@JCH&4+v0FbSGC7)Lj&Ih{FMr3?GHq3
EvpMM3ejV?oERMt6{WWR+na|*30jP5F5rGfjC2juAzQi+J}KdYa%>7=T%pZh1CK4#^*E#Z)7d|0E;uZ^=QcS~X7vB}2uUsQlOgBzq|v5HhjA4m0bat&-wp@Q3YRp|X4?~BBt)iAbEJl!%DczrAWBJE+-<!O@<AFf
Bc4s%TtV2n<3h`0{j?uu_+V8HRyv@Uh5UpD*lWSyx(cg7Ca<L5n4K(BXRdij&PW)4iE0Zb%mN-Q&tPpUvmJpDl37Q5`ItIm$~-D6`@4moVir$9DI>gBM?53pYRx~DH<wb6MkK9#5D+B>?30I$T#LIW0qZlw?hUvm
^?*x?4BfIePO>|wvWv8XbHG?qdsfar_5z(@s*5B;hOCj!`jN05%W+;X5PfA+nd)xrNCN8}Fy;9*{-K4cmE@4-eBJjWj|Dnn>ZD7IJjl!Qr5^CJW5b(fGCM%GV8nLbh_uCQ%E>PCmVS!)NS5oe9O7(W9U?d*OiYYK
_!9F>9K*H>HJyV0*@gdu+tbzylg+pHT{I9NRZJm@`+31Q=b!MXX=5iUBsFQdTcQ6;##KHm!4TbYl4Vo|bAYa_?`r;hlA*<G80MKWyHtf5!Jt@|&ngA#tF%IgwSGj?=q9^QOQuW^=G@HM(m9vVO9O$2n~X9#YTvR7
7<ZY-?x-Xolw~)f?t=cM%9O7$4Ako{=F-XwFni*w1Es=?v_Jd2;vPKw-n7&a`x<KA414tUQ&``|oL65aDsT_3()c-TAVEu*u@@KyjIo%yGh*<KSuTr*#CMuHpv-U^0i<k+MLtv*^(%m-O?N*&+6GQO;c-lOteDTK
jk!6rpp`hBN2)OBicg@Gwt9`>G=HMO_nA6lQ#xL@`rsJ7og-VGcQbnpv!K&p5%HnR>T@k?OPvgKSyy(f;s^paxy2VjQ1#kP)Rt(qxHO&+R8KGp5r-?jD~KVrII>>->xYq%T`b1yc~bK72cB{H?=cKxIfL4O?)x4w
8C;(?W-KnW%qToeMbn2r#DKU`v{IPr#kLigM?ax|@)XshJ<G!vQ@Kl*8=GmoJbujjexKWM)Z1n-yr!@)+MGfb5BRQq+nEO~@X0++zpz!fLgWR+3r4Y7<+4JqF+hyHfGR^+i7Zw*xqvprf(aZcbooTTA1U!|U}%Ff
xxcCGeur{nuv$v-MkgVYv02qT*yS?^52?%g49-C)<jh+}=ZUPXSUP*GjQP)95l13n{9u4Ml?uf0fKj(nJk{d&Y&(K%siCUoXSo%Vy&bZAmfGGF@;=1?w+FpbX7c9wO=`)yWMv(U{&)E%34Gd!F`scsNh2)>>{aZ-
sy3L2$>abBU$W}y8;q&*^^tmyAMtPp$&ykT<u}iES%QI&r#=y@)<6ukNme!Z7tWXop{@uWGrGZ1DyhH@1#dh5JRF9T+S|)xNPT*@l(=%_7R$B4{*x61*ZYXLlEF~Vi%u(@Nl2*C==x8I?UMl;4Phi%@KH?mp@d&7
DrOQ%EMCL(J_&VZGlH=M#ezh*1sH!M#AvZn&Mn7>?^o?OkxASt(=>Pw524_&&nHFde-$_C3^h*&zN>d%f|J_|*ylIRqN+CLny^<1^Z=4A^NBDhT;_ylt&9QO@k)BRo!1IhzZ$NA>^zG1=pY;_{zZIO3ueNXD(Kza
(&<mjEqR+=3eVHS)2J&^st`Iaoa*raVA-|BaGQj7{I*C{e=**BAIq}Tba3$zOFVW}w?)7kh*uq>nC&C-CR1Dcrk%0?`Mxsgi5l3XpwC!jF1U^LZ=5U0Y6i3_ZehHFQVaPZK=CTW>O9`zIx^PrZhJZo=G{0Z!K7nM
k0A{>&dgVvNHXP7Lm@e3qFZ}9I?7XEw7`MSEt~<;SGNeQl7=1V50iCu^?WGGP5`a8X2%D@HVocCKA?H9LBba`j4EbG?PP@VocNj}y3nS~Gif4p$`OE5W#5|5AbVclo+R?5`n|JY=|(9L;Q+;H5}vHjlE7wB>$1g$
D5@nT;g~$6EXf37V2cYal1V=4p~53E8quJr{nQsjmNt5@y}}tU*GbXtE7_NAb1bbQvTkc}oUYI#lJ!rokxsrxxIBlmBbX-SoGOf!)<Js8BeNYsC;t_Ip#bA+)s>S&`8qu+T29~4Imiu~mFf@L%^;0c_8EpfPAd?Y
SIYZ~+bHqD9RY>E+p*1n@C7#bGDh@FLf3TPRJ8}#aS7y#sBxb#!|XadoQ|V0sSnLe+%lN_t(M?h;8J>11Xsga$K^;K7p&CT2wcg8;<Yilk*c;Sn+Cym{zYi?ljtugS%Z+fr5XXFDC_I!XXpO*R|ucn13W<(EZHF?
Xg}y=z;K$pPF|x3!vNs)dC@UY42D)~b@iOEh?u#~Ei-5B7Z9qdHC*y~l{R3k0Wy_Q^r$#=kLgmWSkY5&mWFEq(h-(=Jn$&fDj^bVLy815lHxyGjA!l&*cyBp>TltE62=NH0KfdI-vB%Q>RsNze3K58Awtd{jABMx
pzH!nED87OEY05%Wyv$~mwcG!YW(kB5~s*&92H(9Qyjw>fETP(EwEZO=GgUU9`ldded$o&%#t|!7V=lSh8b*VpBV4CwE1&rqE@)Cj3OhN26#NIll2qC)ZQY!&ZY5I9H(N{V|b5Vv(f)Fd@{od`~};X3)~u44|{pr
0W}5~j9MsF8&KA4_p{Wty@PC5jN5~?wl9YRasSp+(N6$6uTK$J=5l680-`OI-y*!#U@Kb~*n9MEpTrV^+uE3i*$<*R>)D;B*z;uxls_1Kt|ktspM_xNQtw1E6zS${#4-+g`u2qm#pon}gaBowx?E!J9#m0Z=IJNE
%dn6ahqxF#qQu9?9RY-_<Y~msaZ#ys-(1GogV}aET(t%kde@>3Tc+`w?%077voLlcgQ~1U;4V?zy)jnitwhk3uxZ7Ubn|9=5gBaxYtD@dYO|QXndZ;6PmhyLZs2UVjN68p+Jlgqs}<q=H*gk&a+0+#er^DUwejHI
kPIshsXs59F*ut&nLU${HBn6hs*#}Jt>6+J;T*|HTa!tRPsiL8<XT{sCdo2iC|1PLH`HR>jD@0lhLac>B|jfFB541Tt%3e_YG#ihKlSTOj+iN+V0&Y5V8YHa3z=xf%2~R=Otp6RR&Kwv6K!za6Dyy}^ZSuIZK?)N
ohbW*v3snkxoS1nsz1iqBtrhwGxiM-rYJ@QUXWSQIQ?fAkR4f!1#48S$EG2Hp-cspcfKvZ1RKY|Bllc3Zlh(I$z>{ejGQ0~^m=Gs!1>&_Vi@bFarZ}o6L-`L$l5^Fr8HWcNH-F^%(+8}5UY3BCcp%xDkn?@E`3*7
<x;ZWfM#1ldn^he2>T+?F&-GOE4{*wpIE>)$E%K0<KWc&A1Q7axcMP}X|hb*q?W1zW-2>cwF)v!dX1e=lL|FNim{(8lxM~^m`U=aS<LT~FD}lyIZhi{pwGXlgcZLZLSJ^qrtVf5-jBEIqInW>@4hFP5a(-SN2R7x
&g~qXF{R~RwAoG4xHlF;y<tXlL<J~AtNJ8bf4fvnQl!nF$xRI>>bt_wd{fgtprdRNSUEd`cw6DNTS0I8Hun}}a2W|a&E6q+a7fMFKle3kXohU+0hlx3CUs6MYB7XU3Ebxfeq2M9aPl8H??7gye6H%sSb*hNo^rkQ
f&&!#CMh<&+Ad!HWCz?`%lQgT>Sk){4lzanR%6qdtNs<qu@M#A12x~0>Y+zBXh<+&)PWwV*l#7g&JGENA&qZ=uC#wz&~99XMYL#dASkNRiMEqWyDH&N&XZ7nG(=1baQNdvxlYMP=zERm#f~4f*9M4KRLC-rq{1Gy
qos@&)k_iULb42=61>(oKUMmJHX5#x#;@+0WsaUE5e$X8&ie2|zN<<?1cXqMj7no)85B-~nW6ZkcA>`1adC45y4!KPxf}$;Vq;7Ay?{PToiZN%z!6;^rk9&b){nE~&uA6|(8KK}KAaIhp&V>fGCr2=fq9tZSqruS
Ie?qk7BDLy1fP_WAO3YnE3d(8FEuf!H?t@ZA@T+<>QRquXprDCf7*iVRZ`-(x1B|C$jYJ^JA#Xty4=9bCOeq2{xr66E5F0PfS&bHPg>Q2YSevPz(pz$Oov(#!Y83LkSMktSz>>hw600Q$+`GAFEx290DIY*^Xe=n
Zv;h!pO(+Kt{knIw)Q+CvVjG1-W6<m7LmWiE<poCTP|>R#Z4<ivd7ddLf_c}45L#;zBH^$TIP~8|92T>O+8FK>u=f#dxk0r`~Bst`wra0nAJnQ+%Mr+*tYzR`sX}Gn_3E0A3M3~(|pmjXAQKirMT0#h&H~*a$!jP
mB_$hb;6y<#dA{A^My<46EzbU##6`RljdPTYRiprvm6Mv5DEGvz#+<fTSmfP?gBrDSw8V$6~JrK9Y3oL_smQs3`*Fg0_c}#23trc0(?ckTB`J_PVnZP*gNCRMyanhoPs`JuIa8bz5ePi97ZRPU2{J6!Ock>aW#r*
gLYUPf*8We@6Tsx1qWfx<cs$v^du3mtVJfM@$jrTZkk}xtHUO^2B=1meQwEiWW2r3-gTHOf*6!<&IHcrQc+)QnDY_dAhc;2l*0*?{t*-?1-p@rNWvcwLf?Fx_Km)nf&XQ70Hh{3bu)tdv9uZp0^+)YgRpnxBvJH9
{fIoRq}6y3-*0)}h8asp!lNOVZjZUpRf4ZPyc)HDMa{9ZUYXWz56Tdb6>0P}FUk8?r+`%GNYEKO^YQYxd;M^`04aDuz%%PyUaGz%3>q5^E-M(X^?DYH=NJZ9Q92Qfh6;iEhNQ{Qw9wg_6GCOh=RtpqRU0G5Gb%2i
zjA1{A7MWK4S4=QmwZL<!$KtwGz~vso@m0~w^7d2W6-FdQG39XoZx+y-2=|(Ok(7R1>8pJ7rlHWaoG+yl?#y}a3b87cVZTo+e`Cb)D?DFT+O%{l`&mjZ=lGgHx`Z+?j^_EX$F%DGY>n|N$CXvPC&BdwPq|vzh^X`
we32u^U_E5CUC2?it^y--$7pcz2KDvEuXEs!Dz)UCP%DlG}Gx{s~Z|Bj!vs0uyE&H?Gxn(FhzCxXOb-=kiO{m-zxKJ_`ak?KT`y|C)?1YuB<O#$Q98Fa_)X(f6)-x`MaU8ndbJy9nQ!$&eUsWrqC)i@ZjWI6IuxE
TC!m?96>4J*Eu6|N^$0pPYS-OEoayhx;ExVoRN~uc#YXl9%^mnWFFY(C_zRE5rJo3m;&C!W{8LZhy1gYD;l28|EQijTQ*)-MlR?h)Pu_(n{EX8iq_Q%CAY=U!-@_F6-0M7i`etlxBampM+I@+x|(hFtBvk*`wdF*
J@_Z}!qkPnzSA<)q~xU=wA&Ps-e@^63CG`iv$hy3IGJE7@c2fWjGupP)vC<Fj)B~KZI@3t*X>l?|4G&-4BVQv-GrpD(hc^8K7<!wa;%lX;Cs_Z>lbsLyw>MkC$gfk&!0)uKB<aPdd@$scJ^dYo!py@8QC|=1nv~#
;i~~jjyVc6m!3|8a&Qfhws<2ilO|OUCOjv&5jgQ%-W8_esvf^p?iEGWXC?;Y0MVKhRi(&BFi90MH-Z54anb&5#br*M`mjH^Fx)H5uyw`*TmMxHa~Bx}MJfndJ<v{E`uY^Sn`ds)WkzOqTBtuAhW*efTvblWZG;VQ
d_a6YX;?WJ=}3%JO$y=E3#UL{DLb<e2@}i7RP0{TdDqMAE$}mN5oi-`q2~<$p*47n4@Vow`;)PVf5Rsh*G6US!#TF$L9m((#t(mxRYn-4P?DBvkO1;Il`qE0%F{=gBb?fye$Uquw^gj^8~e9=FaD+9FI}rr|E@~J
mW*tqk5RNsr<~skPzae@<DryXfUj6k<g4TErx`bODbM&e1=--dBV-?`9*0kDF46_mV3p$wZm3`Uz1cSs)>Kz50R~9ubM^;we%7_gvExEP-%Yp=4OUpO;wT)H9XE=KlSW!ta$-`ltc&L)2#W(hX-81e|M?hTivDPH
#tyf5G^`BT@;w8%Ax`+XQN_O73>2%>QZqHI>17Z@Slsa><Y){Or{)11x}E;wL*`Wrb`eMC*(1n$Ax8w``j%8}ffsI594k4QP+jmQC%o<FY!hN<ulzTjKgJ}Tx1sO`7d1=?7%03`Xw7vv+<N^8AE@`)+7TOg<TEJ#
!l(;+&ei|C3B;=grn>mudY>rH8h=+LWWg{YmjEWqABTnZ*bj_K9sOZ>gbm9s_DPaMZB$0N@Pe2>Hls8Mv4LH{yT*T+;xwPaFXHN4JZhvn55`YzG{Q{ITXZ{YFVjM>$Ie`D;NE5XU>#~0!mml*+g1WC?mBssl=N}o
Pv-h<x&7tf&VWI0ip4lt#(jj+*J?^2(^WXdg6l;)Ip2^zWPpDfhA`INRw7`Op+E7UnTs-r)<^n(Z|$pWa?n0#+W5$V6Wms3wTQxI;8-*Ac`+Oy_2+jY0JMhH%ZGvI8y2$_)#3t$ihEsR+sK}qpq_dK?vZ}-3Yrls
mg;baV@DqQfqkopzfda^>78S<VlI$cF$vh#6JYV$WN0ERVgVU~E3slY{U&YX0T!q@*=&S+9^3g1F~nvgLd?20f#m;pCT$l_Dy|C^A*YdpCn<GO=b~NTTxah3hv?bXoq%+Piy%+fE@3Y_n5;f*hJ5vu0ylJTsdRjr
(I7au58+ldFqewqGDJ%oFEO~grH1rAy17S(2iLPft!IH-fEi(oN(qK*62d!ai{hkX@1}A>$Y-9b7KRswGz8x$lv-yI{9?Pv*y!J0ndUTJDtXF}@Gy>Mjcb%F7VcVA4K!&TRv?s%=I7@3?`~rHV(CDo(9LWwtv!S{
-n2D{^#`-2N-uygj1c6B>JY~L39xp~=YTjr${Y#|1o&*y&lXy_Y{}2(opRCKI?}p{+LKg))Uw`U8Ajkw;)s!Nl&S?%k(PA`@=SBf*XQnZD<AcIU;<<>j1Xi}G<NoY+Zp?WR^f$>SOV%a<n}R-QxgwGxV7k&o-r%(
TGVacBcyhV4ka<};&ppeIV^zr^25a7m9^Vv)}O$YliRlm$&ZJux#7!L1!mY2NfW(kmK};4G-gg)rBXw|ic*nC(Ym+|lj4S6GaQ=;&5+ZVJ|=B?X?nDmYIAddlFc4CVZ5DmVH2$_@$z&Sog}7m;pk(pmt_<FT<?5h
lM#U*x|d<KFUj;nd?`tBbEWAkg|-MD%K<VagShFR+#Yh~PsGEz*m?(`fLNh)CmIi8fOHq#@O$~;R2gz;`yLVk>}$3ez*gG!+D4_XKAC12_~ybYS~2!~*kwIB3YTY3DX1!D4ODqW1O}Dy*P|XDm}Zo9L=0WXj5sI$
q7%p*9x%ID<u_DFuy5yv^8~b*i2@>d*Gaw9XWW%lwx*g_(R~~dKp0$9z=|G3%A<UCm_@G%eP-yNP0r^8T?{51T5=#;%!j4s&|RtoyI7R;Kaylq6c(C5(Rduj`+PPn-7vf?!yK=MVOkDfzi*=e(%65cRn|CyB=g?e
N1ndH`*poo|Nh@XSAV8Q32B38wP5P<I#?aYAAg$~Kw^Mht0P|MjEP{j0@AjIJ7-*=ZC5T7WlpgU-r3gL=Su((Kg2)2Phvvu(`r$;>$XCxe6{VJa&-Q&(<Ng7n}`XSz;(TaC%^n9VzYtq6^Su8(Mu{u=QYloe>X8R
Q=L;aho9(`b$*oST`abhY7zyEM?6*9WLeaH^Ls|v9U=weLc~8pJ8Q9bX6*-cw+d?OoN}v{z!jo|^4RNaTwVIpeI}ombdIn6pL>qpHVH15CTSiIqF+;2cSMxKMbu7ml6$#?IA&?wfzd3y%*LbM5>|R2WuZH4T8?m8
FNg&;XI<UjGkCihgrBE1We6ud>Y*CJ3~sj1pp{0xQ#efU*!Y(>RMf<}Jk-(is(C(I!NWvpFaE%pEfixC#@@!Sq)apvtvN-@5z{k0JUpd=bces=Qb*QV0bnl+Fp)}+A}mYQcwD+51Zt!KSD7tH?!eYvx?L4?vSxT4
ioIPl?v#Lh9U}CL%a^~WJG%l4(Ti!QB9a+;Z7OSQu3a|&gf7z4F(e0B9$|5?K^DlYg!T=?nlcXxp0U7lPsY6p*vDY%FQ}vIMg<|Hz7ru%&z9@-E=~8<BkwVj3L0_fpV0B!AvMFhVtX3euz!_L689ooKTIbI$4jvR
LXQA5<r2G}flCI^CY!Umk#Es?66VG39~T6P2djYiJ%X7=CY4gM*vu;NAM=*&L8|P~U=ZUQkSbK-{c}M%)0aWLZ}pn4GmnHu?<KPt_Qwu&>g#e4UhdFfc>37(%dy#;o`E$I)*c{WTI$}p68Uce!V(gjt1<T<X_H}(
GDQhV?+1N5f+xn^yn3hd#g&G91)?Kf^kBraf0<ytIeta86vI7x>tu#qclIZffSL<)Snz2bT>5iwuCTgQU(P!N)%{**Y@)s>Y}Wt)uNZ|R0ZuvTJ?7&-MjLqVgxvnHcvwuiJK+GuLd?${`n>6r5m=?j<G^Bq4HjJo
{!u!D{(KMP!X+KwA^-5A^A2t)_aX_tQz9JvN#nkw4ff)QVfR%)LG!az?uy67-g1L~#BHYBfpl;?CsgimlsSc1rrDqL6ZPeD>g8{9bpr-=atA;WUSVf|UjSRwC=()nhv+&a8nWylSeyIut6I259~bWNvf)%kxt-+e
YcFji4=uS%5Lm1q?;{ys0fTqR^65E#!&@}qv41LnJvsQYDLqBX`K6U<ufO7N-X~4CU&9aVnnDcqdv+XdwNQ%>1^1df{@8X-v$;}+2Y(5L2soH!_-CO0XKz_s-R*_bzqKLSR|du24^$^#)_H{iMM%9`hF=K&A2c&W
sH5hGAMy#P_k|Xqt!Z-e9gJkXi}~ID=zP3hMQt}EyDKN<(e;x*b<9{gNno&!>C?vF|G}NkHR(a(#4iFr9+r&-;r4+Bp%0An!4YL(ei?%=j)*v(TT`pF{os(;4<6N3qSvSmc@U2K+-<3&y(4s63(Qt*3Yein2vm~Y
j;HX?Rg0GZ6sRsgsQ7LdLUu}l4~nIfwFscuQIEk5EbT7>5y%60`L-smm_%E=)~<(K>0J9lCJCdH+|DVI=II4BVgs?oeK9|2P!5;;DYT{hpcuaV<2i7Tbg4)yOuY8m8*wI2KOB*6U>98}9(g)sv?OHcJAUUt!3r&)
Uv+{27xK^@t5h?KNp<EmFWn2Gd@eEyVYOoWR9<0J85WS(_QBFJD*zEu%ghW|VGcQvJcaDLE2o^_ZJd;-Fs8MhVDe80EJ=_9t5C$ze(;#&&A4zUmDi$S<=qg)q6V0cgy~xh)>Z{M%WXEOqL!>hb??}?9ax2P57LbA
Dc=&TLHOM6jDYi9WmJ?sFt)O7oFfTqgpN0ITh#?NqjP%XA8+XvPqz9u;j8OAd*8GNV92X)D|A13JWtG8FnkzaHZEJ?ex=v2l_@gmFN+-9!GbEL<Oq|d-Q?6#aZ($P1Q08yHmY_GwPn^&{p^hyMVJh^sjrqCPSP(B
Tw}GE%aLQf;6~icvv^OoRzp5eJ)!3A^Dh(pClRoHA@HSu6NRt~$EEbS90K+_)m8I-YU;qntxZ+yKqB|5i-Bvj8z;bd@DRt{Pbxz9QM!scvTQpJe#n&|CmAuF!Xi<Z<)PcgN<q;ip@?-Nw$|fr$`ERRC>kmZI2g_z
O{TlhZ~S=KT-4L2#23S{kRXMh(E2}kOH=Icf;Vo^7I9;b@>{9$rX9rkNrn}|jWi5ixp5DZ<KD~bDrQ)RJo!C*7-WrMSa%mm;`xdO?wwAhJ*AZItVfTg1;?$2gl&JmaBtKt#JkPJm$9YxGiXi7=>Cp!sI`%m1~NOt
D`EZjKjkZ;g3?lrre|tvG@wY$d#8@>XQEk(#wRQKW?|w1v^ge2r`OvvDkkLZ0f8%(uW_<XQxC{Pdgunmbp{<|dwZ=Bqrn*tT<v}ggdnJE3cut3{v8{z_r6E{h%m<e;RcA19Rw#U&~c4>q!o>3L(TbBDdrKxXo_hQ
z6Aw8g){J-EJgj|&s85-S?>D7g-_{EqV1|k;SRx3*I)@#*P0Y<4C?HrGmWr1`SUy=m~{1$TL1zpv##R+07>;JT5fcDJZ}3HZD4n6RUWPM<2y3W-$zB?eS>8~=Io`qhGi$&3n6sRy}8L!`2(tSI51~f5H>U=i{imJ
-HKk9PW+ovre4Jc+V#ep(6~+xYdBdC%I?SuI=YxY$rDxJ%YF24_A}QUDldAbrWC)j<=Kq}V~-dR%3&{esYe)W4>qxt?jPeZe-?-82tNn<poQ4)x-$L?GQNl&?|@FFK#5)}=wwiLS((V5iF*=2d~=VM;IC`#SWDkt
A<1X{N-<cAbkjK;rT3_jg8tPf@VvIF&ZH(&npF3fG$aS7W!kzy3rgbToMCdB+l&*1vf3h&xbg{gl@Sc6`w2Tqer4Uc=TYpIUh#LCfS|pu1WvWuzTeJZbl0UH#nx&ABf;_>f)b?(e|i-lm-Z%4Bi{cWKOq8w+HoAu
2G29KnRH<g9*&VG;fBLA+ay^bH`7@rLHG8WDfBAOs*C{C?ST?3w*g0(kd8t3r%ku;5zxS(Wm$4DV8vSKS+0eH*PAqSQ}22*S<TzHy<EQB&zrrcc^!skG;fZXS<DO-PUJqBr9I?W{bu|qr4*mb`>fkITuu3!RyN1?
E5t9bXY;vF5Q<L@Md0sypd1|?1d@?U58a**7=@ADfQtoswEzWv8MlP*YGQabGE}E8Y<lhpUXFBL?sK+>zA}e)UIQ@NU^+%#yqi}xoAm{C`N|GnNSE_CL-qs`ELb2aNB`<v==`&~Eo3323G#&kt2YmUC65N=5N}35
MW(-@?;B-0qgM^=vx3&a2X)+zIc#-~7<&AMrG}~V7kx`5QUei2rUDU7J0z|nkE`%tO_Hne?5vzQyT+$kD|gp2nz-{TE2{XtL9?Yy*lJq?FELwpmPCOj#I~b3KbE+^qgKP+<_Gw$ea0@iq%6SyC2;B{LGZYQ`}fFV
G(k1OiM4>FhE#<tZG1X^(l-b%#Qlq+tEG3fD+m{2t!2q}n|gzm4u;7|E8)K{$l<x9=L;EIm+IA^2mtSe$$?iEs(Zx&(em*8D^UJii@>-{9|3L0>b32<!RXMC?~9L!BA;mdt7w_Z?za4>s0KkUNEH)`=pcU)1W7o(
i#hyGpx92!^nWA*cWBw{Ett1@5c1<reJ9n<(~s54y;>bID^vwqH!hKR{}v{KSC$K~O`H#*H1F=xenVGyV8&@g62|~*5xXo+Y)`Dtgq*A>YLX(p`IrKX?=qC(k|W$)1_XA;K&NE+pMmZF92QK?1ML5sg$}&X_l0KF
y`43n8L!k&`qGZA17d^nopq|t(JRM-PP#*7#kAa)lgk_&)*5~)G9{ED1Et3Lf|mK~xE#VsZ-iu96YB_@1G7JyTk{83vm7>ak1H1LB}^w#{%|~er_qdF*y(E_?0`Tw+tz)NzosCJMPK9g+6mEybzXl>Pin6vEy-dB
&>#4Jw|K9-qxc8F3UJ=pGi(sbrDS22P-<;wHdbq}%4>s%+1onGe16-bG*8VD27`bi;bsT;yR<0t?aaZH)-9n*8k`sar{z4?xC~(7bI8tFVZ{g~q1zN2kj^t5nbgh!T?(c*>&-|#O^HOrke;>GRYp{@R0n?3!C&9F
s>Y+{G0dKaBIB9JRegA}!%R0R_)eLo8@+ra2-u@W9k=J<<~j{lcr(&|L?J<u-aSKI|HcmfntndSwCjoe+<_*_WR9SER@H=_*PT96p8iRHWf$xA-HCS$g+r=jNx8y~9j~<P)$pz@)f+xK+#wmxaPF!yeB49MaI8my
4W;L?#Q$?ssm1ho!Pj;HUxA<oT0sBEpozzRxoIcrL8>z1*$xaG4`K`^UKFzgEcK_l>uCW-`~(X~-e}s+7=iAfN76bmf9QvOXe<?>ANnq;oume|r=x}hjsKNn2hlCFT`WO61#>+BxQEp75NO#_fp09vvY$gE>%t24
7u^*yYCO;pZX-zTwe<TM(s)Yr^kc-pq9HsYDTt*A2v6PQMkYt&QKdK&r2gQXWOYMyk;A{sI!uG@V|S<i{d_IXLG9UGquHHRmQT_N<L6fCQ{l<UsebgumT!RCoQw8F3=vh&VVBwP8lut?p$(-EP-?}!zxxMCe>i6@
mjp(&0Zc$+_5`F-Dq@LCd9?`NORK=7h6LqR_V3|qIOWxIUQ@?slnXhn*XNx#j{Bgx*vHdbUCS%JV7Pf)(c&+D0OpnxHrq*&Vf*sU#4(YfHVm)~-QOurKZEJp;C`Mrqoo3PegW#8ZC+9?DX~uzrOT9I3x(=70a#W#
L<+yYB9sUa9I|zpaK#BaT&~v53MFhTtNUx#d~!h&NKsM%bJ!y_$kCrm5WL`KJM35f!x3VrchYmN&=G2Iet6R+hhjw63RFR|aHsE?h7Q;4eV>8I830&80t*BW#pC0RCP@_KkZz%qC=JKJGg9<5^izB)*^sVW?NUt2
#kM~o@wvn#f?@)->Eq6;%OVawL1W<e?<Lk4L)1iGeSiLe=Nb>zJ%>figkt+*!f5o9NHMlhB@s3_Itwz-mK3sDL=#%P^<J^RMUQ||PQzXC{cDEkWwKpk^P;Z}jd$fOdvvRPVLFp^0eAOU?yHjg$bkND1(?FH+(lv?
%$sKRUuq35g>Db{hcol02EuO~+Zs(4GjH;3u?y-wgl`~@RfwAzw-ApjsS|QFOvQS+JpmJvLMt%$Z4LZdtBN2nEL|or<@d3429!3dw4>rwAzWDA*4(8@o}YJt`54kq_chqFfQq8eGb>?*_(9y2iC?ii91>AuOwtm%
6!G*j)N>Kz$9sfh>~IKBi#mw4wu?&lYko3ni6^kYM8iw8=BA764bqWOSK(`GaO?UhH6TG8Tm>LdVJo;gh4X48m>5Xk&>e&&M$F{Qo2RiX2XrK&`0c69gN4zK)W7~eNO=@w5c2WVKc|WH+Z=5a{R+V5LZC6(Q_{jZ
owgKe*KKZT+Wq((Bsa5nr9TDF%a+C$1B|g$vY$Uz3ZxN05)J^xen7-ecaYQCpjtnvQ#9-+wRxGx@%HuXU<om)iT^rYyF)Sq{2IGi-u;$%TmI&$n3A~Lc_%EfOru*Aww=M4M!xmMN^=W;Ln5=Iss_WlOF@s;!ebQw
&AEAb^m9q-U8=qiE_Vo>a8(Jy#E_IKf>YnazXcOrqJG(~CT>+r7}X}kbsP`Za0o4-2~8<vYgF?4!(bkkP$MV`AA(YXJb_NtC)3BiYpRB+22>I@PJO1P;zQ&*36j#aZ5aUq(=@E+uVD|^)@}!T*Ci+;C`@KJ$$T#@
uKO}+`Y&JgB1xGe8fpXbsI)!Dzy#7yJtckLyubH-RH|)C%BJcBdx(Pfs*8oe=7bXoZoYPZY=d0UAz=Uq$7@~E7&e2*>z9dx*fDfMjQ`OiIQ^yAN?62#V6~IE<9$xKR#I5uaMZv(h@(u&iWDJZ&v4peg1PS*E6zp)
tO@pm8aTiRw*CPn)na4(3!#prj-&FL{+wR$^2xarqwuf-!)=O9j)6QyRaHwXt+IUyyGe2rEsclUe3A7*c`9zCm;PRC+)V2q5bps}r`l15O)<FG@RNrE<eg37)7rnAebRJml00I@#zr-0o>Y&Yr>#_)jm{Q%SKK09
5`oQSSj;p;)ZC#IDnOm7vPev3(m|CH85Li*DcR4>3b*7v-fIvQUYE&Jb0ee<f_Kb3Ygnyqm!<<6XX2uG@bMbFr#)f?F-HruBp_&a5|Marq#R<TwRr)h4Za~GoQ6vPa@&t6)_01|J#Ai{d@2V>?aKX*(6qDU=vk2W
%zGUN0wFhqKJ{rH*q<qdazh)Z!!=eiIlDmZ3p$&X_SZzpPH8bMzpWsKu^M1xVkVWNU_2)B&WrOO)Mp-zmxE|$InCk1XZ(O4YoDw>XWkZeg0dK;{YA!iXrKI7kqvxYW*i<&?#xWHVlqW|rb}0=jio9RNsVBBFX>Pr
CwrT8d;c9Y@09ZaFIkYKM#U;GP!^|F{Yr};)0=2tY@L{2hG#(C@x|4RnLGWDXu4F#NlhXO0fQDT2x%q^&OJ6PM4lBEt(5XOdeshM*x<zr1bxI+=(Oh-lWygfH)W&wb8W6E5HafTl-oxd2MXMnSG{{)^i{3Dx~R4g
{|w&o24_<>(QRVUR*olM-gmyezbR&oLwIi))OPS955_a~e=W3E8T`7FS-kT|9bPPxI7?UgDAg+grQF)JK}Hb3WH}%>xV5C<P1RbmK0=;Hps!)H&t+p@31%+Jk8@Xqj6|%#;oCuXx+auAFaTkYzRZq69DK$0qxA$t
D(%hjlaCtZqTN5o{K15=JhH5?{9JK(GgAn7M`vH&Qut%TL1@lqDL1!7wz~csK9B~`=@8qV0_i$yAwg7S9(w(F(-C93t-j@+>vbm}3^zwNzb+wU)`8rn-(mu?nHTRBrB4)|U(VI*B$$O?U)(e+clwOEv5h_4SBaHJ
e$5BAb^Z0$a6VwUw;aYzAD#kp3(Mx`sB543T`j&>;8iU!Xd&Ky3Yb%?It61pn%*=jl?zoX@axKvAET)0HL?*vDa#3}fYjrV_PMH6W)e&n<o`4u|AaE<rtbe)GvF`B-C}sD$-~!UnaM6h&j`jHMj4g7K$h8&3><9>
QYZ&6TX2|E`Jg~@G2+$sCz^(x6|Iec&0q)k0E^>-?*Of%EKM<mjeuCz06{2-5J|(o*(EO=U106Z>C>%X!L<pG!$ADY*GeL;^@^eY1yvDZk}!sArge$o0Cv5okw&~9eC%(7gu<=_@R~9Js;%mzUGPYUwKI=t1EXWl
f~};fHq^zKmgTJS%5;&*Gw1L#N_AI7o)@81202G+;@rjG7sp3`(W=JrXj2}+!w1GF&_|eqzwwNm-Q_xma?|gnExSM8l99jwmjGQVhI7xK7{=b@6u#vIb0+|pHHds_lCAl9&Rn+K&izH~-`>Lvm?&Oa3I+U;e>dU$
(l;CMv_JT^Bl|0zC{VAP9d9L>w^bi6V)do+k+yynxu9(9J;uBC@`$0B;QbNq(8Sp{E_ABpzRY=F9CLW@hq@;>f+eyqA|=%NIYBG~-**`EASGKCZkGOyMcE364h&=fxL+)N&=A(vZv1}jZsAHQ+?c167~eanpo%}N
ID&MCO#!LO=;M%5?QG3VXIBR^XW(7xN(EuY@3Rfhn!Aidf~!Z4Q4LLA%3{)pFvQ6tWxKJK^O}r+i%<Qj`asYd6pj9~u(WIeHsUEgsuizl^gMHM&jeUc_HZXP{$ovxOhUBwOWu;Dn^*A(@9I@e!9t_eOvOiSUv(FX
I7E=%yw9_w;EV=oMhNDRFrXmc0^P9IoXH^nBNt#`5m44SasBy`4Z_7REvo0SEUn*6#1UM&uLz@uc9*`6M+v~CXQM0!)w(AeCmx$ZQ$hryycjdxkLfJgl6e|(_%%-p;Px2|YpR;R?vp9ZAPnMy{{WfQ{auQm%1GjY
V`?zf82sH5f10Q)SfDnxhrZf~qvQn$U2T_duv5$x`As_ISBm&y25+CP-}s5I1)4NzW66yna&vwZ9?xl+wZfE#LEHSKvu=Nb432GiLdwPYvSY*2hNngQvRcYzr7fp8aouMJYK9dd_VniTBnP83v$erZsc)MMb6fAg
?HviD`omzJ;8Kh`NKQy9%tO74oe@!VTa7feQnalz_@Kcpg(dov7)CsJ7|7juXzZI|%;fWl+3*mq$OH<i7xYeJu@WI(t{ZLV!rXysoQS@WEPkowkM{3<z6!_k=pO35i=bWJ?0^@o6-xi;s^qNWIe|=vTL<*yL`BWd
rU?*tv41ShF~|Dcp1AZ87_o(cDldSz8ISt5L|FK?XyVef-C_0JSqoa}Ic7)U1=g`o=war2v%BOn1<=k)I=<XQSjtAySxkyZ{5Ns1o8#U0wt_E&IKVX=(to_HmeAvxEbKX<>d&S~<)wWK5uFYasM>yn2<`<%W}RKx
xNXXO?y~oXvN4B0ZQW5FQ;V2(iAErY1pCj)9rz_fr_Y8AL4nU0(J-^W;G>rT)5@aYV^C-rtefldZag$j|6-ncvX;#gHj$`|%BzuyB;8{M)mzRAfOv|YV_-F;y3JYi*P(5iSa^;O!l4@I_8;WYC$-?7h<MZqk~M&f
7uJR;COQ3cG6V-*W51R69$vvM8HKrU>`FG}AR7@&{%HbanLXV5SeP>ib!+dv^Mfa;Xvh?eqsX)pwfBWMr~z~$9i~)4UUm&JfuogOApuGqX{&Wmqi~!ks)(=sQj{YBS^%MRi^5-Z{n@~ARO9v19|VQxYX>(JOo+P7
^&H&#Kw44LuR_(sSUGG=X2Xj_%v&$yus3&;wFPZe)7UEaifb?j8BoNGJe`@eN!)vg8ZWYv=b^WU<M9q5$e6nNy=u(%cD?CQQ3JbJW&IiIs@(Ozl+vTfdDgO6uQ%iHHsN~-_pf}>=luDB&22ea3xm`;N&yfj0nC@w
Z>`peuYLdyAJ<&E8-z?HFvVxX@F<$qrqKTjp4Vx>+=ce1iwe0ED6TU_H*jz4EGw1;F((g`lKg6O=g9#ocm-){CSvc)xjNVoW)p2^C078)o(u}lDW|QBRiVnyDXtQO5tzEW>05#{QkXc`zO&vlFgwL!2JwyTQW}V*
pz3#hP^Zu2%EFM_8=>E3Idbg^Za7`Ob0_8&e^J=~6W4TG?K}oGU1CNpJx7F5`Jw}v6_-7*>;J7QSRvZrRNO{LaNz70>CPJjfb^>nhSJ9u46+aX<0A46^5DXqWRg6G<!BnAPhhd#tRBm+G3@jWeD*&*F>L_WJHUa)
-V}Xi_v9vnjnn)@ka4t16l7|J?;(Ip28`D5;t(UIM^#LO1Odlio+tx^De?BiLi5-sp$kQuA?Do|&y<*o@78dC_{B8+V}bgS#U>>inKoc@YCor1tqH`G!zomQTJu7Bq?SvII+#Mf=E-Zid~6T&V7r)&I6&(o>`{@^
Zyu~VWatN~BnK5M%>nN3+T^!8IC|g?G(~`IX^Mt|ixQ)GLpZ@Cu~C;7@uit$8!luP^f?K8No)LaYAv>|oPtb|Kc+Hw!_$LhRG&KTHs@E>>(+CVUWpOKUx%?50m*W#j^LTcc8zuRG2+vjv0Y!x8HZ!O2D-o8p7JOB
QRwCN@3zBwXVPxFr8EK=7ue(s<MUWPy16aipJ`b!Xbi3hax;JhjB=`QkRKo8`oL$(M9}N8P%**9LGn&EH&7Ahy1uP>a84lgBwWkZ(&E7@Y9-Uk9|3XGW*bt%t`^@>8QP4u&Ji$d2#=D1$rN~4mIGimR`eba+PQn_
4RD5+xy&y0!t>T;KY+D~tpa%dzd51c4qY|;n21$z+hhA*t|V3tz$?#=A<L;u79KTaA}9H0$j7U5I&s5BlxXm)Y><R)g*LamHg&%)vnKSX{sshG+yl%jksGdY2MyJE8fh=OwwA|o*F{X+MEZg(?j!EcF@r1riH7Q1
9**KT90|k?_!>eS>!|xQYHLhs)(6nq)bYrBWuH2oNwNyN{jC1B#i5)25R5w;hN*C6w08C!u!m<eSeGm}!*d?0h8-GaVC1k8;h3l*?IEbXBLIkZ;KK06mB1tcTa}gy8SK~UAq6E#-@(l;x0%{8MD$rGq<&#jDjXyJ
akZGI<y`p3ix30Bo98vIdnu9{N<&={-vUUw_CNklM(&ca!nhl2jaJ<BB;dVhzpcQ<+zfHAP?B(;oaAKcDJG&KGKHYkE03X>Yxvc%>+^n>*=1Yy$fk@)Ebp@efehP=F|7FjeZ{AEFXFVJ7`h)~RPjj#;@*4ykmlY1
r~t;51MG86x>yXd%^y!<7fv76tt<;<ziF6&j+r^X3r@fLf%r^nEu*&?8SY=pjzr$oX6_G`F^%V@#hZE;-Qt;RM!VM~5(`&L@At+&!>EGR_`q0*_YWg$mi0r|dN^!VDktHii+RDImsq}^dl`4>c^W&941&k`-Q}~a
$$?m6`*Hvl`WH4P7o8X+NA|IIG#3@G7eah$7vlaDadE(}eUY;7RWN)Pn6UR^^10zhLLmH^rV5L=jvNI}M}SjEM@T7;?&a0?Bk551OAUF$X~UCxu;w!Dlesv&aaev~zB=g@_=gqvK9tUKw%x3^G-l-|lSiHTea4gN
uti<1bN(CUvsFj~%v8N$)vV>lEw0{dqvk~@Ysq_J6wOgGUeZ4tY9-&4Xu|Y2WTQd(Rd`@P?$v;02P(O!J5R6%auuMeNC__gp2Y$$6tnC)Z=_qWm=QiO*5$1%>##LCu8Uqz9yY(@_i6J8C7-%-ORyFiX)Q{Q-eqS3
`f<OCPfOlWv<21Z!6lFx<{$JvGw635bS`bw8{`fKUxRoe(SVd=w=SdP%FFoizJ!JPA?=O~V#99NL^Y1C30j6=IR5Hy_2A`{A>i@6fFC-yBm*pLUhaN**!xfyDc+M@7N9Eopr&)D`seN!FOLX%NGVCVM@=3Ry^&*7
eEwVD2m#^1XaPh>@Ho$uO3WieV`rk;F(?d$fbNzp=L=OdSHpQNzKSSqq4(qq-gDQbZHUab{8lP(e>#X4UQW!I4)Vp8m}z83c6YuU7PcrdW7Gw8AWY;P#&Xp&FbL<A8g+^&X@;vE?MBNvgD>Mohlw6o&)4VA;qFvT
&Y=D~r8IHZu)`C9_nDksNZ@#`vk1|5c{<8Q?X4!LVOiuXVe1?jmR?OY)sbtbrQM$LpEkC1D}_Z|7P_{B?%Z6Rh1wmZyt%%ndO<P?MEf&rq(2(hRDt&nP^!eBr=8+`&8^)yLwIfCwYX8<5TD$NWgi*yt<0MbIAs@A
W=VD!=JL;?qmyfH-7*Q^LZSK;2jCKBH+H~WM#+O)`_@{lvTpT*qfE>9y?zggIibFpLAC(}&LFZmi)NcOO0QVPAvJikuDwkyR`nMHi+o0anU(K=0Bdzix*N2*o9gPsG@7ui;$mrxN8kE|>qkwB<Zhz%Z=JeY71iHs
q9<Hwz*uh1bBzV8e>jGkb$;EF5^Vhi-Sz%jN#D~QK_(V+p_M9JEs2+%_x&U8ZEq&_hymLmJnesFNaw<)5!!~#%t%0jpNo8%!^p#A7y7A#I4y9A18eCCOmI$p355Vsd>r{{#<IcoNY)R=gDIyJ+@f39xqbd90ny#q
4qqXP-n8wj`jI&kj&T+Wc3%;!ro?>7wU16e)ZEWa87{^kRg3PD1ykp1Yg!Ehw>(mHgFYe21}CJarI_3jYnkvmTDCWIJBB4-)Qt^cPv&wo_>VVC5M;y3T0B>)=eK$;1yG47){uXj8diCJa|k4$MB}UTm4vBAIC)u}
=qS7%S4`c|c_Fh@`NV3qgJbZKUA6xpwKkUQrBxL9B*Pe;cqH@|a2di6EkL1&3(-UFdi>k>UgPJB+l}1C$hoN7udji4Xm~h9ztDFgb{(oOSp~0VGT-}mqnmE9)?bsm+X0s8>rwI!0kS6q=2j~77MB|EN|hT6`=V*Y
q+n(F$M`!rZPG^HhbH)3B2_o_(cl`YfFii5y|h-&gk9Rl$j%Eiq?oSnNnn}SMgk%ggivkZ^hT_<tj<8^YjYI0sCykKb5IEm`1_Ucom@vH)QZsi09@!b>k|VQBI06?LcL0MaL@F%<iL3WnH9@YuJj#rCxP+?JP6jv
Wq?;xuARRzY@fn~=?Lp(7*D58J_)1HHE-PR27pcDGftPi<B0ljFPE%J=Nni)zDv}5<yB^$AHt{66VsVGqHX@^(Ft+HSuK3sJ%6XU`_tUGnS+i}=3j?>`PQ3W8Z9fPb8u;{(nLE^*N81Q8GZYKwF1vSn522!Hk=ml
6GX@maRg50t4#Hs_cLRQ@6@qp%+!!Ta*ZkN*rlhQ0;DA=q92PMAD8i}lpWcF1hrf~W<+6^B>$Y>qDo|12qRAy-hk}`h!}0z{r{4>0c^9eV}G)X2d5OOLKf92w!bH{)OGz2BkJj{LWOvv7|J}j?;!wkmJpnfkA%UQ
t0=3#-8%UJI`oeQq-fS@vP~3Ms$WShP)lhb1W`Wepv4{{1oP5~=OWqW+B1@472g`sa_`U(%sg3^dsfT$Eq>fPIIJmhAMlQNMnjG7F6%zB7MFvfJHUdhEQ=05Dku@294H*3=e5Vjse!V8GRH16BGXX!l2OwDtB-|+
=<KiVXJ2sdFOX0pB1$^|;oCO=A>wb2<95Tv3i~4c3&LsjV{EPdHv|;7c3FcG2SL-k>I6c^#flyKrBuu_=R4V{UphEt01xY6HYFI%6Br*T$e$D6;@1|%o#vMk5uy@hLWlddfWla%iwJW>r*=#$DAMpG+zqF`S)~Z*
z||<2Fh>Yd4Db3mjxI9a#T0cixaDPW04Wh5Vg#%HHe5b+YK%ih=kW)Z>xI>o<=ny?$l2ShWb+c!yU;7LZx|9uKXl9!UzX5G;S659U@+vD3Mh=$Gj*4TL~O=ZyR$i-9;dYIX?hy#ZKc~k^bl5=rRp~)l5IWz+QE89
DKStZ1~*9r%RRq2&0=C_;rxE2Ar<1!G=bex+{~lnGhNb(j{;!z#v}@J_%HRjb5B|il#SRAS$H8MemK#nIHmWDqun+k0P$;d9lI;uSUgg*Ng@JKAJshHh@Lf=<PkBqtLo5Zb)Vdt+K_N~*-L3i&uae)k+}c0h8po4
JKCe}o@Wa|Reef|9EfOa>TJ!0#L$|T6=hSK1_&Tv|3_Ivq1p;|Nrq#^OYi@bnvNFdb`*+%=>W<gM}%bfLI;AAIN2snf}fqd?K<`&dH$7EMJL;2{n?&FO_LfL_0S>_S3oaG?@N@{wb4EzUEC-YR-!qAEV4~o3DcAm
1?PO<wZfpS6e6F2-}dryeu_5)a?0Y1uq?A5QwH1M7PC2eqA289EBknl+hj71$R_q9qAvyI220_y^m3&z8&FO*IrIfRLK6dz!$E<_qX+fLw+~NmDJ}IQ_WC|+7AacCQb1L`z^rMkWl%x2>g6+%qk|=XX_L3}(bpbs
Hcc{TqRal1BWZ~$4OY<gWytZ1&obJyQl6nWlSqpFf<aM3s1VLdGo`1EQ_0jx)-U<h=5H!ki(5kcC3$z}(6({_#*44V$(@R6Ud$OuSfX{=$F;2qV&40tL-;vbyb9^gG|OBz&PxC{e%l=3x>u4~JLD=iE-uQt0C5ff
VrA_gb^Bkvk-^sl_`i080o4Zw%NBAcBMV@@GN~$ArFP2avhOs}BxMr*r~QUP6?n=``U}D;fWg5m@9~F>ny4bmtHs$eLH#6dBkos2rYS*4JD;+;QA6gWra1dH=Jo+E&2~`W!-jkOzqtcXnkL-vYR^`cVlxcOQZZWa
QgWtWq()&{oq-I)Y~?r$q3jnjs0n$`S-eM|SGzV8vCeSZ@1W0aiP<0FQG&f;e5PUR;M?++r7tbdGeKP`^QT+eO|{zM3B^MhvvB5%mw5$vUUbd8?ckD<u}h3Ohs#~o>u}x=0fiF@g1lu&m$#TPu`-=yo-(}u+tkl{
Gv9<Id7upZ)D9c&ENqd)5zB03e+3duU%6*1WyCPn=tE6+j0Y45OC_4<#PU4lv&y@j1OSCoRk-NdMK-f~>&Fy0(MGO^Z+;J|=`%hTN3iC#bqyN0>M;m2D<SRvQE}B#1(&R2ML%pxJ^L~w$`;ZTgr%{K3#Uo;@UMxC
!yg2mXHHX3Y|Buxx}j%*I1n1Cm4<P3dzU4q39Rs4D#~08qWAO@RS$(y`yyS%@Ed?<xlKqDujj0Znho=)fBAJz3K8@h4Eni2R$JeO8>69iEZnb}Sy?E)8d%Po+tK5#NEV<F_(6{Fn`QDP;t*kJK0zV39bTKROImaC
=y36-$CD8t8zPmbA>HUmj3~-1XYC)<aq>B#hwjSdwr(tGIP4Nne3GDTt*9DH<A)Vc%<t{v1>+7i`rY10@(VXfS8r4mctCfuH_u%-Rr+*G*sMsh(o|zev-qIy>-dX72vjvd<Y__B9xMSwykOCJ8P*y~UIKcLY{1%o
QHi%OaS>qb`dG0OqRV6jVL=0O<Q`vYoxA?-4#viu%)@^zlE)nZyOY-mj9q6glMv7upbVbJP_F%TZ9{jp;_vqp5LXf&q#6(DK*6Lz*@bxx4dW3R<8_s*3?z%%0NT6kP>70obI;mM=$#}wuO|>cejx^)5=#xE4Ugu|
5OlQJYZ$}7sAO-CM}L&}%+8ah1H%N}L^Io7ri!nAse*I-*Sy?+lc_xjH5BX7(=_dqY!#q^&S}Mj<KNf!``Sspto-{zafG72lK~b0(eMu&HWJoVso8s&^70WNxED_HHHi@O!7z^G5Jw}lci|~(SND5He?&6Lb;)=1
wE7Wam9w4AJ{ZyX<c*Df>X8UFRn)B$uvI}$O9Z78L?~r(cW{iAT4qlg6I(N;XR2FvH}Lkpy}}tu=QKS^qx&6&;#(b$KhALyQ+9S8kq}i>>J#(b5LUBky<!79RBE3(mDC}iG~KvP+A#Xz+<Oiaw<gKJZX_u-&@994
fL#R2__pxB=|BOr5(|Ea|B)r8^VyNe#qg2>>X%5GBDrDU|2ABc*+7@{vqF&(X~+wXaAR`@nlc>vzZ&ai;-)IH61*W?$P@wanH(q}73$$l{hI2<GN#FNWOF!fOi~Ej9dKt|^Yu!VfkjLZ6*Ta=@!Q-jNQ8dmB^3k1
@}p@y@0S8(m%xu<u%FJs<cMA-ufcw6W(<Nsae`b?@j-{hoxFLr=06g_On|MKzy0D{s&^!N*Ru?Z_f}FnLbpWpV_y!VR%Q)~)X;X!n8Nuiu!o8ab48}l$_p%&1_gzSYkH7WxDYMIFD%<2Y}r<Yi@^%Gs#kusUgBb#
^d(s;9ZUTMV1=BVeyVTf6&4x~7`4t{(~_)gv3@D6A^sFFsXtuknEW}V+TFBij>4Cf`+@?Oij_rtl8l@Wwp|EU9dNZ$ZUcd*kk4p{9a94-F7wb!HiaV4mGS@>P&xnR_&~qUZ7I50!Sxe<rnH7E+C|2{@g3yJqIQR-
veL<+6#`MTLgG0f4C3T7JuGkIkv?z46;zq0y7HVVsPr7S?=_*ux-@```%z-@c2yPuiPFztrEGBHV|dKZlKr%t&O*&FUdVgqbaDr7)zQWI0>yTrx$p0;7De~u{nOaW`583GD&HoP!t2L#m;4AC=s}>Av$_Abe{M??
ft<C7eB@N>tgqgKZ>1om?L3PVN^dA@3NUu<VlMRPDQu_rK>PuHG%30->4x<t7h=mS!E7#ZXNNs}4WzF_%U}+#MOUfZPGN#44i%w2rkCApCf$b0Z$^B#|3)ynlDw(ybEL%8d}XA1ejcYU)bmu3*3b>L&4oP!j%3!C
jAGfJ{(YQWXv+mb76|n>yGeisaJvn_v|7$Z&7cC-C`f)9R!1mpsAs1Fa^ChIwijjFcPztJ|8%_RGa`f<RWl<SbjYXi62Tt%HBr$ddqi*C6zUH)%&Fdg6b*YR5Dod}CnDz{{g#Vr-nFU|TGd9A=N@peZz#gU$bjO;
bEnn$jlh9of*{iugnS+;TuYBwq@OT_!~HJf(-(g6IS*|Xgw=uEau#`q-x1kbA5r4Zj_VQUNs0=;krge<iKdCp_)53D@a4#=Ys;EM9<$Q4(6-wI6L9ZD>{8Wv>W%w+Yx1fSZEfmE16mmC4ci%5`IQalIR;VY9Ar6L
woR|xi@<q(K&i`J+ARhT`*t>ODh8v2v8h(bN;|Q_JHji1;{sdB(uZZRe4?27Y0p>?CxATw18k%}e+UP5Bcr1kSOwbxKH@ac&@%RNcR*0h?85>0jkNH)nTosLXia_+<N*=j{%FnBebCyWm`sf2K$RD1tv+X1e5FZ4
!dJ0gjb7Vwr*R0>lO-!>c5216i>mXuK$qmmkSOqVDR~~+U0u>QjmaRQkabzGN5s8#w1wgY;Sv|^L!Kk{-CO`^@vXGzqW>rHgHl_YHfYwUC*}P}w@ML6R@ZNJG`%sd$}U&l#B`Q>Jk9e>yu1V>`N;Phs}wfCj*ODl
EYfO;%j)R<v<bNDHb@t9soP-uNHvMbUAC!5@|S!Fd)!(OQsi7B0+KUMx-U?Ta&YnB;Q$gA-c{B#K(qV$adski^oD|+$#CW|_re6(PBI9oqOnt9u1bnUh_77C8^fga|8m&W6>F>Z<D!V3@2o=R`gI3S$rV9X94WN+
589Paycu)zZu>p>L5%vj3m*^Nx}gLB)!vlw&>orobiTZr{SD~oW#$F-{cM+s`3b4RJxVAJlliCk<OFHa7SB4OJItrumy4(2tUk0Z=3rY)%||Wp4K%rr3Y}7=7HF;6{7*rsFe=f}C|~*2V*lZY+qDCb{C&rAjhV#G
>O-E+Da555l}(fV=!QhFCNPup!&|@0d?0ypw*01_AEQlpE{he~?1377U_Q^u$%w8&5|bDUV&)v`G%T6&mi2)v(GkLFidms|1;M^Q+Nn^~W{LMWj5w5tn~3Up!0xs6QmwRIY2Lq866gc`I#QcM?>RXrTQT)lj^C2i
4N-cg9y;4(s&jqblYmrp0C8jOHI_)-tp1e0A_ZUTJp%X;EnHypPUlg0FsHQi!NDrWSv)>$Bx4Tx;4RA+ZmW!q4p>_aR6P1-m#qn<D<w?&ztP*>8sI4e&T2paz|rc>6n5#~B8(U;U3hCHIwSp$#B3sNM*ilq-|-Ad
*jh6Vtr$nq0Qu6@An&-{vcHO^GqywF9FE%_{Lq3Vnkcy2lkc^<qDGfcCeV|1Ik3pZup~6(2Fse>x3pmDnW#Iok|V<1s5l?rBCzlbfx4!FotV7uxZlu1IxTdblp5DgmJ}SoHPU5=1keC^3NQOclYZ?BPQY&xJD>#w
_@)9~mb!TgJ<I07iykA$NduK;LVa5^16str^sSgH9{?)O-L;9>A*E^0GfFSUI3LOCkiTaC-I{{lRrT9#QuwWJzPh4FGys~k9kDvSafxK%HMA4|>&L4Ek@qIF(@ed*gxH{gHk_#L%@Y!ER4PKUkUyQV{@;`oBh}Bf
nz}A#4wkTR=`$#+&ovP8UBn6vpGZ^r$gOjwqOPp>OV<(x&}ja1ZE~`E$%GQq_+52(2}O^5((OokvKo(z+22wV8vzJb>u?A)SUXI{!l;nR;fA1a;DpuYx72OlU+V&=C`Vn)5#eGP(4z9}#n0)NPTsq(Q+(N*KDBOt
beNjGrldU>l(y)y=A)Mw3p3|os!E!LPte7gtz%Akplhdlx=wMFgzxj|?m5l-Cx9UJV+mF<){|iPvxa0QoUpt9wgWP&`Tc4~<f!MXm(eOh0uN(RXXyj`aePpFiE0%mOQz<BVigaj=CqBl+Sk1YM&ky%5M1sx`m||2
$WO6$n}tM=vKwF=0N&qza!8(!Pj(^L(V1pe`iZG>ru&j^z1W>y8@SgdZPcxN`Bjh(7SV@APAZb;z<gdP;3}_#?||TcP_nGZPt}X#B6?gr%TqUokHb_uM<q@W#{4lkqH66(L>d_yu34h>)s}BjKCen9@@JiYQ9Qpx
wqimr<YRKO@go+G+6W*z9WWy!;Q1BJduFlb_T;Q!7f5j2C>93l&RI{hV}%u<q()bA1HiO3RAV`KIBU^M7?d^$FPO!II!XHViJgHylWH)b`?ToWUji#ZsxFnfM9GD^!C16*+A^-!^}A%_NF`1(yi`HubnjSc-)|x_
$-_j9F5L8|aTNqnzzAEp=X249&iQa8U%N;MW42@lXve@I3BDeOSOH{h$z7eDFC<DOF7}azKupA-0x%OGyZb1Z=YWargO8Nh%PFr4w%2Is3D&Dh#$@L_wK(VyU9{_86^4(wwaH)mfTh2%oPy^QV2|Gxki{)Fg;}E_
{S2Bjw4+ODJ=~L9m#yAXf#!=6*d03cu-18fXtT3{(R|pUvdNS*Qy-IK_zt>_N4wN<_ZAkQw}6;*?k=k(M@AV!1jKU9EFZ?xv4n(#qXK6O`M;3b(e3TO(SC0b-rQ^#Wi!gx1167o3jW|Uv+RTZF&{Td7-0`KUX!Jh
6n>@>P9ATSjjO)h+3HfX92Oo}At9lw*6O%KHE8_lF}+tA*i?59GFP$5k@0emn&XkFIw+f;*Nu(^*@>h#d-GzBM`HishaL^k0=<h~H)y`mxx=Z4MUp*v%QfC$FP+%|lZXa!(qefe>H>{9Us@;K@1UP>$Qq#f+~-R9
zipuwP?<nrWpwgi-=1w29^OQm;4MoTj)5i6+a5pXbpFk%Nul5LyjP97%Lwr94?{IOr!mgEU8$3g3O%E(&)4OqItR}h6mU6@*CKcbSCR{Z$M~38&b%K*S`0My;{Z!Jy;+8V?bi!<@%^&zu<N}LI}0{LQ#0*C;0{}P
;FZ!)k9y+m2;~+y?BQ_J!*aQ4I7Q4qGq)^bqY;*iYc)61f6BVroCygg@cC@q|KHj>#<3iA*Gkmu!bkGMj%tZ>+(NJKS`l7GXLYV0A~MhA{AT3vt-c9_=X2$}UN|V0NS?vpSqgQ7V6nDrz+K$`H#X%K{++2n15MB5
tOu|}H#;O%qTQVWdD~*eH$no#T;t0P)_@6Dm8eruCYu)GPCcU`Gcf+6OB(aKC~vzN-*;c{!r}GOAG5-S{2!)fXMhG^)a@8cXhlV?Lv8Gu=lowrIXhS6uDhNmU+Cts+1m3VqCy2EH`esZNn0pfJ7F;`9}{`fiqP$B
!{%W)6)3$L`UGkv#^z_-SjPo#KfgG`8n)A>DH}gG$577~xP;l*h=4$Rk;^#o^ciucV^rQ>)s}1i^25V0SX8;3vug2EdgyGUy1w%`3y5`7vDHgcpEReVPQrPUfnvcas3;fS=b}Xt4GQ)=W}mP&lQtn3h&VoMMxWv4
{o=^RM~e!Z$iEpTd%t^nE_3B&T>2;zM5$!<(#kDn>J0G{cy6H|nV>M{YdEZ3YJbx@yU@mkd5~pVU1k-YVnkh=z~c#-Av$?}bZQjfz34g2^>~!7{L6?8WxN%TB#_)1-WB3%!}548;&WVcqVKI;s7!{6Fq;qbY;U{D
m>YW;>mcEbb3%L6sJ8$KFQ6Ve;XxQMLsunClt9zUQ4E`|ufoEKEO5DNjZ_5Z$C5%Z6EVvmH4A)8bW>I-ko{IesNeUK-FQ~i(#_3MIuDq#VMgO3?%n?f*-fiyMC8;3+p!LmUVy(s{Pc_5tXo52EIjxS4S5ifBbYrQ
|Me}=niorH9-3YaAPFB8K%!FF9KhxwJYG4BMVCF9WDI+M7^dNgC>15h6dgoGe!>MJD=8aW2)>SMzQZ+I+P}#7m(1h_753e&yT09l69LCpcy+c~bizSqg0Vh7w50N`679h8KG}Fwy)DED*GsJ!*nkp;!Q(HF?+hTO
ELCGv(HZ?!BJh9LEdaxAVHA*UJNLR?4k->jWg$@wxbBwOTSH5q)KRaeMY8|jR{P+Y4QB%8JXwlK+)57|Is26B{MRXHr2WB5i>fl@1ODr*h~=LXQIia5=7ef6tVS;CHJ>R>9?VK}JO<<rfX>D}neO@I8mXvf>%nvX
?tf-88TlC(@uC7?IV7bR+8wASB${&6fneYDh!CX)kM>iK>K?ye1$YdzEaK*rYW$Z@3oTp0BDrmD+x&4ol)VR;RBd)+-2Q0e+HA}nTw&JVipSaS*r!gePIJ>-m96G0_wE;a6;nm)&=3uuCkTT$_hJ=H3!OVhrz@}A
=PeFxH_&M2PJPH9W^;2YEFH-V6tUO7h@n1<YPR{A+c9hbg;ULk0R-l?*3EY-1nsW)R-0D9?!1!E*=QNTmJ>u69}$)TTsmsNayEhH)B~GM12T@<F+FgE)&`K$6C+OvX%+C=7~{~CQ}VOxfRSZx>iYC+Csf0`!TeCN
T~EnZ27IJKn)mX-!4neyJDD@<X}U|y6fZ45*c_0!1=?LsC2u;T?-^sTL>Q&?|GsOok;cW6hK>T9d4D=G3RUDy#!(}L-5;my_%}XsYU~~3tLlw1S5Hg_<~22IWift4m`zqdjB5|eTujl+v?{tV!jJ4bBkEciTm<ne
V__v-SY>9_Cy|nKmZTu&*Urf}x%Haa!K4q@jsxM7RJ23a_;Fof9-R;)0EC{HJUL@mbyDW7>H#T3SwRCKxhPW;AxZj)hVA`?MSD>iuUFWYSb|?>WU7bPs0Ik?^3RLseXf>`Rnnu0$!(e2))}b2?$`ONnN>m;)pukL
JX|0Bm~~k+o&6WBDUD1!F*M_+J8xN0d@-yUw!~Tc{G&hcl>v@|I;8}xMN4s0DL5?k+7pnnUe?!~&5yJDcR=--SaqH5uC0)1a+uVhStT{bUAO}_wB|kERx^9@pmFC7tqdF!a2dI&u{RGw73Sm?Vwju8{X4h8pw0z)
*!s-V^S!)JoJwUASBxTRlEu=#S+w_L<%;1r7m!Rn7Wo#HB(po_d*)tB)X3(T#a^kXo9;!WaYMeX_*yC*KvvhHg;u6<M14$c$$?99O7(`C_P#Zm9lv3TlkCGA&EgJ7(dDUS3@o;3F{f05`o(!|gZeqAR#{yiM5p~*
QETW6gM=Vvl@aGLJEBQ&3hQs^egxu1y(3uRrD1nC=GI`lvf>Z5AH_~c)zL5+(4H%dY?W6aOht_t6S|5i2|WAD0Vriee@!#aucNyuT$lME|8c?cOs#Bv+WoWb){V@OREtJ2(!k){1*{Flra69wVMiH=<S59TRp~eZ
fKmN2H^>^iliI7`cv`8>i4@ebC+|3}c&XS4a#tqx1#5{%;aN{xn#B3GPlg#=Uwo`&M-Z@ZnTHMo^CGx!Rs`fs2!p?f6VElOKb_JO4=yxwgPO03LhW9<oiP45>~X4*I6S1TfhoK?%rIF%KB)5$rJ75+d-;k#v%(o0
sgL6)wN%B3DhcdLnKK7{ZU#nku=X7YHou89^8nTqk}>B95L-O8oF&S{aOdyi1<)<{+zu<x9pvL*$H8ghZ%@DTtkMVsW;>VT7XVQGR!s^?o6O0!K_vXU`&KI4P)C<47!#0xs3K!Bjlrfut-Ukp7Z2-cxPzMA>y)-g
^RVLcjt&uw6ydVZ@cn#H1P>T|f}~=(!{HVHWovvvJxF~zYXafI(g#a`@b%Uez;89`MrScnkxe_GpPD^`JvUSb42-)bJ0oGVXH1@a<~DN(1?KP23Tz1TbTkGjAO6Vex6VimP@QM$LsL9IW*tdAAREpF($Tz-{Ssak
tZI1kTYF!vQrX>r#Q8u8jD{&%T>rB%3~$r3=!?>Lq-4^M<uBo>!<?}f)Z1<9do>2nN-swmgRb1W-d8C_2Lap4y@;0YSQRZlnNxI?!P#YGHR6i|_8)whFSaE`dW?V-cCxjgDNaI?Ac0J*C=y?7q*Q>$`-d{*N5!Z$
kE;wyyy{HA{oK_otkPLD_~y+(QCeOdnO`q=?xH71koe}iUk4}X+`U`0L8T22-sIW5y#T^m75{`Br<DH7{y=MeG(x~agAu@+G)CUE<{hK#eLVhJxQYM9zFwA?3;w$X<i|<~0UTk)#dvHnd)|IpgOwak%Z58ahIUv&
w0i1&;gb@&*tb6sMsj*DjjUGvkL|cye|^#WC3Zu`she<))SG4k{^`~5pBD1(pr}bi&76bIt~RB9Z=^CJCNFB(F>pm#-6HV%>DA#YU+5%EE-iS`seM~rH148~luOt16iFt<44|6v`)}kwzc9;KYTUL6j2+=}OkAgP
EG9Xv3F@Fos}_w6LdVJ4Ocd)#+<HW?llnM!$xijUA)zjfzWYKi)oKUweox_KQ_}4LiqY1_C~mG8@X9et^hrM%d-3@fvi4+pESBXlSqODWos|6%O}#+|rbGCfCqV=DxwCDqZUZH($e&3Hl`Ij7ih_&&5WClBt+$!!
&1@b0nOH7=PsJdqBFevP#eWSKw>DQ}g9o4E*>{uveMk7jG@o2C9r{mro2PKtjKo5v#^#`y8mB!VShdt+P9vc3bRBI0qFujD3!Xt)F&)lf<$|@8@*Mf*I*R?W_c)RfIX}yh>J*+=Ua=qQZyLV|<pXr~v21!^*t9BI
M~1~|4}o($<xH{BX(`oB@=n8h8tJtn9CCbfb~0O<;x+6LbH5qmfs}mQ3^rh+tn3ar%qInk(<^rZopyFoJmVEDgH)jYqRL`)-fGdb3g#+o@A;=uU~;PprtHtR9&lO$1td*=b5R(&9gH>+_C!}A?#8wZd*t*OWO1ps
oV{bV7JC_D?`ZzHoz*&+lzo+u++HV_Ohc`<8%3&4pUR9(Z7bTlFj&!`{%I8;lM@lp*l9_1N$)SO^6Opvy8C-)5S2|5X=ltOA83Z?j;QMOLBMl0OUw9v%(&aMLdq^?@hjba_%aUQj~tbjwNmGS98q5F6xrmuGlF#x
!vLvt)r^_4BbpI`koEiDJW{2%s?S3Pb-WM`=K?Oe7bg!Iut;Q6CF~U&bd23L8vwL;Mi>_%`il8dm?@w#<-t*2%|u@yK-3?bR2s4>684VS!@baGnI4<)+B}w46G#>DRp+p9a>0A4^N+Lv>9(1t|8CdEP<{^93=dW^
w+6en*a!wui6Lct7p7=npfb>PjS|=^kXVu2HB78@E}{?TGz(({^FJl{*^<+T5aZH^#i?)sJLaBUlQe?9zIB-q=UJw7751QQFaL{Fpk8)~DNBbrS*J2OPbaJ5pdeDBlS3x(T3ezr&MtN6b7Ei=o!9)pgK8RXZ43=`
%fUiOnBN4E4KWNJH^-w&-0-yJ7Uxb6zKhQ?mEn8&9t;8^hAMwloh2S@LpFGq#8tcs<^nG*Sy2zkW&{1`<I4&&K0#T)9eW*b+%n)4F}%KOdXW!Jo}PUcfZN~18#6mUDM`>0n#_;G_7#vhm2fDLgQ;n1BQB1fnVl?>
!fFAR>zCw!xjO#x51EgLD{)9uNrOq?WW=#(p5_>_v<=z#4PQn3(PAnvp$7}WB;9n1mI>$e!BX915_aZ4)#_?)T`!M`tTAW7m(-dq;z={}-j%FF463dAGi`m*nK!qg^kFIz9S_9h2e{}J>Cqk=np+-NtgsPHn4}xe
%w|d#ZSRSKkV!l-YC9BxmLt5%lU*CI%wXAZCWsW`*}OKPB>v5<8KH-$`riBB8AxG~8kdl;`_)7wNZz|wn%Sqt@!GN_VC*nq*a3w3-A)FlD{D4DG9MC!e5X_bjWi6QF915y@tv|4=f%a83-Jndn_zVPoWyU1((B^L
w+y@_KUj?a`3u$)RpN!qVD{g;S@Is!>wILd6h>ZVi)r*LQIM<QxQTU^&$B<>Xb}FlJpn7|OLm4cDh!t?Yyj|*a`1ojES_y(Mn_d@sP&);geZKh?!eBeTwYe^mQ8D6TCYkOMuFd9%hMi2VIq&<3vleg!<kk3(Rs*o
_3F&oN`8pO1H8OVr^i0A!c=8{Dv_@x#FXV0{l&|<j?6ZK=CYj`Aw+K#sK<8e&SFHfS7=)^C0;GV{zAuUlD;JSB<Pibhq9Io8r&EtRdl*4+-E=p%ariN0b)0qV4&jV7&?&&#3Of}<2#W4xN%XukGpu`k*k?gwRO#+
Upq=;XVV=Dxb7cjqOVs!L(wLX#y_Yz)UtaRO~N+tSRC29czA_j=}j-}i`dpRXbC<iuq_5UepNW6RmyL-o@W3|)wU^DUW*ShzzMC@w)H00gNm@uwberJ+AWI-dX0QZCeUM?N4ef(rWkJZP*<V*FrRx|J0&WekWd(n
HYyuH#NydA`-q@|2Xd*S1y2#Xqn)gmINQqQ-zR{ofbN{{j={dd2q2J5|C{!E#Upe)Ugft%GHjTXOz9`*(j1ZSRn!hlh{}-)!C{|AqN%lv-<E3mNE@gYeg#&UC`ROUMCEBOl0gMg7Y^3k4uci79QE1t9m||ux0``)
dVt4;E1EMw87Im1=Yd#>x0XucdxzJj%SXCau+yT47YyDR6|nIQWv>jzM*o~=5misuu(TbtjDChmxcveY_9f3ykF)FL_wi!f2r#_#%g0ZknuJ)(5j~CB+R$48Hphnc(|56K+;flg-x_V-#pKEIO3n8n%innV%4}Rs
5Mq<N?KT|B0>k`S(ur&Gfx%&y^I>_a&ncC$vlNlf=IwCtCLMU9MfpHBpDv`0^^R<mR$5QrUR)T#G~2*RHp@HtHQm+HWdrTDfKi$&YTn%P@0Qw{*;y67kB4^U=;GMZw|4o--P8hjog4YdT;a0=OXdVrKD*4IE)r8p
B@<e;F}@GEts*TkvwXQStM#(Dv}7CuoAB>70T4vY75#Q~DkhVM|96rr-pdAp`kQMOu8Gs7m4q!r3&#hf%7$QUH#eT^yu<n(Ve%rH^bh~QnG20=41$itXNf_cLIaC%WghH0#~dW{vZJT+hmViK1I-uhk_Cov$(i%A
>P8oYotrACO6pb25|fa4t!N+17x2KN%%y>IiSm7DcZC#W##?=D4;R~*5R8c$PeIjoV#G=m%xSb_qmfr*b|})fJ0r)ByXcYTP{TsJw{9OkFu2}I6(s?;njBmAW$G>7Ca8_^QovED6ir!xK#b<W95{IV{fW7oZ9rgy
q1N}YoPQRqo6QxD74Z!R-pAC`jjwc62cw`d0+?qN@}*q$Z=F>Tw&`W%guQ!AtoI(vum*|H19`z<G|{)PBZX13(yo?vtY8)nW8hPf{&J#?d^%mEP5T+F#fdF~xPHZ-%!LC!bL*D6^^cIQXf){JdTU0Qs-ob!XqRhk
zh-q^);aG6A9uiKd#B~6-nS|9-?x?-_{d?TuhXt$Bm7vL;f_`>!CuT!^l-X<k9;b0RS9LoSRL>$V$UxzX(EqJ$>7<QN|0%|a_hZqOq#Ch<edqCdD;*W3M4K;vc?aicMB?$2x8L^JIn4Ji0UbDR&%-Sv_B@Ed$wb0
*n!8}#t7ayGV(@lFoys}+-9a3NzZ`2seOOsf4-Fe8+iMm#tqp{{HYK)$3pOI@z<UL`>zhLCuNB(slO8OQJ7M{kOfJg(6xTy0~LNHxc`M<I&4Zf7()A$s>2WAV<k7%kGc!Q_lh9SA&&+8W<F{Z4-GANTCKH(kzzh>
Y-8ARL-7o}CcofCIjXKD90gCeTa?1EC!eEZpaXnCPHEprYBIkL2OJIOwfyRaD^b83D`|z~0~;b^{dCnlpnZb0YmV%wkxix(o0H0=VEn7M#J-X5M>8(EH#VpPlXsWhmzhFcA)Y1+XN*o(>6&?Igze|J4=<@6uYYhP
L93XGb}fyp!;1J|#~Ywwt7Z;LeRgRSDd^YqsX(11gMQs1{yj@$Xm4U`T=qNMOv2+8BU?9PJo_0T)v~>U=@hzfP6Xec3EfYJnrOlk9-oi6COu2?0zUYLHWe4LAw(r*JaB~G06^cBAn#1KI9wGeCOx^Q;V39aj$h>n
{(VXt^4f%qKys1Zm@yn=n-<V%#m&W_DtcKLoVXI_zPk9$4eZ3Z9+~zDjg`KVv_gL@)>bSH(~uhU9qA(U>3X!-ZZx>HvoiQ==}Y&S@wC~)6kY6|<aL^*LRYS@C9^*#tfU(jX3@L;u{HJ5x&dJeWXQ50Xu&9JCkLsO
F6kpU?8(^^YL0i%&{yp4E8DwTnHFLf{`N{+YJF)PyhHgz&EAgo<<c0_gK4Kcorf1r1iP;4@8de-mba-|f6v8(Yc4`>2fgsZ&wUZug$*m7;a+YtB>jIC1Hkbwrn(V#%S}oU_s?K^XJtJIy6#4AJ%x9uumle77kiob
xSo3O5-pp4OGTTpr`i=r1K#I>AGw0yk*2W5-IIWglqfA`momq}#fCH}4`yScT&V!sUz2QsVw1~4KEa*NDv*|yGB`N{|5HM)%>N44VPwkrIQbrKCUXSC^^gB6zv%r6d<l7EtP&&%2O(r}?7-_;>wbCyK(oGMpR^l7
<)rq!Bi=EeIidSdbKt%cVm?qo#$G)6HfdzOPEezR7=3y{t~VuH-f>|M;G{{C1rmvoK8D)u*0`LtvGStF9U7ZevEhAq{9!(93$l2H{bGngPlt{K=2;FxKK=M6(NK0?8$@o>b=9_+2hwvT29#3EX1n<~{5C>F5g#Q#
P|1*G3%{NHU<n`XA<sJ@h&neo1HV1(^(Ctl(xo5ZXg>HBmuU5@RZF-XZaWP3MD=&<qXKXyaY(q5WtFST;+znGhpdyI2WD5c5lg#*9O7p<I7C{ZPlM`&ypmH;;2AM@H5s{!wEv@I4T0~TE4=ei>B#02WrUgbN+tRh
6Fj_1hdfN@Ly$<z@uM~tSk>xD5ue#=!^l`fdH)wa6#U>`*(f>)uK_)@R3D&|I)^$Gx8kxrEIE4FyH~X7UIjZ77Y9|1LT8#)BH3^{ELxj+sLf7AsyQe$35kO~d^aBYZ>4~!LaBvx*YZ@XO#RS}boOMs1g$bkfr}rH
yOvL&R$*P=wIbt{a_*ejY(CWztX0X`sffbw8Wh8hyZLpua70se?U?u`{tZB0px#(KDBGQ+dv3ItaEd>s=pz6<%UWn>VVD96KMC9uCYxNC;ADFeO^|13F$rb_Nw48L*t)%<)$CQ~^+GMtF$n>jVMS}EF+j6d88xwM
SHI;8=&@MWEGgjPye?*|IozP`N%;8QPPuZF=3RfKTabY;saM{_@Z$Qq9)Fc(Od5j|zBJ{cKHE{jxU)hg|2P`&lWSDdL~#{D9Dq&~G)?+rgHf_Tp9pO`k!)$mK!67m&^6?k3_UajePN|`q^aCpKKO^GhX?z0)|TX<
mL-;Dr094@8VxuRj@k7m>nn1uDXP_9ms=R5qlWDjtD*&$<__l094H$>j-5_*W(aFGC*RM-lj9(((;RGq*f3}^gsv>7`uo;(l<!&we6ykmb)e!*)y+5dOH!}EZMfd?-qxel(RZ->T;0w{)Q5nsBt=7+$jzmH4Q1^s
&cMt%Vs&uRu#By4?T;Z`lQ;sRsz{u_iD;A;i^1I}d33{0`~rF%Vh%fO)%S}|X*<pMqV%sQ=w3+`w7{jzj8rTP7g0QBnfxd1^&dpTlf*YN9@hgWbW|`nNO~I#wIj(^Am;aW98?*)Ype~!;JT6M%}$Kuz<#&7L5SiE
^4ZgYkw_Pm^O_9XA!^{7B~ar&t#WQfU3cRgGzgn4LW#%it}^YN4aFqFQ*)d*IB`H$c2?tlheUcSGDMP^x9degWZWb((-*3=MA_r(Yr16ql*R5S9~K>c!XqLk)N4gw%o)FOJt=eITf&naG}he2S_N&y02;KSAZh&~
*Y(l~V9FmNPnLH22*&-$S9n{K^PVSqb?sr#O)n%q0lbl*aac3D^JT<Bs%<z-6w5g6CHm3b6l@!3UB<HRj7@-nksQ;WTl3sP?qEN&@Si3Q(I&>v9vO8+qJ-p|;K7A{Zqb6b6f*IjmcCN?31l@4X%k{)kxhR=B|qG+
^XV609B_|a^q?;S&O%P6xtI%(y=t&xS#iH|0a?e6k>r3%JDTvxSIgjs1eVb`=cig$=}4*gJ!alp{u}Kyt!fdR!wzssMSImY@k}iIZ}psIUB)esWA03Y;qfL7Z5VYkmjwsaeS4$#<B)Q@J7xRBs{ZD5y14S1e%3<N
&2B`^&}-S1h|zAq=|+<#m9s+Zjo=Hiv9uX^mqlTBU+M#1YL7};no$-ryB?q6y1k8tOIzvH(6e%$z0^=NEbZP>n@=_Sx=l?c)!lUpAzQnWn5L0|6$kNvVtS$`*@(+gT2uKh#%e08`8b}j^lui69FIUO#Wf)Ze5d)4
xxKd=BUetm$U|DGJ7Lf2xfLHtG72Zrfr+UQm6C)BziM(3PHi4KH?vO!0HDz?(lRD7Lj_NW{{4wl?*#!37Fh%Un{n=&w2|IODc0RNxU6~~CyTc>Q)%LA)cumzbBsIdFL?reqkPQ!be9Qxe9?J9aTXZp3ZNH}e5xeP
RWb($$z~<E2OSb$hkkS)CpNqQ#HIgw4n-CxZt-L9G(HAp?*uYY-4CmJ7wh5W&C$$j#;zGtk2(JyjfR-!vyk1<PQ+YDIru+scuw{i_a`i<535Dopxas}=_A>XYoGf(9x-hoAmzAlR)|U}>EAj7F~v|xR}~;$Vj{dh
7hoH$P!2gn@FqKA?tnT|!F{dp(*RQJ8ze(Vyw{F-%^PsyH6m9z4xUPB_)CaFTr;O;oZKi=@JwrtXcLQb{YKSxGICFnX6OxRonJ}viuba}b8ll?euSTO(~-&|@=nJ9{OIy-81SRoQX!3)FssgqH3@Nt8MlgZ*G>k{
4lew;e1#ov{C^b+9d4sxVi)k=L6wB%1P`Jg?OF33a_4}xRgmo&8Qjhut@&R@oL&`G-|k7{D7um3u)di4ji(?~k3}jbt}{DRjdymy+eR3<E!tRYLYy<S>a|!7bnzvek5hgN)*hjG1-yv}%%#gEiRk{SnU1`IXmT+`
I2MB`n}?+F!mC~jvj<H^C_f+2r|D&%x#ROOCK#$nEi6L(k7QygtT!poO)g*CUu}O&+AQbl0%)h`&a2rMCJF8{i<?AIMlaf8Z6?CfGa_E2e)S}+k10dWuQJm+&X+|9PzscFM9eif`pC%`dM2w-Mf6MTtg81l6r@A}
l5p8yCB+AOe|8t)YTL6$I|G52F5t*uAs~MYFNV^%n>afTgT2PM*s_RU3<E6(h1t5awlsbVjEi7kSGRvezL3@@sjCjbJ%oFAQX_OZH%>lDnJd~kc{+1~7`e<DJAGyumY4j5N%9>I=J>qO6miTZF@8S~kDUx`z9Tn4
re8+7MSOzicV~T(fRIB3z+)lMFw3bdG>guKn^vC6dIfjYh7!c?Ajf{la0y7KU#qlE-YY&#c?u$}pMB4#GL+==Tb#=fm!N@*^cS!D4eX!K3;nnvS7`Hr2d-r+#ndD4ygnfsND;EY@U$SS1TG)+7alq=2b)i-5=4&z
cp<a{JBsv7syM-oe6;tHAD;)GYu#Dr7|a#=??<pc&aii7AYDhs62*!h>C)vlsGbsYMBMP!L1Om@_3nB%{k)<NeCyuFt22{c5D4nAV%IDlPO~T>gsCoGXjKmJ{u-Fus7;BMoJYXJWjL>PTZ7KP)*_|`u=jOT31xWD
Q;MW?F`l<Q@3KxDS|^$%`?z#<AJnTrr=K?h>)dxJskeoLvMI1nGl<T|wa{fh2JKvv_f8klu*5UzU~oi*v&9$9Ty;SsdRUI~le8kWsuwm1za#%hKWj0i3RchD3W++OZV1$=(ld{5dC@zCA8%?3rPpq|ZPo<kD-WYV
WxJxO*-Xf(%Qd*gN83DyfL*SV08cR)W%Gbh=vnTyqbk$J)DZU9-q!ukm#fCZL-@MhrF1l3-t0hx|9;VVRfy_KTI<+bSToAfrsEqd_8Xzsf^IYB-DRht8|vZ%XS%9cK3h@)uwE7;f#&){*2PaVwuv)$wMQ~+*k+M5
9mOiUE^75_h!fUmgQ6HTWidOQPm1lc7BOprcoOA@_-#*a1IA13|8j(&skl%MFc$LFvJmMMxg=o~4v)L_16orCT`6B9*J|J(ncd!yxWcb4!X>GqS5-G17644pl1#KAh%G00stw&-I?T0Kn_7LyFD;N%aX)`VNdSGM
_kR8?&avYlItb8TNTd&Aw@<d#vl$-XS*&Hp$Muy(8mTP8aiy5Z?Q_%F?`~c-K0i{ev1cbrQ(SqbX}Ro8iFZcF2)0m?Q!|)6M^mK2+B*8lJ~zX()WsE{Gv921*2?iYCvrS)JmOpCHXKQ~UDY#!-gH0bb048)ElL+{
FL{&pozd<0q1l~u(T@;7z0)Q>PsdP7;C|bqWs+MGE7u<$Tk$wyb~wtL6JT}^=FUe(bk<>94;fZ_9v%^nWhQU4*7hHBHaSG{p1ki*B=K6JINA#L@HtW8{*djC0UQClbMK-f@di%?KC=7Esdxe*Ra+%*VmTT}zpgg^
$2y(hO_;9%ho7YtnE|*+mAoe+HKz|HM@k`xCK`@GK-pj&dDu%j^t4p4_?V01_#VPPLIDXaB=o3T^}2~WIbKf8y*(HJy2c~vtc1wk7vL144XG5wlEyj-9QWYn89<%I`hEJ=K_PQ3RIuNaE(t~r<^u?b8rL6U-{($k
zby`Lya+fXKyYS(YczSyMDXCVZRuYp-|4BMU38|Z7Gs&@hAoi*iR+xhB|VFzjd)ZQjV%~A|Kl-v<WI(RywV(lqs$X3nc;&}Eu4x!PeUcwrO!@7XGWn??Vf=Y2sp5$HnFETCzWm(MgR4wUpCWqCIiYFVDHS`BX)EP
TG#al#eJro?_82tr<7%*PQ#c^o6hP<j=4aH$RVLoSAmyTF(iGa+-;G(w}BBCBv-Vcd!^YpHC<pFkR*+`4gEh1D=cZ>TG)Ugy89C7|F|FewhQ{&q*C|YEF@JIkJRX0*)^N0PDE;CQG(3npJ``>81x!q-XGC5-f|qy
*ZHku)pFURw&!8ZbVRP>f7mB7&-<e66<?W)-_2x|dRo?o4y?N@(|W+{$*~kXija7G(Gdfj!u#=@itxTqlM8J}JP$-xDaIe+%eGE91y(O{82OOp962*ifSaZ2o$xZZGEx(k+)P|Q)B@$R++|V1&$-e0;h({eERQdR
Y$o`ZlD#ZbJ=j`J<%mbt?gHLAb8N$sjr5zIz*{<aOTAquK@0WJ1d&K^(Us(9`2`)&<QhJZM6i!Fde)|OWu)Yn@1C~|cIz|hZUvaBu;ARb({Ko*wr*vWZkhx-XXWmC=nhdn9D!0eH}AjpViH5TZ;)3Ia;12cdF$@N
?}16@I4a5eZD$A|Cv5m)5#V;Uaov-Qje5A<6prZ3QO754Bn)q}B(*0t<zb^^%`jVDdNAb!P?{xQYK`>ghRDP%AM&>)qpkIa!aX*b!Gt|WR~1!q27X1ah!vs^Xw-hn%V|5VreVOm6;EWk$-S#hy%nu}p)>Azdu?XG
<QRdMv{r%g9m=7PrJ>#~zqzl+{$cZJ^3ALgbTdMBR_gILiH|JBK3J$GK~rL`jzKwvPq6UQ^+`ewh+Fd?=51LXs<dIAf<q~>KR~MQymWXEw^Fky0BJHqVfid$>)K^_RCu7#X=4!0-InH6qWwC*WN(19i@De7v9G98
K;OD+XBgefdBI)?HciN4`SZT@AT_uLZ<Jp#28dSdcf}jcYOH{9ytW+`!m<Xog;TyKaZ0BD8R7&%a+z(6S?MQ(P<?<^O^bK!4c_VyAFd4a_HjLnM=@*xW3P#3G$Q4KZ}BEwVNb7ZUY^!QsOa!q2N9g&!@F2VLG<{B
$aP?$9-kcL2?s6n67o&Lz+C@g2qS7((M^32b0j;a`xojZh{W?|zOj$`>MQcO$J2loGXu|v3-1@xR1e#Yk#KAWK#Oea@aIq%@;c0I@^O!#_hrA1)<GTWtMLS*zU<uwLLQ!VhQ{g}@z7r@|D=FkStOdUs+8g>3B%}|
`op?C;4+DFPi2#TTyjHK7(5+2)OHIZaK_k(uWEokbUi7N!v2lOX=l!6lW$i`>ta8yDEz`?Pn48m2au{M!^iSOv{yPNjD*y8XZs2#la@5)$)TfgAW{JiS;c2Jh**M3gV{=ioq&u&lug4Vnk@J!O1rmIw_S~2^!|fA
*PlW1EBc$$c{hh?+Q?v=NM`@FG*#|J1M7#(L{~R(Y}A)N>1=nMY{f@fV7c=VZW=yiONe5S(dGSXJz{xN+!7{l^N4TqCwp0%S|FIL;!YFiGBgGr+V*V81&E#p`3<S3E&txMM*J)QPjnc7lb2bC6geBGbh;`h+940s
u^X?3YV;UdIEHm@$Q#p&_wDSf+9zWtYdoZ$T}%%^30Q6(4!7rTZYai9@-)Ucucl;40O885g`XFU%>kq0Gvu5Hj>31NApSXgaL_6ZLU-k5KG{KcD}+0uZRslnapji$?%!?qF9ZG}rQP*zuq~5%)WAb3QM>}iDk-UB
VJ%ZsZUMgsR_ENSl!j@pt3AE;B>*)gA+CZ(T36~gduUh@qlMWsU7Kv~?WzKvW2?Gj6y|;mi<@VN=>t9i+Gaf3Ty^!s&+U$M=98o@{csz_A;^mJZ^!m+R8{hmYFd!oTaSD~{$;w?*sDkn^=+;3KE34B4s+QL5}uKp
6w!8jJ<8$~h^7<i&=9c9tp#XRaF*wbu_o+qgqj_PefA)iD7sZy{hG-OW4O^Z?e3#V3%a1sIc|~;%&jbHcBH(oO^)UW7{JMt@Rq$~YeBkI$^?x_T}WH}oAf}j!O<ffj(u_pIp|SZ@GL4dkdg=8h_|$bU-AxcLr@g2
C2&jRGp~$@mk<lqiCT{`jRsSLLI3FxAsYtVy^vxVqSR9u)}!Ibs9fd#B^gh!K28Whm~5wIxi@=CGJw5WaNV3z8|?!)t{__})gEKibacyhSznnIWV`4iQqkjXm2;CeIFNbU!Dtx|Mx%th$h-6SQs*9vaLBy|=oIiG
BL;ucL-<XP?4wgo_UMo*+zQ!`8`VF37MtjrQ#fgxVive;xC4;yr^_d_&U^JOWO0e#S2zn3{|a;X*niN~Od7tOIL(7@+gv)R({)TP*QrZZkL4Rc3AFsVXzoa|HVAz&ANtfR+BZe48lk_30QT9YzJo!rTB3QH(WEc{
4vYKa15m&U`>itWpZgExN^4d$?6i~aTFnGW$Ad+bq5@@18SlL+G?^(&VK)O8fFBdbes?OgA3!^kCdV6`z{6?<3pyfmMMez@WR|<#G~*#y{ICo(G2C$}X#FPm<OpWkdqx-K7qn#LWr2ZU#Ag!Nzr2ZHhtcxvE-@(s
4-i)?Pu<h}8AtD&ALHL7X@D)~(M`khuJN+gJYP3M|C~%9(v_z!spuKNg7@zhA5w?^fwY?FDbz1P)r)F^CMz0*6hi2y!ZY-Z-^<wP6hPbJ9tXC<hpweB{NlCvOS#Yrf6{Y+5=`LRiO`mMxt&lwZ4!8wI>nC%{nV78
8vM0HdEbXmT!qYTyO31x^%J%2UTm8<b%Q3>4(bhUH%LaY-OakZYC+flS75S>Sz7Gtd=xzfR`{4Xt{WSVT$3uzxtuYmJu8SVCKwyZS9h3iyG2Y_EsCax{d9XeY>=Xv+$VBrk(C5u1Ka-SA-{Xp`_aMMEH9lHJ#9UN
%0nck)!5sx1{wQ3!n9nT$}GNRZg(-o5PUCE!nI&<;v{HUaV=fD6m%)`9<X~4p2YPgUfU)nDBJ3a$}q~t(;Kp6a)>*DFnv`fd*(>tU5^4;K*pW1<%{FoVfz1!Rh?PMitr;2TJi;@cL@W~Q*Ifx6<I^N!ZU%}Cmp`=
RDmLj0%C>lMtru(guHc6#FtCgXd2}3^S^HD$QEF-a!`UtA%8491-50I2&GjMp`N;~=SlWqCI+!DMg(bc(RDGwRWJ`>9Z^arsg5zmog@V0S8}bwFPv-tYSqpBLbi{nVDJ+NkK9jcHgU!Pvem7q=gq@F<ilWQaZehZ
+YquU3+Y$u{<3PAkg7G=*q|{u=uSWZJNI!6Q2<V#R8^x~JSB@ozZWn9E~!9%u1?g7K8xiCPVtGNsjDU3p0%HxjLILt?^YR|v=a}Y3n<sh9!j_i<Se`z3yG%4OK@X`%8Ou;SA*FD^7X@+JOX7S<P=OFE@-aNhq9rC
<49OcL6u}cgR@Qy;je_FR1?VsRu?j0C@fprwBq*w?Q3aKPKcVX3Am7`_1M=Q1|2!V(7(u^fh8TJjs=kRfW*E28CC+=XR%R<I@_P1s}-9yv3i@xezDsXeZI$X5F7+A&zI;YK<hGV_##$uLXRF(v(C)?7+=ac)_5hv
<Cb2TU?cXTrHj^F@<496`hVPRt3bbWB3Fx<sCZN@ROL?!mMaoPI?~k?0F2C^U`OF)9Qpz;mUiduA1M4}Im`nHm>0CF_Zbf+sb8&Q*o)J-`y#SdHX&muAf;n<R>P&GGgLO3y~F9_0y{#~FfG1(GX;gVFQ&EWHh2Tj
V7zBDCM(pIfA)C&c<=mD;Q`@&#-Ij#<NP8Cqg|JXL5iL0;v}`;=x+f|I~Pyf&`$m#2xG<KfMY8xzfr(>W@_;Hpkio-&TRZEv%iCS6F4c85fIx8G&2<~EqC-JjHvXC8lXw`{5J{EMU9&V-kirddi$+2DYOsA$v_;f
0ogRfWVuJGZCY*&tQX=Ys>8R6l2A2?mivgCMl{|YAkiT4XBOp$wL9Tn?YtknW^DdPr^bXx$hjw5o^0*xYEGAPSIODs%u~MNuR-6=H<<DzzUBos`qDa#RDia}E`7YxC2DGs-p0kG=Kr{Q>Xit}%q369;$?TtHv3wH
(aF1}Q>EbtfbnIucmWdoK4n2(4rEZ9f?@#xsk$U6bhzK}Z4>RgnR@qmS3on5a(_1=efQ689%b`7s6JuxPT<s)SOAebF*AEKxi8-_+S!XBmRLtE2fuxZ*iv5{0W!<l0NDRqHgmJq-Z>lK=)yZCP?DePNjXI=jkj-S
a_bu;&FLrd+i4(R6T1V_pjfbPjQB-Nv^Q$>U<~k=rdRAy9D@S!_DFnu(lOOuD8OZKg#k1AylXeI?9->ab-ri-d2VYD3n(qg7^ozh0crYSXj1M*&v->utV}MCUO+JyfaOE5VS@js&nbT=<bwF(6EOl`zl_9s81ii1
^lK-m!6w7hwx?taRsLFRZzKiax~@}N&qCYX)`u+W`dXzr+6Q8ro@c~BM3^83?Lyg6Dg#K*!tkaYQJ|a&5V=SI_uC7z4(mrF^|(hnB;6vxif8x^E)r16L(X#X$Nl6}W3&MXd92ie4gk&ShV&5}A}R+>F!~N+&zGK=
K;V+Dc>&a4(k`2-WbnyMc2?BPZ#jpwTEbevAHX_OX@4f+r7b007XMcS5HdhSKM<B>MiPkrcS~E6g}ciRJ1cOS=?_;MQYru?%Qr#XIf7(2Yl{3kf}~5GxAdH~&rL2g>D5;8h843+Ncs=CVX=L9BFe<1)ISVLQhcWe
EXz&w(2^k5gV@lAEy>%;W0myr9Q86}R`k=0fCRSBJPThMn`v0X?1|quU@#7uO9Y8S!iM5SDD<{BMBCsJaq;IL13_DAH~7&2*!{9VdAmpkoOPFe0y_y83-0Z;nEaegBCdu7F>3o1|MXhSMw!JE^ZRX=ui?b9I3rp%
*=856d_!?L%R{;%a@+P%9q7VQYDSX7@)h5BZKx;X*>_Pv4kHBb8Qkn}OB>c*3~JxHSbJ~xHRtF+0-<DbH<~j4c$@i*g(m?T=K>+rAOCbM)ls62P?-g3@`V@jQp==A#Dl>U`U-g8&NBjKB)%>t)U2(ZWa1(HUPfU8
C%XmS)dn?W%4Ph}$S$M)HoXzXGZVH`A7`m!=i-UDTS$W@IcfGw;rxlB(*C<0&=*No7`^{A24_<{zw*tQW10+X-<qto#1+xm$0JRdO*!s&QyO3(c*dEQ*Whi$-=B=ycsWi>O}!&}S6%$g{sHVf`92Y3$k(6qs8t71
Zo_|n=J%<#P+u=aB8@nbxEcO7H|l+oo6&4PtXF*b5&3QI5yKXg!$LiE!Mzhkx}wom<^%4uv}#j9--P+<N=rGvKZC-23{4+c1z<%YPPc<k64`l>=RcJ-Rng?wuitpGKo4klmblM>;xns!$QQ+WQX0j-_A*V*ML@%o
w$R9DV8D%d2##{i#k3YjJ%FSVm2H!r;r2B<VAnC8lN;}kbkGu!Am<!Yc)EG8kCBQboi}3w)Fm;)$vaCTDUIBV{$ig0Lf1*n(u$O>t7C6WC7W}iqdk!We^dYaM+z#~cj|atr&r?rSb~H)?{UMYj5RN|`1<X&52`Tz
yBqY!(A|>i03jFxi_M0DKVX)~1xMG47V7YY!@ByyuT)=PBZHgrcLt!6z85!w;{Vh%OTIECQpa*KmiZ`_6{peBrj>1_BZhf3FlO8Z`xfuhxUITllJ@^PlFa!duW1$nOa$9D{SwCh0fRh7dj9{!TQ78xn4E4xeU?g~
8~CV#`UHkc#g;`kO23qu*Z4nCpLjSJ*MSzkR6G@WpS}`^3bU>W$)w6H<+AM8{rnxM`mOeB8>L$>#2xOUpb+*k;&?66wRnj82l0Ssp?yW~MS8KY9ixO8&3eAsR_4^cV!qLo(kN$60%!z!0T@+g4#DI(UV>9fFH*`X
rbrVxtE2HXB!3@VbQurvcE-qkGAj6czJ%|5W<KGs>u6EDne$FO#l2y!Tz7Bm@<YDi1NPMPgB)K;F&JJocFG~5=Fh|LCwVr?wjj{7Q~E*gC%3*99%i64aXB$4)m3$+TB0p?&h+*lCCx(pdYFP0qO)_HzKVd})~CXh
V1)M<!t&Ia>5HDNPd!M@-40DIot;nPP>pL)oP>}3M-Pn*E7AE`JU)}D&W0|fgdePG4VRxE#*D402ix}V`3i7EkS;ItOfDavl*PK9qPV#0`3sK)NYLE}D+A>-FG4Iy=C>;aH#KFE=~^ZEy#(W!#4RjGT|uYS*=Ba4
oM?j!Gx4$FLs;ETvJ2|aD1)3?Rra|I_q$U%YPfmDN1QZkD*tA-jcrJ^=V-yP(Pzw|Nph|g2d{3qgqljO0V(I(&X215P0Z~QiX~+Dy#>CI^>emz7o-&m-rFPT{k){5lHQf+0d%+TT2Xjr&uy|)Zu%10cle+345Ii=
_M^}fIe?hTx#|%+U|`H>&}8Xq*D6VgJH4uB7<nrJnT_l#FKyXhkay3C>=cpLN1Q})#0r$+H@b`#;7P3pqyC+mHjBoQseNqY0n3&JLCaup5Ul0-XK9d^sh<m1XGVG(sigJc32}c9*zl(il)3+<06URFg3^CqXWFBA
y*}uPnJy;_@j?Z`*e|)vUo0i;>9*tNL!3%W+nn)C9RgxcZ!+mXZbt<SivjpD@J`DTnrigNu=%D`c#c@*6|cicL{m^0L?~9p|6q8q{zD{!pHlU5(;6hpiQ)ED^{hX|lqatrphezcUm|X0A$&61`jB;N(A`X5V%%LI
9<hz`MWgOaD@FTozfd>9&m4;<OlP$-3C{`NP9>UoEwwQWQKuR8=PcBDpxO__F6<5+Bcs^0UlnHYSeS_=FIj*i#_Vy`bC}wE=WJT&#DmJ~+Ti>VSzL2|phIfIBxRTNk+~G^0s4f3WwYNa5Ch7$0MQCIbU)S_O*oi`
-npDYH@Vsfbcy$=eNH*BL*5xv>*q89Wx6Ft*^`Ve8WAgweb}27%bv~jcl!T%QzT&2WF&wx8vkS8ga$Wzy0hm(R7(lCcrttU6>OqcBIrZT*d?*7kiA>DDtmRdf8^V6=+4B!C~f}uLs_*`oJ*Bq_vSO0OS!5ie`#FJ
H0Sy}-<kJqoUm!^TUy$7O|(X|p%Rch5We9wD`(IP)8;n~tP{~MP^nYZT!L&Fh*T?BASV6VXby`a8;m4NEv^%mws4>`Wi*VZxJXEeZ+gjYsHuk+`p6{Wn<m7wd+3zoqGU(m*<rT?^7B$gUZI00e~`N>qmc8DV<L3|
x1hKE*cuNN?D9m=aa`eLi?+p>$HU^hSY0^yPR9taeSr}-?su_eAd5IrCDLzoQ#Nui7u~B2I7VhSXNem2c-L`T4#hGHVx|_#?TWf)2;cZeRrfE}n87kZBVR+}M8$~A>q^&m^ma}E7e@RCSfni)UwuLL_g%66T4J0<
BC1d3jY~<pRN}qG^H?C|+8ag{vmR$9aktR|*^OyW*2*~EHL__liht?v>QwsCP!yc~d*6&M4iRXZRUV-O18&Yed4`%uqXWSY1<`{!eR}2I&XROgLze}ssYSTn_mU+FmLwAgj!uiiZHkWA>a*9ACI4z>)p<ns>4S~e
SY#P}ZH0$cp$&?)?UCV`I<ThSTR*LZfGjPv9UPg-@EGqskXXD`-=?$0CvQ4%m!eRB&lJ683EnXY3Wu^vHb?fmC5|m)n)am@L*&sx4q$2a%avn{-HD=vnbF8;n9GofJYme(z~YeD3&3eg!wABC4NPyFL4rXC<Q@M}
<Kd8rIb})9c4Q_@;oo1)785)EslfE}KH&J6lh69q;p`Gm$NxjMo?=AbluT4DXSEEM`?*R?C97oURfY>W!UBUmoA>X$YYp+K6Qiop{c1DoO-JzTZxIV8Lstu96~~+H*oZZwyBtbH@!d%-U+9^0^v7?F1;iJNaLQi`
T<9C4vZBx)DREo%LG>1?nRZa|*qF!co~|&-%qb1lSAF7{{H&E?qC5KQ7~lJy0ELBCD96nIn!egS9$j$<*+f^`-jX17R^*){i^Lv8kfQz^#J<Ozl7zh}KAuNd_W4D|`Eh598TiHeSaUcW8#u-dM2H63I}mUcBDsV<
xs74ApQ>n1W>%}6?^BvV**_%aEbyo0gT-7SBnY~pGoVsZ=hEH=m}w0*8{bd+PPuC_d6k12rCT6DVb;T$G5gGbv4B0sbDo+{-Se}Ua5@=95jZOk5l|1dQZUiy&Bi2Mh;TG<a)0PV1fYwBW(WSD`2vqqJ7=6#qw_9!
tg_<D9Txw^U3f6;$H`+7DHfxnUG3*9G&NqqH~u`yW^up`)=U6WXiWNwmFglLijDp8WZ7BGGr9E9d0je1AkUAt1y9mJTMMnwx{Qj>25Rzv-VsvPw1YZdgu5?-Ag#FT_AGk_BR@5M3D@-R^^5q~oycQ6D-J0*BecUY
VC%<&v+xyyrcecsSP&S^N(viNA!(f`R<tE&8LA?a{w|ymwC(4SR`FK%GyDSutAIdwT4^~)6i}`ly!Mn~+b*xx9^r<uWhfQb5utc)`jrG(wGXCmM2${AZFP6DN<xkIg_6ig5U?1MRE-xYTLHb+WjGPA|7t1w{}qrj
>`lHc550I|6{8{+6oX}w!lNe!n>}f$BRQuyr*SQa-QuXTEo2B3ann;?qa~~o;z%<Qa~qGKV`CRBzJW5e_H^)?-sRu)PY2dZCb%~4!%WgsUVG5fF%oHZfRRfD%=ukLJdL~Kgi=#MIe{~12Eharu`k6xQAL3m3MbpM
2ztK1q!<r0qaX*`m-dFdDhV_RHWK-sr`N{0P19OC8rh8M0V?+Sn#Z<-VV+t)8^Pz8>`N>s6+6DkIcX?>+9gUil$465_2y+71Lp7^;e$_sw}<${&e)=#s3*-7Tl|SWMQYYN_;1uKKn}RBS}hGm!kp0ir9_~22Tp2;
qp`0|&(+^1Kk-?{O(vrMWeM(Uaq@6K%AlJg<A$Omo!x(>>_{OOJQfu_%W#Wmu<Cd2XQ~sje+Xxekp+HRH4^!2&=Lo}29)Q23Az$_jR{4^Yp9^axfoHEc+fZ{YDK+)NG$S)+Sh=0Il1HxYFSredeBcmv^>Z-YL0$I
8o8@U(G$daEjFdkK(s!y%@f^5Wh$ruCXQC4ycZz44!nQ{RUh;n%dz_@%-T-848{iYYAq@PI(pa0M3Eil7^5=XI?!^)R5_=mAwhXTa^TVA@1hGIauW{<kn4QNdynSX9^hR+rMX{>ws-sIW#dB<d<1ycUJSlY5zfT`
X$7Kb7!4#CnRdC@rXpI_qoT5Ef~L;t@OL<OT4wdcy}W@v8h)DPGA%J;GJG>+0RO_AYuKR>R+fE4x^{u96~5C7pbH<(DU$9GrBXN+JfOI3=g405$1^<=y*_N9aV>GR5cViJ*bn3ATU*vR;Q&x+<GxVOu8fpS)guE_
^)glcVD)y-w0xUO&2ko7ZC(4lt0J}@ju1}p5m620ss6gf0^I38g)b<{^~l=B&B8VXV%s<%+6jwCBXg6OC<YN<KX!hlb&?pB#?IIrxKZ?)V3cn4EDd@C(^nY&D#*r2e*Ec6{u(*9RM~_NK`1=ZhOuPx=kx9kJBh!K
83?*7@0_-Askpu0k+4awT(2VRBNAT5uQ=h;;acJf-6nOc%n<!*ZuH>P%N}|%%Q%rn4g374-;I$M&iMzW1b}W}Dv>IY1v%UDh8N+eCBq}UWV~l(ILFsVN-_cmts(#yeB&Jtj1XQs)54@0)u7(u+6osbXHTMwJ0?k$
0iGk`sZ&A!)cXe<EgcJ@e~N~=#KIEP=%>e60`K<eE3R#>B>0;%(Q^O;Y&ReQbX|=(n@Fjy;fRGy>x;ktq*PG8$X}i{r{u9}TC5AhW#~F6(!1Kqo?ARYh3iY>hBCqcyoHwFIiSvd(T*xxg)RVxmnjOh21dwnrpzv2
V{!S4LnH{wR+YuDNR}X!<at+bWj{-t!R0pf2slGhhWPt-H!%P*jXvzu`g-<aKV7Gk=n{FC0bjR&Ye^pYB+_gsKMXTF#c%gFSu(K{i<tQpji5bWvVOw7LFAM+{N&%km}I(wsJ9+hYb$Rf$;K?{^=Gc;EF{LhlR6BL
XQ7xy$s!R+V>EOS^b&z$!gL8!Rl0>SA=>8$w#PK|6)>KOIfXHzuRh~Dc)qNgC=+PX3B2?hiNQY=mF$O;ep_61A0r&BA`{JgGL$91UmZ02*-bHTK)#HM+H@obxq`tfwL+aq&Ij--aJhC1N4F;DLqAE1nYnr+zvvlq
+qejUugyN@u^MYIfP>{F0g_2*TD8yM?p{nluY-J}!5gl(6n;x4z{V-_s757Vjc5B!vQYFSB@&#Tdwn?*)7|d!SbjC>U!CNDiyAY2!wS(#!N+-Ok-R2e%UPfNB+IOp$xLNRzt_t2{fwG9xjLYX4H~GdbXHD6qk<oE
pFBN`mDs4K@J5VCNvS8@t{6K$z;9%dVs*CXZyZimQI^o;lNxN;f^KUaSU9w;aFY%yG2SPO#*O4tx$To$B(CPvKzocd>5UibJh)DJ4F~$MfS^NA-67PR2@$QIUjB-^4}YarTPP(u4POsvE2hW%I!6)o`ifY9T657V
)E36M`bt~Ar;lU?qH{Y5`ud;3g7}wPlhw7OU<l|u{OUu9K1e3WvE!nQvvY@u8oMUQaDLyq!C$9rLnC9H=6AT}5tU6#y=htPxsLT|2YNo&&8^2sOl@8+JG?DFc~>^3M-`z(3uU7?n1Nm(vj*L`u+Qfpyhu;Sr|`N1
wPcK`^^alm4hJ<y#r5N)u1}l3dL?#s<D$r?EGFLMYTy&msdHEr{DdLzesv*5h4W8USKF#@2hDjd49~4OiUt&g8oFJmVQ!gSH3)8-PKq{`v%h^XLG8~MeM;tF5ND04&95Nq<hw}G`gkjzIX{_+eyL)UBv~?CZQ}<M
>k$S6dzo4k1W0a@!wzw(SQ=*X55eZiAHTZil_LBRJZD?pSMtQ7s@$vx9gD665B@A)ZU2D&-04j!dXK9O?>Ic9meRoPW)!`a)hmYBgDBRx)W**@K?U<kgYgQ0+lS}f87PnWkg0#WFxD&~U4*m?7%$Y|oQ*hF5fFn~
x-goC{tF=5!6Zw_q=GW9(+~Uv0ou|<d4^WW9bzZP;!;^^=%_+7H8)Z!+(-G@Lt`FeBT`ZI&}%8oJ1vJD=lyrzw%e)i|Hryhr)3c%|4%r?oU-9~KM-H?3?K8TO{?W#il1-p+9Sy(%wi?<o70T8srTWpkY+S~j4TPP
h~dzr4L#JH;=RXGA_7o7B68t?p=dd@Q^zUE`z&IA8F~pdfyVtiB}3D}=#)-e)APB0_*<twrTn{oQC^=;-|g#?J*Y^COeu47e+(jv8<jd5?h}mjx`|SobsjNE^Q=V!BgLrdT?q_R7u3J%YIN6HhCz7-WCNXzDDQrn
RlwA6gr}pGFs&R_a_~A}aY6k7m)&)F4$6JIwO8v*{VuE>)e2w#V2;6IDLxYo%qWDcyjevX-No^FvD481+K_6$DL`<iBJ{51-Z4I;Q80)I>iVQEH}LOh>U-YnCrMz+$1g5Ym;az)e!nFB_hdCaZQAKEyoWn3!BT4*
aahtg-BK}aHAB$S?c0y#JFS>V9zzK2F9n&WyKzB^EFl`$Vd#Lm2<R~wfqygXIov+Pfzatz=tKJN)mo`9rQT6dP}AwxV-zt`m8D@Z_rUn^R}KjMa}pr_%=!Qr{YZOlB(iXJF#QH9w{uD=LY;)%-NPkxb$y$wm{h*T
8r|wqRZecq%AJ9l&!-%kAQa%YHmYbEAJlCb&++lp&CSl3;|qPwRHh>(%Neejn5Xd^z{dY#e-PwA639@9EyQYPK5--7x*C(;S{0!qu7QEzQ68UOzmLw%!iRaY5rg~`0TG&e3@Ug*C2zW}STrQ|graxLia7CSeCL2>
S|zsFf4I<qc$tEMn9?UdY6S4!!~xMztE5fnA`KB%{GX~YIMui%1}mDemF;i{rDY%38uM=JQRJFM-SSUUoheVCn$^dW$VUaE&25(YvtLS3L<aWlfCM?M`s1^aB%qyON{O4KLV}KIE>py*qadSX^!rIMM+aK{XNm#Y
P&Ekr?do^JSWdHHEZKm~PhbF}OJNk+0_oot{9W(Aj?pd3*!MqmN_ZuO!e;k}5A5OQs@q`+n8b%1P>9J9qnGzsi$sOOJ|6y-{tQ{dM1qWha%XpClhZJ2#rX39dlM%URhNPBY#kQVuVBN{tm?qQL`C(I5J57j<^^|F
;o2fFTNj^jM8C6k17J!b_1tG=?T!K!dab2)-{5(`%6I=`#v;3+lC&pEuoqb*s<$~2oDA-<&%(ypU}?M_m`@qF^mEgn*qaro(Y2s-iEcf&2HT(%rdg*`jJ<C~9b-#R_~Lqo`Px>?NAgonL>OwXwn^P0!g9pQ*^e6G
?`9oI_yhtj{)^y@BR~`R=;?>MP%8;CexL>|z_CHd)wj??<P82FZLZxU##Sd)NcH)$y^QrcGeemp{CH{V=aHbssA%`3DkPh!71BYW87~bYjpG$D-o@^>veh^TEdSEH1Vr|DutPZxd;7w&8<1q*)?qp&H?ggQpwkqo
MK?6bRBlW-5f)tBnMB>IA^^R_Gt1vZUssbe>j`|xcccx%7ROCfaZ?ZX=eK$<5$4!Nl0TtB9R=qA%2RM}fIh|pNMKFei7-;R-jcp4bqKaDtn<~B5-%pv#LhOil`#zp30v);AM$|z2ulvTmZ}bYS<;|F_=_O=T+xZF
%@lq(>!*(OMoUoq()ZZdgJqMzkkJL)bWoi|CHMP+4(+D+ax4qhdak;ve9E+34@dlJOZ_t-wc41j_RLlxnKwU|V8BnU%5Z<+4wT1y)&I~{A7&Sty^>yFLxs2p7e+n=a*{1;j_Qc~)czNyK7EpcSf$bIq8XR;wpd?4
9^dD%u6$;15aYsA6lfkl7zlud<lg~sI(Ybz`w;rG)w388F}cedZ&w$tZTP9c|9$YBwmz4x2*v5+mG++D@K`=T3~TqQgdZ6MvKN}y&OTtE%sb&(+HSO{_reOQ_y6cl=74B?il9zo4isi!#W`xe3O83ePa2?r@6_`<
#p{QUs&^;YB!`C5Nh2Vn3@z1~2lm`GUa??66YKG01Z<bctB^j~Wezb4GEkB;#56w33`0f}EKn4{v-fDGw93HOa66QhwoL?7RIwUtxag|_lNT644<L5C)xVMAMi5WVdC*~w>}aE`YfB-gbBEl1s*dfu09G+CsHo~L
Ie+E<tZ@$D|0N$*R2mL!Lrl|#u7T6=aND;K!zIXv+>)4!sb_pzZaVx%5T4z-W@mI$#A1TSfyPWhO1|(-N(t$>+1r{RM*4AN{%c_Bf=cB)O{R1mn!vyWwlk^6o6X2STrSB-?$-gUQb$dp9SKpXSL}bH0Nmho&XOe0
nQx!&I9hYr1uToK`j(sIsW`VrnjQD|*1^<sK(mQp4E>Jw`67ATLT5s5`Yf}+S0#%17ByiXwalALH=IiTVAf<-;mD2H5`<s4S`=1Gg@hf3#6ljorsr6A_FWV8qM`5FRb)m{6N)2&xLzo-38I95X?!d^Z5~{Z9mI7D
nGUSh;Z{ZDP@`<udPVK?HzeKx0342A30X@YJoqQThjc%7_W%=-G;!fTHNOuCSKvXN*qD=p`ylX_s3(T7NSR%|i$<cF{j$X-?(+Hb047pS|B$sJe^JH6VmPr)Ej*a_t*8fb6S#Gh?WrL0H~!~maOgjO)JLG3w*Rw&
>~?WW5ke%>lQPjDcY+I9O!|g!{k2+0y%#>YMQd}s5Af-Mx(dOMZBaI44lrPEtrf8NOCMqyWH$PX50AtU@Q*{W-uKv2@?eVozW$@UCoXxg?>HlYRfa=|E&L{1q4wyKNZfr=TaA2?ZuEf3HZ!bGP;<XHo3GX8=qXCE
RCJ4gj|E;Uu$#*_gt*HgO@Rf%$Qm@6cY*PaIV`kDh2i~!DSHn@Lp1mOs%CxpXD4Kh0dI*AK}Dnfdqa(lYEf7L!64!GV@}TxI5=d5o7H!(Q-Jf6OH)^VlyDXJ^(h=JVDbU7C^iZSe5wysj<UR^YjHJwVAz1uv&8Ew
@)1W=_WlcwRfGI-iH3J3L-Z7P7HQ8ylRyDCyA_vnCw)Fs=}Lnka?pe<9o05Z5+95PyI@on37C^=H}r@tC51xc9zyEL*h#ZrL|P_gk_ZVt)y&fX73XDHr}fdq2iW+$o9URv()oHpS=3=~oH{Dz*MV(rN(%E2)G80v
kyn8Z@8aJ5H`CdT9hR<ILMokBYTd~(RdlozNM0diVrE@xE?Kfa-@*o!YT}FI_mio_5gY^7QDi@%(pQSwS%MMJ;F5ep15GfUaz?YH#VN>*WQpQ$-XL&plf}k`>@ejOvDqV-X!7Ke*f0{~F=eTPdddv8bLR-&7E`Q^
Sq(am01|ffLTvC1ta%UFV>bb!7bo!c(FmROA3W7E=(V)oArPZ5qCt<qr<fQ({(mC3#`AMkR4L!%L94Y4KAF4ss4`lCIC~0I0RUO&nGsXC)<)hUpn~9>R2toD?AED})C@9nqq2$OuYk%Ay*TT~eq~Q;9LZ3ZYt$$h
qsfv;VGTzC9#k5?ed#A${v^KQqZq`aX}gC*@W+zm)#@vxR=(D)uFrQPiT<!uX2eSsDxY;hiygk#H&Ap~0ZK&qYydsxawMa+G4|{KB)QRcS=1<mo3<6!2jo%Au!3lx!P7~gpj|<US-KHq!2sD#G$cLZ2tR%Z#s^G+
3eVQRN^kY$SBps(iL)J?_{e^d0)3_1`T+4s&3^8&F`^Rkf4VYv<`JoJD^^%h^W=s2^P}iOczfzSu*FzkWWwt%4Z$t6fcJ;u4h-Yo_y3Z43)leXO`;?BSZ;)fTxOEnw&Bks${Jc43|c8#Xar;w)HMHj-u4;QM2aC#
71_AE0@_*FzY<$M>qSn*+5KN{?dsii)7ttctdG7N@!D27P2g62qfo}gM%R8=t+%lQ>{dIcL)f=+8cNWWu-KQ(YmQJ#^Yf3g_yA^KI36BWM!cdDK`2u<r&gMZ58z%Er;5?&gz19-OoIXa@#k!D;ZG68_q3m_vC>05
j~v_fcmEeQO9UF3d}8V^?bvh7_ZE7v_0IcWIRc^hqI{_4e^y0KVWyhbusx{Fhi670k~MAyCFA_l0kHID!nU3a)&p>wTY|RzS~RgG+~wc9iUZortAtGJK!B#B!{p0{dBw3v1G@rvr&(NhR8=&++v+vSGgP)=+`D4E
(fStRN_m_9-i)1-kg`5ES95FMR@GCivc*SmqrKgAP>b^W-ow?+gpq$HA|4+Tx)YIe#t7a<(P+pl<PjN^_~{zWDJn-!Qg*m@hk-vkPaLdd>NTVlk4ElQWJJOy?3gyHOKho6r2BpYGEsT2n-BuOu?Mh$VfBjhWV0Iq
;@?2optaph?k;Cys+-utHnOdkl`>F6n6fr#*EzI0yrFl$Df{D4aLc9y5Zbj|wQPx0nYLPk_ZoqQQ7Slha|n1s9*P(Xyaj5=pw6nK?Yjag`M83lcF$Yl0W<IxY+t;Emsw?ki=pynOd%YxOmIfpW$%Yb?@>%y?Nj<B
$s-tmw~Nk1;wR#dO^$7w|9y`;PSN6qpHYH~i{igDqV{(OgbYM{%ve)d9!`HGb?$Rvai6+kYVHgCFT-<hL2FnALW{~N{@yc@;zZh%0CupscbUIch+|Vw#LZSMy!vMyVzKt<sLLv~6m2?g3E-w<VuRI*-J!+lzgo^!
3Cpd*X?!b9g-R7hGqzkqqn_}Hdh(boQq2pT#|X6PV(Hf`9~A83pp~Tb>bW(&F^8;eGq-$|TzAltrBk{(qc06wIKz=H^H^MOZM-Ky<W65<#VfCooAm$;D;mTTfU#VIi<UzHgcJ8<n>4BWw{2Io^LbcNu`mB_G=axm
)^THm&Sv{dK^b3tOB=sr$?Dv6aFRDVo#@vZG#l*vDV!Z7J^Q?3=sHfUwh$nTEblHxBg-3lhph_Meyc8o%P1NyAe<-A8WM-_MEcK2(dsD$QBX3~IydX5imoB_gnSrfXL~M;;#{OFZ|75<Tlff@R2ipS%2m87th#~i
F$AvF7=kd<9N>z(nE_Ggm$j}|zb8x;;um?ME%^Q7`Ws6dD2*Xr`XO$9oQS$GF?#-fG>B|jAL{2ROOxA$YNvs;b_=Rg!TDBw++GIp_}W(cSaJ(LjwdDGQ1e#}G{FNGs8QglIAc-9{!KQ~XiZS;V!`0r0YAmZoD$DS
f0>_n8L$rf9ZE>i*=5K)*U9*zH*c-X7QJ@ZIp)TirucpKO^*m^y@!E6ae(<}{*9iCs6O+FhUS9kTp>+P4HWdajFD!HM$@$j3@e{JS1&n&gc|DmZM3*?mGoR@!!SL=S~bV=jE7jjBqYf!W3p8#7cMDqN1_NRsroMS
d)E{3op4iNA2;R{rCPzJPH-w+U%*n;#Wjf?^Li5B!L8~1^~Ji*AUou)Va9$IU|D$*f@6Dl(uh94RP4!_J+Pgv>cnCRFB9C(_8h-oKl<V*KFm7P9fCmkySM*ckPAd=<&#;u8buo&xWtAVSerH5DMU#z)b7maH$SEw
&?4@{JW&Z&f^lqnbZsJ6y^FtUZmRC3I)$ve<*d3X?e&dAwNyYhTdgj6;FkK}8+}OKH%<r^nDkK?O@pUY5Tk8*zk!(@X0B&_KMN!h9s{uvDOKV_(G&|9imqxl4ny(oMA<i0Wrqv5DIitI{oJL?ICPN?EIIm`GfJ8x
yI~`rC|7xM8WGZ8^VRMW07$K$_W!HvF<Y4V7D-mW;<ft{kE2bo-Ss8-C={LXg|)Se`;Q0oN5~8$E*X|IotBSqZbU5ytiR|==+;{1>dgl1JKPnbc^fG$U|+dR^XXxL@j+UOvd(xTdN~Hzt=Hiz-i1<Lq*ie7!8%g2
ipM(!Fy4VUYSOFPo`xtYUx_VH&waSHeB2hDD<&ysbvi(obIM4-uZT19i6so$Xi`Q-GO^Z97)qbCLt?{r`WQ0%r<auQxS)@*j(2*+wFOBAszDPK)+RA}%UI}GT?c4`h|5BxQ9vEbmxXK=|I4eAS1BOK1oZp&YRk)=
DU!q9cMfyDkRARH?pBR+_=&X#CDyWR=#jYUXlCl`g@BluBF!pT+2-e4PJ@U~<9#s@nC<N1`M^YWMe+NHSzK}gt_`TTPL9{<Ob#~hP|!^yD=@-3toREsmB*!SZ7C?GfMk3SiHv__*Pe3LsVb!XA^IWDKG9?>Yrh?$
f-Yq+i$8Djo(@d8kHst0Er)4V!>4H&&_YI=qz=gqh9S9xsZccdf42lj__T3Aax4#s0CL>Ulg8viH5BXTPI}|R_a6bVAec+&FL$2TU649z^1_|B`7Tl#l(J~>ZDkgTWk`JDz|L?uUa(a|UOia6kD-NAm&?RbSnqd|
f9*pE&_?E(ArD|x(KSC8lW_=HcyV}cR^tcZ8dc0c7;uY~?qr~*_6HD{Yl6<u%7?aRQN%?z78XV}Q=)nb6^=SB#ST*nav{%H%**HVv4Ss<C0%|JQjf0YxH^w#Lso#UF!~cWde8wf4Vx#fK_b$+^8PrA5YpqN6Uz%>
O7T$SC>AEMlBqf%Kx8tra<l*&xoxl*kNdOmqaIFSX8pnFudGstFEykVm&XV(m>KiV%sj7&geBdh8gsL|6u0r?9lXRxxB)yUZn#XUWG`vup=|lls-Fek6x=lQqTx34buF9-nB{2FOk0p8*;&jVRw8lDjxbl3R>57+
1^tAh&*97k^X~ysv}o2#1u9{`_Mk)6V`a5}j;vNRU7_uqAsNbTEv3gkg3o4{FWMEaUh#tDp7}UYslexo7>G-8Z;E#FUpi>iiKfwBoVPYKGfc<`+O|1IPXxBtbR?E>0VyyeOkAGym48vsk}e`SgOLDCSOXQWUIq{{
wmw>yId$nZe<i>GV|U;5!#j)PYM?6fW%4@0gll<-wWXv0-9_$VD4m~h2nPT%U?&G>EcYgyHlhJ#P*mwBebk^xGnespz(6XLe$bQqiJY(?2>OjC3&8}1&W5rwe3ikT_p>i?h#4%IC_#Fxq#`PA3@(SsC86OEkYS-u
i|-bx+)`fBfEM%9FV4cHwmrlJ$-JCU+u*e9Xluiy5tDSb_)%%*5+(lHVQnB?B6A=Z@bjN8i4})O#v7nac3OJn@B*}8_Pm4G%gUsCk=Wx}k@}M(&7%CnRr#0{&NJl%sto(dDE4@Z>xNMA<&UC{O2XvCh6X);<CtG%
80t>#f<x<dEWVbei<6O9ubt8^Mu$jk)LQ5Yl;=FHr(F_YIpRpq{1v<Gr*r~P$Qkzn<i&J%;sge$Q)o|7u`ioang<FtTu-T*{epO)_K!zUywxoG<V^|43-Wg)kS&OC^`#bZYs%c9{+MaEKSC+P?!psABf#w507ZM7
>cgninpFZn;ef;&+P_O3S;z`x83E8|7$;x&|Blgu_A^FW32wOh&*?s#TdBh(Of+ZUn`_yS&#E++&|mb3*#K47&(ZT^t|Odr?2$<gf;*8^A13UJCc<(xe=e~vQD6ZW!}eu+4f9)ZKdxIq>WTT~MX<W2qRf~tMb~F~
OQ!K5%`9P1h~vK}Kvl68GW5vx#2UA|gr~ScZX6+(cv?=MCK5>K))gz`mz(pnR$3}@KTWb)nTgBtsOwt!rNC%c4ND%1fhpSq58p|D0dj?uTmpAdpb37I@)fcz5!VIono4IuX0T0XUEC+@^Mox?6+vf9NSKrI&UTN}
jpZXrTS`HLAb+aQA@aFo|8D()!$)&9b*sWoz`77q>rU-W!^#BHCP4-93hOzbAOe%AxkCNsDofT$4f(;fx^JvjS4BkLb$0D_4Oc}G8wkR*pN$kC8A_I7Sr;jTjdv2O0p||5Vs4ehWohkDgAlcsFxMV~Afd(Rto!6%
#%5zKTfz`uMEp!~?f06;_1>KSZ=vhptUy|G%U1hs%d#%@xei5m6&jG!)J-0R1y!uYJ=R(kIp2MA{MBMmA7e%phkyZ5TUvB_a7%wy*VZN*8UI2t8B1c-PSYyXUO2<{iA)LrW$%pol2!S5qA?4?Lr@I<)!o?#B=HEl
5IyJAlWz%I$9-=JEMEw49|eEhb!1^|%FrKcPI`wjz$&_XiQHYIx51GG4PAqMW!GTT!NU(LJ1NKN8!NhYj21CDxdRI-y>DOl1lgxIIDBY1WWZt5&R9`RJ^YLQ3?NRldXXYgWuH6=QN2*=sIXq^PmhT0_ALc1A4Gdz
S61d)@k+B~FpW#u2P(KhV4Gh9n^;9t8IBsF*zw$l3gqSVtUnq^aYKkGf+}n2E#PWK@`BmgjM4@p5(DQ4Y#*jcDNB%>4`rc;ZG9}hw4@$J>T1!PYuNlnbHT^-N|7$s^sVc+UO12{9H5~tFG*)EKZ$c9?unQnROf3y
Lf6aT$!$DveOYoX=`1ol*_k1M`{w81H4af&F>$eaay`@dduZWt!xdx9khIY38%{)^e-36ZDP-X>-~tY)<=>s{s+5?{CO@sF8x^jb4pTM=M~I*|??aw7rYcENTLk8m{K^-<?vT<J8A`_`yA`qreC~QUkF4y-t)mk_
t7xdiGq^?0rYrPq4EB#@8X^qsWFxXH?X5M>mLC)xP8w&iI?Jy3-zMEe*_&dX4{a>hDzfkD!YuK2CV47Hsp5ENSE#YGB7yAwi4nK<ydmDhM@sNg*iqeBr_DWH8A8ndg=giamA43d>|%=9)B@$=BMA!<V;Y&)Gl|Z4
p4D}0$x&}lS8t2r#Y9cQRX}Dv+*rZesXh*TPz4Is<UNv^)-3$A^4l2sNShY)Y2s64(;{G{E*TZ_Y-QO+ReDe_KMc)rX_|ZTiz_2wFET$!%k6y-0JZ>D>-<<GJp!j9b{6)OD@Xt@-CYy5yxe-BL4puoC^{O|Yva#*
*B!M|2)d<0QPH+k_}`dy)eh+bhTN!6g#;qgkDtnd+<&#R8J@_Ii+B8$DQL1j9s=4$t?#o1!g@Xq2h<8f)4;i`{(CnAwmfxTu>{lgio_jjH2cS^T#+gmSF7&lv=yn@MxKR=I1*vU>s6kv)NRp;`>YzmL$E$0yo!ta
!K98y!bU7#Jl$8?!WLxdEJp`VqK1e3U{&~Tb)j_AR|!Esv#1QMdT=>-8PKil6f3d7o`j_=4ZGh;JeDULCEoi|?ao-O)lKYvDhWW?45>0^o#Fnom!zAxApkwV3riRx?KM)3cS^V5{yG32siii`<fD#pjtFoSHGRAa
eEx&3%mWXo<w}>IY}Yt}!_-jnSIO(`^frUB9-Equ`Mw#lL(`S*o!9Rz@OZTdHX&3b!9eAOO(n?U|Hy9{H+E~N+<RlJEFS3-i;x*#F#hozMqu}cZZnoIr$kFSJ|;ql<ja>8K>IDA*&aKJuK4K#u^5+Ot2+UW+$Wk?
<=og~^hP}{(1K?&Vr`X-#e_gpD%4eL7!01(q%bHU`WjKNZ!v*rgF;fpJ3{#Zu$lN258^8}h(sZxHECLi$HXT$DC|cU^roj)Z{yi9jHavvG}KSUX}2H&0TyWuKi8WtM8;d4(yev3y^TCGiMAyTre`gwdmjgfQ?T)J
y?bjj#D7jT#vq=n>!!|fwg88IWG)?lOaM20neiHsC7fx)QG~wf%tN4@0O9U#5C8K2+T0MZEL?23T0W>~pSS6yPwEhMZF4X8E~<R#Qur{btHo~dePv^~$Mw%D*s&x*&`6>}prE7?3l{aQS!0=7H8pE^wNc>A&Y{df
=odSRw$E3RNWb_%5c7ISMZJ{h&e#4qh-!N?T}Y5hNVn*L$K?U)13}zR!U6cn*WG%B5cr_dFr$gDohWo>zbNHqe^+;~FGQOa+sQ5m%~5|Xe{d{^aemoa*XL)e_v6!;0^7+6^@a=|$wTB+>b`cb*9~ho$0gv3q$5fO
!%v%&KaxcyoJDA$?<2)ShFE4-FC7Y}t5i{sxWNaZ7#1<j9A-R7p}yOLv)En)psmE8l<XE|ik`Ijs{66&6;QIJ@uJ)MUfrVTWLE|SFOj&L+};f&B@JW8S%OMVKaRi0(jlx6_7?~5H3rfk0Xk>9j|1ra6bA^;&(Chg
_e*{ppIlPeq`bGJW$S8UQ(v~7rGWhF9W|`vBHDu58%&2M>%6}_pyqoY2Yg8}@@d_Z8dlR2(0=DiTk)ZbGBT;;7K}KoQgznwwECjNx4)N8M0qK<jg;)h7dGPzE-#TaDucWhX<fVQa$|nKwrZ>X=O3#T>m2~&%y$^n
<GiVEK&X}XYhIlbi8o{tx?fj$%u5lwWNv`&bHyz0>Ah8jPzM|Gj$^;}2GBz=;PKSp(w9?h-FWR!JdZqO6F<qnh<ww#ztu$2%0OA%BO3WWw`vvKsf?;MQi<nfDm*}BGR`nv4eHI^d*@{Y#=)N{R*Lq!aqk081Y4e$
R1ZkQZH7*{W5ajN5p+b9J^2!gweO@}L7eJ;uql(Z73M~Wt%3L$=bE5`u&3T`wrPy-wwDkxS#K|4no2m<WRKk>DGoOGie|LZs!W7|TrRNJTGxwl=A;2^<<l0>IJAw2K+H~%>SbU3Iyp}lWJ0`I4~jxpTBN7^>Y+^&
CLNsBau5KU%eITz9{tUS%${9>iNIQ_vYL3zYXxzXpyaMOlrHF9<+e05@4VCY4yL%ljU^#Z(Hy$~>n(||%ZPFqebV)I11!aG?k%F~YG%PS!BAtra(2=8cd!j~e(U?n#=8>c=i37AJzp!*Fx?Ic0eK@fa7wCeHEBcY
NJvL?ex9e^S4x3hgh$_}SF%#9<zTOm5oj)d+jT3Z1ZqbX@l)JM5@e`Af30=+Hj-twJ+94gs)hGS#}Es&Z15}W)UYNG39Y_&sA%NP6e>bVNRHD3;oeTwb)R<@b8blf<h)c-=0e{;FTJ^bCF^+JaMXHbFl7`myXD4J
vfGgM;y?x?4s+GHP!SCajRsa_bBJXcW|zLN4v><4wq1d}qJq&%S=*OgcNGQ9Sk+Pnz}_^?u~^ESgBLSSeE&LQ&FH*D=`)_5j}ad1c{jk95KiXm6z4sO(D&+~(8p$ED@;*|5wWajmCTCx9wCHguSYZQrOkpCz=0f(
k%1l}5*{Ts?z723ile+v9?%DO#Gte_&q+<sQ|lo?{-tEoZ24w9`MX}cc7p7@>J&3*nYO2MPy@jJwxtobZqEiv4x(G~Hvh|qeEIO34sJ20wbn6?W-Ol@#kd#2*ySNIglM0@Y5*a-k__O=Q6zoUQU%Ohf>z*`d*?e~
jU(VEbo}D24Sd>vnFonJ)nJri`dUrOk0@!X)8V`CP=$I<469-`X9B^ar?%D6>Jdx?tuhqt-}4Sja9%RB4N)M9=On{&p-+aiW>Aa6rgwW2@2fGZjR;Soqe~VxtlOR31Hh?3TIq`~X56=3{59VQIW@qg_Ro8*4jg>Z
^=;c~d@MJ>>6aoZ==Jf*d`XyooUpAN_xN|4ZR2nPqkZWqBIZBdY40|!B~-1gHw;Mo>t6qvpDg*T!ndJ#9)F+DaoN#LtFvR^M!)mJ?7Y(xL>wQVsBC8RQ}@dXo^q7u&c3)9YtOlKb3dt}Zoi(ijQ3{$4<jd49P-ew
9?64;4pMUY8voTUgmqSkhJx#RMBx1PqNJt9EJTa5|K%AxHAmX)J*8KZkAIu*+MZb9kzYK|1Q!h)V^#P;AO%JCof8x>Z-`nvQoIjjDwc>6l(Nppy}|Q5+|DUE2=|fKh&qFEf<>CDHc}5Yq-Fcv<QV~}$2>w~$u@wt
t=Jo50voMwQ#jH3j2R23?z~wI#38<SD0Y;aCl`veWhaCCWrt59M_VV*O=28^Ony8I8<)H&PqaR)M{4P`3beF=^`tKJln;uGN%Wv$Xt-SljZsT$eP)*`e$!nIuAoalei-#oU+;sH+FsVEZheJ`lVdEAz=u)A@PnD^
V`@G1o@yy@_z$!n??w%kG%^%z&#fP2BO~K|zVM7rZSjm9DK05~p#i#__`@qd?Em{YM~_BWz{@M&L6*hpwbZ*Nf_>Lt)!5w=srUNuf>9jGawkR1Is_8iApE__o3Lo_>cExsp0zp?JI9pbaFW*#B7gV&4?uk>L2|Es
2j-Uyu4kp)I%Y=Rese{`GT{LawW_VX?TA<N|D}(f$ELf;DxS9}1;sD7x-FEI3Y*WEZ^|4q+*zb7P78BG7*Gjp1Vw1cqHX{ocA;Wp*qI|07fKQ5`hk)E!}cwud+Kx2<7+TwUR|?DhL<8fjv99ro;>;h7J{E7pP0Xe
m}PS#^SS{<d3TNKHKgSL-+XZl6E2$z`8%c?DAL1#Zs$2P0ugwPRcCzU0<3iLzN(#$foD1>>KOsXdg^5^5d~Bz8c8x7zm0))DS$;K7J}I0-CD7+inuFvRr*8km9Sjt{~19nf-#;BnC1$fBb|35)FU*6tbhi{d+07x
nAIcH+W6OW{@W0;KV7Un80`2Xp~fHTzduA1zJO}h(tYoTWiuscP>%_2pz7kfIlX{7G&*;1TCW9NkI4M+K40a<F`ll@ARK(F3$(E6cAK*ZKIQl(d0xREAaZ(tgX8cGNNEhnkh){IIFy#wCjX%adRq2Qd%R7o4b@54
9b=9?Zk9klzeJsOAUmdPNniDtbYi@x;x@0J1Xo?W0?0)eH!Bn5%~ng3=(}dT>6y>-jaa)kxfdFiD}+7ei^Zr!2EGT&o}a9MV_zCT7RQjMWC~q1vr<UTML$QM%AB9UFGfUIXt@ejY=$ncn+}s$;BwZrfC9&36j+p>
R&osn(8x)v8jDP2hIOX1n@UbL!8#|)76WN38&Duq*6L;bE8+o3ap}05>#zG`odgz7QNiECJAIplo_QN+M>hqsx%Ioh_wYYR#%ua~T-^3N+oRSlx3u+P0o)2+H}(4dMpc@!pDtP@zjqVp!)ZBn;w5H4Bq|RV+uj-G
BIQ3p7^SHGkAoK@CjL9oOm_QIzyJ-yC8k+n4X{PIUY-%R@CQ11Z;;IYr<cX9`;dA4S!lOwvsDl-zc?U<^b<imoOn^+^h9#T2DDT58$ksrfixQK7U=O?ZoQFD^9FAMuztoZSwKj?a21O=F%sw)D43ISDWENmP^zI~
gtoTXS|Px-L&<VOLHybQK#TFawyPe)FHE~kjE;ala6*>fwVn6z%HSS+QvAfvIOVZFi|25fH=ACqi@@h6Pvx{uj1c{sx*>*(m<VSVkLW&=C?RuvFD9m+FJ$g&g8l}4GXTc*Jl@yF9&a|<+I_fIxW9LhZ`+Rn5Bn^=
#743mgP6dN=|BX{IDbe|?n5YWFOfOm(j0<0@f7S3lvF>8d^;Qb_}`NVD!P{UquS8DSghhT;H^Tw>;PR8D#Li?FH~64A0a;o!R~!+?$z_cm@_b^ecol<GM3nWMo;iNVJy0*ZI?)ahn*{LQm)QjX-ZIYb;g|$6+`UN
DtH4jR0X{HOlNX$#{XlCtnFCQ2JO)A&50w2-4zdvkgzi7!ZPQC&5+!py_TA3Jr{LpPU26&%(?P|506t-A7}6SmhBBDe`e!<ja?jQ9ItOlX|=Ne0)Qvtg{=ZTkiWFqs58Jh&e3+#2hr0DVm>m_$&br^y*w~UiQITm
eR7Sfr_l92Fc{0?Khf+fp4IFr94wuHP8N#M43$}l`MhO?2+OhG9TTodS$MJ1R0Z0XeR?tbwX7`H?#YfjkOo!-kYvglcX&Nqj{2tC<6BP=taF3Sb5*j+4;=I3P$UgpR+i4h`u2TmK)Lu~qa3E)#<b56qeu&JlTk!_
wpTlaVp=ne|5ade>6JHwJfk+9#nxrlSrMR}-G%IWNs|8P{kCwo?JoB!Od6qHyHry!)G9{vsw2}s*u;0$P`~>_bved*<M2cziEJQ$;43H~O7S8)J2M)wuj60y3o26UhB^{<8E{cict{K|Q)({iN9;@Gbk(;mGI5jI
OD{5623#JS8%r16KpcsW8oD3<4ce)G?kR<sU>&`XrRE}7Yn4U`%{G-Z8h`VDVDGbmXh9&S3azYp8pr@<SbNSvdA{STW!RaaL@Pzfr{Pv3)!PPtw06`Vf%&C#O-l=X;iDFahNd9_JkS<~xY=y``DKc-7fqdiJ$GWe
Q%SxbmEJd-5J41Q;l?MSLHBu_W^VTz&->Kef=liBRUBCi{(`R-oj3#OmoTA`NW;6RlV2U4TxWs<ybsT*A}uex7Qq&!t(o@}I&E71akX96OnU$V46~{ZjA$;O?{?cejUDuN8Rt4Rl*j}xUwf)jwq>$6xU6c5Zo{eR
{ag)Cd+C+^8Fe@=o%<z2U+DQqT;)5jlV!+7AsJF^<r6wW1Kuh+KHbXlVwutm9HK)xAN8WmTLNa*ZL3;jbka>;lD?&X(yGJQNPVS9@&bpr|9UOJLf9R`buKwxVfM72RhaHGH-TOHuN4uGe~Skx%nPnlpH^H*ym7`v
{>4>K{h6)=$L^OZ&4<BdS0#%Rc+12vl;7{7f;8@;mw{|yMwDm)44!BRiQNxsn-t?-es&+1W=T?P<=PAWCKC0sTJmqqN_3zc)%|3@nTd?4H8vSK$N$q*ReQ2t*z3Adc*o|;+c~?7((RsbXX7Hx(`;7Pn5sc<DU{V$
qzk6d?1)S0-jK4T|GOw*AjWt$mcJyq)k1$+%ta+m*86!kD$-H~AX%PuPxK@hj^#?h%*u%2{0@E7X<wpoO1Isvw|W=bZ%zH^%PI?AAm(K!G#KTSU_&G76;AtC{(<IdwgI(gCP9;pz3wsr&%$~g8>aYvrP%QCMDc}0
M=;en#Y{9r66`Ys7f^gbL~_$Dgozs|*-0?L3@c){Z6DFN7pz~GWKnKcs*(N{I{<Pp{k*!ne?!kjNo_Xu&T7=KPM!uV)AVJWIc3XLe!+1Ih?(yFKK?8B;o+#Q-6A<H>!y9k0vt*%y)OTHfTnZjYd1bwfR4)3CdE6c
Xn5SD=R0Z~yC~fAO=OCh@gfcKZrcnfQ;ciPv}VtV=^1T)dR<;*`I}fILEvWGFr59<rXhCv0P>c7UfC9(9U-)C!1Eo!n@ixe?sOf#LM8s)gW{#-LW+Mk`(A2?LAr_I3*uT60s|B{kfu!t<(l2oU&lPdES`Wp7M-bO
B&6?as)v1%{x#l04T|{MB9-j2e-;dieQ?HH<B|Sb4mniCy*}UT3E30VwPOblwgzD;N{S(DC+Bc1b&)}Ejq3F=fYefrB!u15Mxp>G2RDmy!yV3vaJ|!y2uRf$O>}fC14(cwjpyRr0QNREE7{OPVSvE@VpO>DjuAj?
hB=3H*;SR+;Y^zO^aO}k2P*rKtYe7{0ipMDfftg7ud8!iJ~p#*AFoNwoK(Gs@EWNg`#sKYc7__5qKr-%|1nu!RRs#uLQKvTcp!iuCT5*HoYu6<EoHU2ACS%3^MJ;{ue*~zIReHL0E+-Q`CvY23WStUU1rELOUY5e
_Ffjn-A|%#${Z>Gm%ZP+GmWY8bD~A^+F7$Ik&_su|Isr(WN8sKo!ArrwJ(3_NrN`8;!L>Hgv<tlYZtq)&6}@6D>?&zXEn5JlOEiFZc&l*w`sO+83VVq_y1!QG2RFp95#XOqJ_rPyHc<t9QHM76~mSJj)xu@=Q&eD
%1)Yzf&#MMwTxXhYWjywGkc)XQo#hjX1z{dC!L@-Q#Gb~U;_Zh7!Tq~Eas@W9g5u?c~CrDWla*8zd4ig2XHm_h&+9wNUc##>PQ@$*t6Awvv%Hrd^i(U5Bnyy%ERKjGK`EBSx{#L>bn{^G*>3j{$`z00#Z+`q=p5M
8@FBZH#uT!mTO%R#y*%DcAmZ#&fe$*fY$q$lu5o>t*M^_Gd`bzF*#GX6KkaOR&({tW`O5igDqT%9mbbu&y(bGgxbZBc~#b#5n`bhSK@YZh$({Tp?3~BoE2=#&`2Tk5$U;~J9C`F=Bnfc62u46J9LDHIukZ;;;=(>
vocBuY>yuEhS&^F2TkY-=>Jm<tQXA5p8744iFvyK3-Zm!fopdN$_`=0;W}{o$$Kw$vX|OMC{%40*9%hUEb#Ht5v~?Ur|UTJ6ggNDY*CtlCEH&)u@ciKR3EK{!*RH^zg#GeE-;2_)6oq~T@ZhONR;^*g|%e;s^d}N
$o-`(5i}BLTc;ywx6gyCL=qS44?45>nHaIoH#L3`X_N|X3Lq7&M$Cv35g&j}g>_>Il+c-@y5*C{b`npy8?XiHj4WVNIpohPT?X;?K>vOcSG_A@7GqdW$UgD{G4Fkpch@YI?6?c&#f#+m7a`cs6E?Rz>J*;~*P!|w
r!+dARRb#D)EAH&?wPC85H$2JpTljgP~fuQe1qdd>hY8jpwh&PPR{PK#95&w#o^l#DIlWYVBOH*H>1zq>Hq4A&ZokUY&oAOiaKvOPQ`VbuilbqrkI~vRvOHs!%1}0?uy4pn~rC1^(L`9M-p_wpO|~V(uo-BNAH)!
wrqN$wP8r076rTXACvjAbX)?tZ={a<2|;9XFJ_z<n7n)6!D08j<!>KYVrsLV<u3&{n5cwB`~xntQfeC5U@Gh_jf^*(bN6QirF%5xks**VeFdjg*w0rqD!db1tQ<DK?hPc{uBW&-njbo-GlfSgdLdgV=7r*)M}-ZF
b&&wn&Ag@<NkCZ!j_1HmLqnkxFgOW<S!i+dEjh1py{1XqYv|0CM%-GG>G{WM3hhG*<G*@wm@WCsdW6NfB!$i^p^4(3uGYpnp>K&j(i_XlR$9zw?3iPsD1jrW{n1y$0>Pil6w;O}r^9S*Eowhhfabt6mo22rT|^nu
-zk3p!4L8R;_3b9(iRfv1?6<_s}x;uf$4(=;d6TUOR9K0U6lp&Aa*L@l>C55t^qq)erUp@*4;yF@CUTvtZACDYG)t*`6Gx`d{#)#MpE2mRFqR3fjYyUt+|LF_A(6TvK@4Re3{E}zJf#&2Cc+(MInDK)No~J_$s*N
Us6kTWl3&$xu=gZUiKMM@B}PRvN}*dX!v&+HjfjFT40$%-z)S+oBS<DU|g5YXuY1*Ct{FXd>{DDIGX0!&oK%V<;N<G127z#6_~WmSKl7$UhBKpBgI!bKYP@tEuA4#gek2y^LuQOQ~{O-!3Cc(h)&<b8R#+CfznrT
#fA%1GGS(Wr9m1p#S{M`T%tAQkX8WOkf3>1v(#^{^<2uds6Y^LIXH%n8MjAV!+Tb_3aS-{_ukM*z+9ODi;RgZRbpkA0i?{)0T5!FQRCy_B2$YK!lOoU-owPeC^osO@B_`Xkhm^KcED<{O7wIV-*DV^Rf?p3+>_c7
^HznSZCV+9_k7B!1XcbzF6~fYiUE`?IGUT+3a$}Lz{twU>E{9RFOryVYtX|hZ`h7(;e-2@*Ps!J@RL(T%zkwC(~^Df>(^3kN(ok1n)14?{!l{4@ZN-hQ0TD&^pdCCZ`dI5F!2)$mt7DayOHz-x9*1IL$?X{S{~<V
X95fx<m~l0-8#ybEjFwFOL8uZ=$7%LPi^CFG*cZtiE?l=mE4Bi@y*Zfic@{Ku!DArmvEQ-Qw;n(P_$Y2N(0R>5v1c*e5W|P;-JpAGh1-*K}&N+?SL#M?8{j+GUO^dXnvsc2*0g1pVS+j*7%m$@*L?>8PK3_wVnEy
24i%)RI0$V0d^@L?@M!&b?xqOeYnCZLNOiWkjq@S#U1V9g~O<sabHawVi;unp@?soL-4Bz_4;Bac`WlKd+OPBmd|czB0;;WaP<-@T0L`JTq6D99S5#AqBN0U?Gxk|m<+K;PmtE+>MUTnu(|(UNC<+BC6bBZuIDmW
b&L=2hpCezgKkGdR{=*$>5fHr$;F5)uB$x_w22Z!$uw$O{mKs!_W!<u4~i)&0Ln=U1|*#>^0lO#eoJ5M8gpIt9TXiY#Fl<ZJp`rg2xPcw0mWu-n!PMgBr>Cv?x+Y-kgk7`mQ{&gPXW-&rCu$r=5ziusV8*`=6M|G
&=n6r1NP&Q3Tey^@N75$qMWGKDVc>(N|~%xJ{F`06MO6b#)0@PZ1<)M1q1yoYjMVxGtIVFwl|@$qICIdJ!w+}#|u7<I)ezhnK!7JbsPUmQVvJ?TiF|`wC&R1Yb@Oz`4}ZbtiRI-8>--E_ottn6_Y<wXaL!~=+Zc2
6`VdF>D{|jBVtW~+J<!S2HS`7?!IUphz4J+suT>S%{`bERZhX!ilBeVQ}*ynur`bVZe%BIXX<F;fiL2<v+MLYRsOwvw{-3j%=KaG-sNAIWXW`!pNh+l0m88)l}sF-)MZ4%<xW4FYWF&(5KVdr$KMA;ZKSY#XBd`e
J@<`^%2qi|bTBP4@UVZfH-D9RpDLU*!fU)KsCT0ct*Kk2kH~!ZJ!@&iDt?1w3it<NU0WfMOWx8K1CgF-%!V|n5QzCWz&3vf3KZpaMs^52<^d@wgD%2E1e_Nj(6BedHt?PbI47=x`b4&R9hL;N|L2qX0mscyJaWT+
oH;HwlO_oJ6N`h8;5^)QaKBY3<t0Jl0mpa=FQLap93H(1sHHX<vC9ZdD##Lqr4@FcrRGIWoEdSP$7itNCcwJKnGR|p#?>_1so*wS>-#4)N06@HeTZ%-j}ZRth9Og=MD%N<8l5x;PDBDAp9vg_cK7n+()NX{hFBMB
!&80?I*r_DC8nX2tn(?wD&Dq;^lfh)((nS<{?P**)U(NYS-ZYhK=$H5BnT)5hC$9s&uA@MHWy3|b$1)~T<o2ID}r!HCJo1sRQvqt(^=BFy1ZAg1w!bhhGB3Cb&May0}!1qvyQm9FLc~|w@5q>b0@t}gmAlTf?)gg
o1TJZFhmpTN!J33DLD81Ih!o-v*gp;^(NbO#C9rx;bvwAQVmfz2@%ArmcK$fMDH;JS7SqVwMWXp6MpfFR;TJOZoymK^L8_P@-qPfL=n)T4YSw8g(J@1u~S;@8K9~96;h7Nq;>!53OmE&;&nGOK(quHhOo&`A>C|c
S<K|*ouP5_55zUN!-j~BiNB{gzEJ-a_4Y!Pn<=5GWPAmxEmY+f6hmO~NGpo$jAJngd^~o;qn?!VV6<Vxjr6}{=$uZ~UaVDsC!~vz_(5O(=L4-TgrDW-)aU^kyuD+*!wPCJnJZK>juJ~1oM1H|sly5D92kH+l(>Kt
Kb!l#<o^7AG-8!(*bj_5ED8zKX<s|Hmo0RPC6_?><>pDiy?A0H*T~|85b6bsu|z!A63dxi7rGBK!{QAtqJ3E<n%r6BPPsL5`+pf{>07T~NGt-kxf+gA;VSWV?l08k(ZH9(Imw{iyf%E4oQ0O8tmi1LncaNu(H4b#
3HDCqv#=d`WUi>-pdEK$p}|8K*ahga@^AZqch1xFM}dp%o!BI#MMCUM@6hsL2~qH#!Top_JSQGW#Yt~q{6|Yd4<Fm=nG-O4>s>B~Ep2D>3=gN>TX>t_x=CwWJntZQb$jL9#*w=~3a!-(9?rC%LmR|XfUafXG4rhz
wg1-sze=>af}Fz7B~IRh1&yZT6RVDe@O!zCCKJ@drvLF~YX=4H?I90f36~XGQ^6cA1e>_moS#{;XzhXOtLDhhs5xOcQbi%tFn@dsl^kPe0o5sLdzPK~*D1R{@xp{qH0qOuwgOOj>@6Awz@>IKgaWo()-(ElB8)w+
Iy}?@U54sjM!%hn{$rv9ki~zugV>{^;V(kvkwU0v>Z0<;+BX7hRNB7i0~0oijgKw5<pL7=rB}0Lv==zn!zhGc&KCrFBQzr_R`BI01I?cY0Q{9qwTxCJ|Mdd<a?ZZW2CK6opE8t=S17`?d2v2GEc`9RpAt!c<M{O%
!+sVN+fO%7D%8El)iIkySF;wC34&Vn7u3mfkqxWwpr^U(LTzZeBcGA4$?XwZ!hMmqsfpqBY5W}O0>XEsw3tB)5{}H2xSUD+nOfswr4px$vm7S3`XMU59nE-mCV=EfAQ*8T8vq0Hsk<Oc2e9i@^IG8S&ur<GLVF5(
YC<8*cA69MEE!=_+)p&W*MvdPdxbpZ`VFa|DTq#2%pqPpW+k;f0z09U-Thfx&wu$swlMo6OM%@ozOPaX{{D_wG<~}+vD|$>&ee>a{Ec0=kWZNR()8IZmsmdUuQ2MOLwq~Py#N7S01#v{RAOl&X3Z-_q5}_^e8RcS
FMS8zCs&@r*NienXN(0P4_M9eKRuEl1DZT}hxj3HVN-~Yuo{cbK^#)M7H&oFDD^KqYJ;rM0qnO|EYbQ^7`*gWmx67*P*gj)fyjCfZ?Vx%)p9R(g7$W?#;yJdq}_62U|vX$P)(bIJDIQ(uVaGjWK}BrYr%?460@d>
HpMgv#y7{*Ied1lJibYVo?lFo_|SqB|8$_;pl(#%cMcdrMAK?|nt6zj9$Qn75?o$L@hjgxHHBgh+#Lq}<ON75(7>xdJ3V>t|DJbAUYUkvMb-Sa(T@R|DdJnv@w=JgYbNR1nyR!M6L7vl%KK|x8p05$)7Weog|J`N
J0>W|wbBGH_0T+$3UH+!J{NA#C{S`D`0J0lb>#$h8^nHkf!9G$uyA-UGDHwKPkS1|x}RkjZyYKQpER#@j2m(}G8Z`5lK!BIxq=%Cpro@c4|7!U=k9*4y{Fv8O%OqH%I=o>PeeH{VUOP*-HX|qaQXh$(Lh}g>VB}+
mc9U!UEY2cBO18fcCPTod@m5nzRql|!Ke1&Se6S)aFpYVZF@J0r@gG_Oe%6LOWdZ=Pf~u0;r}W>lzf|$smiF3+)wCDqUkvW85de#MR2<`&i1tNYslIzx}xR4JqE8FM5jMJ5HNVs>f2t+7j^DrLjdb#qNh{W_NYMF
s|%P+8e2c8Zz*e`#|$bady5bYvG^BsjYX9aH}-Q%Ux3WyiYjPU)(K2eq6?rCJ+`BOO+igrLof@Xo6IXxq!jxY1CS0Kc+a*-by$(0LC7nnm0DKn!FDOBPzOVwfKok1XW~8x&C2G)jvLwQ?{6ZyfGmSk*+&*5{TD5v
bl?Haq^$F-7;T3xY;D?;&sGG6wPooZucxEm06B=;RGYPVihAZs3>cxQC2$z#w6v|9NLH+)mnm<MCV97}xusocSe->~3dS=fyi%k*rVWk71epmpLDo<|EREjN#As}+Dfl+}giUc%E^i8_7%k@vd=VUf&eT9qEID>K
Lx+sDr_@&dsxdW3!BALRai*5%F`4Nx(bdA~h$kkX4SpJ5cG5$7!9rVCD1CHw5xbmVLO)t-tSMf79Dl=N8A!ze>Y+QbkWzrVRryeu@&LNUIVds1XX4u!Xir-P6dbNR&msNI|M%=%!*K(D9x*ewxM5I<e03Ubr#om<
ifv9Kr;3K4-(s-I*e5Ck)d#g+MBJF+#;2&Cl8g#YFNIs6xU}_btSnn=oik!cz4@_Ir&*JCqt*8^?Tp6N@;%Orzsq|c^M~S3<bn)8J68rIE9nmrUz`m8js{MyLV)vKk3t_>iued}PO>Z20p4}RiGpO;u+En(y)UFP
4w%heGi3FmO1|n^cJT>-AsedBZ(i#J#cd4CIZz6?Fh7I*ZbM)ITyGg~X+>Px;&J5uJ0p3Imiu)=u1KpvT4OW_%^L*aa0QcDpEs&lO>-1K8@2~TJlKC4>7CYJmiN$o9epY?q@q?sP~G&E4&yr;+&lPu*HKN!S6g!?
FFv9-dgMg0<TDtGcNi<FxkkgyWNfXu{$pA>X*r_wAE&J$X{?OY9*7v}H$!a?TtTq;5}Rt8AtIY9iBWh^t`KRnd<TT>5%UC26G|UuWd*UiS-evpZd+a%8lUSY6NbhJ-a3-~tsHwLscVU|9>C-voZcyjq&Ih9>k)ub
k2nzj+NF8;=x&W1SI>xXjNa8VWm@BjeZshpI_J><Ss6E~TJwO4-o0;oU}Na6t<QJwAuYSTHiBYRcs5=@C(L%mu0xE=mFLNBGqEAKr$TKq4Q0>#4~S(%l4>`8HlI2q^m9iUpt$6acw#|e<^i>&8n60pMd)C@q;8h8
2w!(V;DUNl%U^4<fVU+A-u<W6$GPVs<LP=vhiO8_Pj=n}(nzprz6h+3$lFO=n91=z#)+-i&1uAiWyR=O=1>#f;N37CuBqY7!O?3nD81~9)Rs?@aZ&gSQ~xwrHnSG`edZKbcb^E~AyydLk;)GYT7JI;TvXUArAY0h
C)1z9Sc~IYkgtc;;`H4(C<lqRfg0ptMk;MSgPpeu%~+^d>7V%R7_P0)dP=}!eO?lY9V!TlrVyQSC99mmn29%}_rqzu;ny%eu3}BF!evxz3ap7xN%M>v`GdmiyR!xZD@xUTnYJi4h5JOSH8Cd>wKMsr;1iZzU6@K^
7GxKTl?E>73Vv3<I!ppM2-u*_1^Y(5mr?W`rWV&)!(^E#KP6tl6IrK%&pFC?J&E+GzjR>4LhR}4gCqWY#Nb9tkL#h&U$^|y^VuEG)*T&-YRgy?2l3tja%VN`b_?nP$VPO3l*xo72l51w%FKkVOb4l~lNr@)(YtfE
K@3sG8b`rNwD%}hV!M~yFm~v8ESi5faj>G{dp||HA}~MDv=>HZ94!Bj9+yfUH*%@iJ$Ae5dc#mE430Osws^1HSf#j(@>7L)2*X6z$Vu3DCsKD&Og7ip`{cA7aKY)+jeu}uu-H_V3xJ5Cm*h^y*^(V*tC}VmP$mJU
IGfyf{J%<FcfW82VhL*fLfENdae-%4vigo4<IF97C?OOzCHK|UQpC?Aeotnw<<oBIBHXn#H5;&j@Ar#U2mLFNc<snqNk~&n+Sb(``h6NM%irvVlRny^BytQ;3}{Q+*R+{bsm!6hhuXus%T^3B(&!ZGYA);z^0E@d
$z><kX)ZuVT0$bJv3vL0X3W<AGwR~-SfkJ;1uw+RSHtR+Rvt#FLD(0cMs74J2&+1rd!oIEjBdw`u)4D=`JtzUEM>twa5;F@5fiD0*ye{M^YNcGnV~PV$x^~H+|@KOSUVxdDgUWCQ5qNh*`mC|0tk24({Kv++r~l|
4a;y{1HL8li~Dz_MDneL7{JzKn=_9d(@fs(b@LN`1JTS2(^F3n<`mW0+KsR3$0+uz0BLvNqGuzyXQnQ|{y&ALCo<&LW0@0BDzVpoleEHc@hR1(qqzPqG#2IBU5@@v_u?VJE!BQLA#wib`^D*Z_+_+u5WQvFp|8_q
&n4#0y=!tV#u9&o>~2~dcOWlLlG{+!!|-(CKC1jPJ2CJzstb}5biaoH(pXC70W2XT_!*zYX?JQn9S#cY2F^7%nJz1Kfl0~X>0j9ZgEy3<Li{UD={<OO->{Ie|9{$v0QJ5AE{=984$K!c1&5Rgg~9qgwwOl7D-z)d
T;kE$GnKPTglOk`P8`#7b7YZEBtXCR6weRf(;z6F**?0`JwMHtCeM80tR0fq;U94&aLs6g;I1H?O`LbL%|pZi`S4@uNDC_BxQ|}4dp5KeKsfzk8b;tEMI4L{!Z`;`Od$#@JKqFzRGW01T`AU`b*{8JDo9<Xc(CXq
4qtG&^T=flVMsbRHk|^KVVZ61$?0_?-<Oe{wnXcIa9vYIA_oo+-@;n9%}oHy5%EFXhgxS=>f%em_Q#ZGVWp-+eKsAh+8T(9X~n1~0l~ORhs@eTA_-c72?=={z0bYoM+cu7c@Z>L{CpS$?Eb8#@VykgF2L7aE6iF~
<Hdbn^U5uawTR7m$J*6c^ISTmkr!0+&CAd(#*!zyWckiFyZf`J?b-jZpCIGD{GE{f)aBvJ2?~BOek=?KXIL}T1heCFc$?xf^8VFru0iz!2!dvF=1y9@^Qeci6{A$(mb@(hs>A9Ix(hf<lMgUoaFv4V^S<gZ!v-yP
MVrV5GA2oN53w^HWS!Im+D-ydq?19u49W26VsN345?`z$RfFY@16XD@{aS9yv!`7PCZvmm7!}?8*)Pf3L(W%Iwg_te)RY?qhjJcwZC+7RB4lMzK9sokpzjHdM8OU*0n=kzu(=YHvBI18>~5Ve!Uil$<t>r}o{E}e
D~`q;HnSnQ`WktnNs)}wtQ?Q9#*2IM`iVdi&lYbH?R<mO8eD7U`P7?S^6IG8){uy&UY`KyZm0IvmXlmPG;TLXil*K#X6FoV4aO%#HT3O!<=ndeqTtT1f9(0Fqf1ndkXM8x7ma4yUZCWggHy(4C;qNgiTiP<wwNUU
QOqBMrt!9%gn`QK%3}Tb@f#y@rSwX(-Mbj4n!C!^=u+%7zOCxL1tA00lcHOIKTp2e76v7#C&C{okhUMfXQz3#N`@Ar(At(WZI^TxoA%~Vdghe%NzLWpSoS4<Z3WADMPsA+LigY02U_MtSwyu8P?dDwWtp)jDE>A?
c6rtZ1Xz_-;$YCHa4%jEq4Ed-f?!8DD%$3)&NV;o&s($;9B<@YoLlKFsgwNP=(G;ZW%S2~A-p)UF0+w~G3ILi`<=K>?|VR;9H(bOa{Ym3w_e&VJ25_6mf`B<yHx9mFVZYvf1|(MLC!&AHDq2l6|DL3XGZ9tc}r+P
Zte;;idwE!?mjTNG9FDqzugze%b(Ie656al6oMtV3lxWJ%|klT*Tr%5zBeQ*7Y+9_(vWW8K3x}D2I<1V%kKpjW>OzFb5$Z()t?@v8|7&DLD0O9u0gY5&Sm{FKsjk?j`iM8=0GS;T=1tS4xGvHwcJ-J<-JIeuRC$7
T$jb@a56l*Rz^Sb4=Wk2^ace7sZ&n+)KH1YDm=zVDxLk0a}49e2x!9#U8Z8NYjW}~wLtS=jSl3Q?AteN?>KN#QDwea2elYa@c}RfHxBn~n*xUStFjI>s8@G$lSvsitrie(mW7yhd3D+L_nsD)q?POoN~!XXih({H
c~>od`tb1+RO(;3`=P6*Y%*#-tP5`R_qC?Bl=9cPPa*m%+3oCA*2|2i%X{e%fpGkLh%JA)&Cll9I@9o;(4yKlvjX1u9D)F=_wmx#_DU<Jd@xEgbs>rhHm<qR0Dh8tK#P-D?xogWbGfB0Y?+giFI9OgIo3;g&ApjT
^Z}jR5Ef@Q7=h|955Dk8Isiyy93+&5e7!|vRy&`QYmiU*g_!mQA#w+8oB-GZ1*uXb(+qtIsrXiOmYi{b>8++{27vfJzt2vtusU)HN!l?ZWL4UKmqUkyc`00;v~Qd~OtWf;?%1~%MOsSVRO2q6ZRO6elaAAGG56x~
)BU;z<7HnmCF8b-hTJ<DS}Z-M?7t)<yDa*-DRraY1D{3|s4jGNpgzQ?<sa=lpm;ITHQVR`gbL@DHOXE3W3$gl;TEPk)Lm_xklnJA>UK4Pf;X0<u9A_tw=b0|z`+Y1H_7W3LY<>v9k6dli#9u?2lT{K=EtmD2E_ew
cQAZ%1W<+a-n})Ge4UnCWZdS*!*W^P2fyY4C&W|Vi%nGYCy|Rf4Z)hUnz%|jcjm!cyq(zy7cW+W?-3+fVJ@I%2;8MpvmRpGU#HgXR|32r*O~K(!6*0mZ4mnjM8E6(cI=RoDphX&h8&fk2vEW;p62UDLaZS~J1}Yc
$eyso*Mkk!qv&`A^VogQIw^gSLkbb!c!9NO3WaIAQL}icqqm4X@RUpw@wqAAI)$^=w*eS<&0-XLSMHWb`gVB6mG9Cb-G7F16Tb0W{R+4t5pN~Y%_4bFq!1fC=Du9lGk=WnlW6Fat9Aa+Nu5`Kvpi{S1!LX;!j}WC
6x+g2(hJf-pS9<qVpQOahdBii{8-H~;VR9YOpf)zRf-EV*wX{}nB}bfaEI%LaoidTsN*|O(3eN$IVlPpl|Ie1X&_y8XI=GcSf@VIlAo0c=n#CcmSh}|Rfg{kMmF_{JuA92d%2&TdvRy0k2WBxMrqo#_S{`HDERgh
0gCeVsOTQWErMI$2W;7e<AjDFdXD-7pAa%=v+C8?hQH0zjeMyZtB+*bD^>jnCY+3QTEkEXh1|22Dn#A!w>66-)+v-oKF7bhrjv`9>Yn~`q(5+JG*}SW#~SJGRPHTWrDTxPyiAe<Pl;6u++9nhW<nX#LnmDN$ZMvI
s?ONS@UyAm_fmcogcbhMXoqeAS5=!9SoBG;@Dcs}h<o?X-!K9dUz0(O9si1%od%QEUGM*D{chPveIGu($d3M<l#}|JFUKo*%tY%M_$u80#dk<@4R_u%pUREPV>}b4=?e;nXx}3PWIf(XIiLa64r3ZALC<P>?MX5)
#h2cwjIOWCY-}uZ%b%Y(8sP_oM?6D8@C(~hu&WbLGQANlo|5v3H3>%7yDVz!sz~0;!QW_<^YhNFlU`2Oo!8`6KWm!5kG0@A7eCHh0x5T*NtScW5@(>=TYw$X#OWxNl4-j}YRNc_*WPB(&uJXiJP3=-ON2XyypJ`G
HRuHwK<}lukoNDtABswu7s8CC3?KkBM(y)t8n9TEQ960+{Q>~se-RL4vX8-28g>CLMdssqK--q}koSMR;?ofLXxaiQo&4(V{kP=(2fU#Gx89?A3+1Mw^0swp`x+38s({1Ab3Ha?XEZwkx2Lu5{`@Gs7DZ6k#A`q~
v^EkWeeq0B*F+cNc+D0)`pOtw!lRRZ?`boydZ?dG5<o*8<_CD2;p2^c3>5m`9r|52-V%?e9Ny;f`d73u=}<$Y;@oASx|c}$=<^9BsE-PZ?r9AgZ8HfTG5e9b_g9fY$jc#2rfx@3G7}q>>UZ1U>`$hO0Bm&o)CL3g
do`W}l0K8z7*GQ@jpE<%*>QP%35;DEXPpUz*C)sDpDl2!aOZpE7*n>gKYNW0<ez39QfOCEf+g`t*Lfyu;d!EdGS0Y{4TW9|X!Irn($*fI?8Z!+tx=n=axLF<DCDXMpU~e)=d)0R82I-2A;eQbT@H6p*+9H-k+1?u
-Huuna^CejPIxY(?<msk=Hr&W5N{qX+#|YRuNs<<g8wJ4dBORX^WkcO+x{3Q4bEu=tIe?1`72e9*kpLr331w4joflLgJl|a<i_vw$zBH0^uU{liyDb>Zw2e!^6zWl1=O@sim+4Niur$RIVdjkg}XaG<0>qXqR&JX
fYYn@`M{5l`H2csfwX&Vz+vi4OonB=*pRwiK+2c1bDdE$U-Q-btFsCAfs0ut*mTdwE%y$+T|=0KwI)7rILSb@3NFnEt*k29_K-mXdxJRgh4XhsJ{PAw5b4DES_dsZ^_^A?%O2oB=eL@gJ_shilSCid0+w^e4onHB
?K4HJBT1T+-N-13v?H=Iblj8z>Y=?y2jKd0_5lF?8wh#p@TCUiUJmu$H>twdg#viT`pMe`RRt|)m*vxV0yJ5iaa6#njrkG70<MAuSX94m$%>~kEJzvTM4}T%I!y(a0j;^OlF{4eK}{y%V<!b<<`CCh+=QfFk0mbH
SFqA2>9Md7_QbiWU8a$6S%J3PQJ0i`5?<wC`cWO7e}gp~Hou?rLlc=-kt3whvD=Zm6?2X4G(!P58=BRenkA2hoXxKZo%jK${a0!2fb@)nnXB;Q@ACkGconCap8hAPFD<S$ri+-nF(Kliz)|eBko%)Zylcfjw=abv
XBgG0Q&#@v=HzT9dyt`v1Z!Qtu;!d0`B0aYy&#Z>4AIwMsuTPZmaaL8jF}Yl31MDgP077|@+jwv0!timU(f2$6hvmM+-bUqQQ*aRv=CLq{DyJ96hu4a3_A$1PUEN1m?i7>=}PuQlTT(7AD5`O#7~z{ka+!dPhRf?
q`FR(l34j$)5xMsjD?uXl?S*FoT4nwS>9r+sgY3RxT&?DaLq?Ko;9|L7kHB54Pv#c4MopWU-`QaF-VTi($fZa!2MVKiFlw@DWR&Gn<*}sU<n6xN~%~pJoFu+t|C}WqyL>^K%v@4@MFX3+C<Y=pP>pZ+-8vVF$u5q
C35p7b1?>8G03at@~M<Th%@cs#cDG~!M+%|b#Ca!eJI$f9r%R3&A$MS{K99Tu4Ng*mtSO7Xj32{Kui?x%p38=`qYpZh^;%JdxM`P@w-uJuM=bex(W*NHmbLl(epmtaWGa73LN2f_T+^^XvfCHyN+0?hBxxr4Ql2n
dcil^;?f)NVFU?`xv>?IHBMOx7`L%*vbYB@!g0>g5Acq7p1>ILC2tk^q0U>*Z9&0<Z5=mZxNO#S{aHb!QKn5p5CR~I$7FH#8|mdfj9+|j24~$}2bv6iDZbVlmmB8;Iba6A^tfr|P;ti!%ls_p3T)hF1LDJ+dlPj1
fC)ph9Qh6ZO_-(k*u3r_$I+>@yn7roMM<}5;RFZs#LVAJ8=?G%L3`|K@K@|kO@k%HR?jb;sDp1(cNx-iPd^RGIR#+)D_fp`i57SRnbDMme&9BuQiY9O)s9mB4x`92?5P@YUzejir7$3r9Z8xb8<1`)p#}j~%xD%P
R64LE*gu%mE)b|y(r~QhY>8rx1DEq0FmfcI0B(nSbl<@#B;Ps$W*`;{@k*^s8`7$^1e>4RzUwXhlNwp#TEF&)fLgKZQ%v!}fszBEr9?|%!72I4j<Q^K_8{iATJZ+xl0DWI%QS0v<jotiFd#)EV|z0MElLw^`AnTu
90=ShoGHMCs5GVvZC3qi+yAdG!TBY|osHr%lvff|-hoE@=dE1iu5B0)AW=&;KB}xRpxK{E8VsrGW;_w*j^_MGB9S;jgu~%|a49{&A#%ljmeJ&{rEmsH?7oiGYqm5iC<aow#1<zlD~v}>;7?rYu_3sEGIgoWQa8Dk
bU<PVCh}I9VPip8X>=7!>Q1=+gx4N0#W0J^G8p6%^va)|MJ-@~n$r5SC=Fs51FUo)Gqln?p$^AAk*z(Q@eH6*dapg}^v$@emY{9IMGA@(7Il_6aY45Joy%#58C%I~MR|Hb-)hE>GTOHG-kU=uINSs~j!ByI2+<*Q
qyku%ddEHv^vL&z$wLuG1>(MjHzqp^<S*bOL}9g83dK^EqmfY@Fj}--M;EBYlj%$VHR@e5sG^|cY}w7F4}VVkTFW84GG3Usnv_aV3J#<I=|@3&@S(1h)z3S%B>jaa9?xZfuR69pUWu2~bi0(Z6sc!6>rn`!0%le3
>-aE^<_M(dY6$H<gq%0X^WW{xMFqmWkVLvX*$KgO%JJAEo|;^*KB?7)3Tw5B<m0MojdV)YKs97;p_-TeB+EJvI?UMKALptMRjX#0ZtG3RZ8rknFm^Knx#ZgJd}@tLFxj91cBX7ZfxPqIgUW{{mNy5MnrKc)Vx$23
i<GV0f1blQ<u=v}g{4Iq-vzX`rSr^M<BzF_uE@m!kfMA1FqnrEU=0(arH;bEqYt6KQX)BX165or6p2uC!0_=BBkdl9c58NbB=hZz49!8rO*)ERbHx?`JY*nV9Bd^RdYNQ+<o=JJoI9fxM(n&PUMU~op|5gACrLU*
xairEHA?I|xukPcz8mBA`_L^mnF`Mz%Z`6I3uvHwM7d^IDfXkH3i?$zKjR|`Dr+Wrh&CV(8svnsr~xRlqISQ;f)YHkmYE*)U?bJ27R=~d=Ez#f>uA1E`h(t}uf@{G*rm61CiJ#-LE7D)ZjJ<BSyVJ$X5@M{mA?%S
8a5G^^oo`D(|P+=E--@m_~zW=U%*`geYqdWmFh?a7piA5bqsv))&`$}yy`qiBp1pw#q_tKkf^3jV+TW?2I`^n0IO8@jc#)|om*U*<yYv6Mc8MNB4ckWiLUH6${f6#98q!l;3d(%Uld}D*sgo0+}>ULWqe@nA;%K8
&Q(yC=p1BVKOE<|5)R;$u{WF|$a5Zb<NXHFdVD6OJ@sA4K@EM}s^L^??>Mee`ak9BBs$<|@o{t~{;$a_w9~h$@YdW3LOIPtg00&a*{#D6!famXjd?rLj2d;mBDfG=&`pX93zkL2P>FuXI?M&owp7~+eUM>PG<=m-
0seEkGO==Zj71VRO+GLRN*_<XnbU6XZlPU*ZgPZ84S8o4`Vg3xB6$)PUgTic3wCMK=nF7k(aUs=Bn8=_Cy814RVhw2jtQp28_~EjU=>N4Qh~2h2Qx6~6p?e6N}u17v^#k(9QaH;o2wde=LIG`=?hz;*3mb)&}lw&
c(jp@#>=yviRONR8kVSONQY52BSnsA5Wr3$b2zW<>nv9NF0*UByEa)Iswm}(zllOaPJs+WZHakj7Jy3S)G_f?D#POlX6%OlGDrtx6r_Y&*o_Rip*GASUQ1CCywIl}+V_RHW|BEXCT+4j3?KME^s3g1?daPxbVwyl
J?j&L-bdMVttwu^nb3e2n<!T1*1f;tL0y5&FaFSvjA9!|0@4+T->SinDlSG4wq`Wzr_@`e!r<{g$yLe2hSSuN>vJqsRYNc~!fR60!#WLAqN7j9jnT-@Ztve7QKWsZ3k}qqHYLyz8)FSy3Jt4s{rHiewvc0~C>hqK
3wfzPcM@y8c~W?T`BPn~Mir5?KY5C|2Ydy102KYwZkuB$O}jj>J>#CAjMS!}H!9wJ0n~CWNbHtc4=V>~{b_ZnPrhGyrL1S`rs@^lFHwqMJZ7@0INjW!N7*Z>!arG%jN+r@O=UKv6dlEsnuOvm25))W35UY2s>faY
h?s?c>81<m4&sGx_b9}<dJ)qoQ!xWUaM}wK#*-Ty{fnOE404YDRREw|l<U&fa~_L$f_3ktTf39>qgTS~K)d<JZ96qE=uW({czPEwf*yK!ACxzM0qfcqU#*cY=+`_1v*0E1##U3%kCoF(oi^qz)RYM11X{3z@B&}0
Usb%Ud_X%VJ~S!>NQJR>+1fuKJc6Ecc6F?uj(yu+RWUyA&eyOrA4OdE0LUG;2UeZl;S46RpRW|+>C%8%werckeCQxTs(r2B7_blM8wzSOWav(;%b9Vq0KY|4qJ!ZWq2|Xg!1jBDOPaKifgEqM3<h!aBz#76|53UV
k+NhqG2au{wJn4m@qe=bW=`W5+L9w}hkrG=7chIa;p>D;2wx@hJ?WAt{$+Qc9s)C;prlQJkJ+nS$rLX5eYLf&C;Zv?VYYIaXBLw6h7>UfEh@(J-acCpV#Z!Go@R*vmA10_-9yvYN+PYXvmi<|sugAh8W#0{D-9u4
arZH`Vlgq?yz=B+^<;q^BUM<$q2Qp5I+;3meB5Q$(K8Z2s@?v*sj727O?;T6VD%c10DZ6($^Yt|$uJypG%b2jIP>YX*x=qwO0cg<cPwKa0=N>39N6<#LlZ5^96Z$ruXffi-EH%$%)qFh2>H5R04ZG#QR?w`bk@9D
E~DQI-U^(#AaHJYfM(f?EB54MLE67Tj|kM2w);o*gY<z=1s?lExnK*>(|*`2xZE(3e5o{Pfs&;Nek~XmIg<+c{>k4O&eYU{4stTbB7?n?k-6^*QnN(twIMnN-QHAOmG`=k8+5+G#<CoED9uxJ(WO%4&4G^@{UZK<
a_BRfJ|bb-!m1u2;>*vu8ogoVel+hx&Rc)Q3I`A*_R>Vq(PO;j)bq#3eaZ#;t8z1`BTh_t$K0Ye@B7_MJcX2YYdFkcLr2acUad+U89pzi=!AhUn3I#Flgl5&0_smDBFPRI<GvgZSM=q(31N>WAmjolpm{K{F5lqm
uJ7pq1T7RBIkIi89Dkf4SutmH3w1d83$}=OmS#8W;>0Y6<!7-p1%G&KyN0$Fex;t8wZP1l$#w!7&As!Vs(M@SjLzjZ)XX1LV8b#k>xt<<Y*HZy7x$L{17Ze;@1)+y00G#-545@&Oj(#tvBYQl0ssI200dcD
"""


# Strip proposal adapted from enjoymoon-busdriver, PR #258009, c0a9f757.
# It builds on minimumnz (#229151) and Hrishikesh Huilgolkar (#245869).
def build_tile_mpo(L, W, g):
    # Two-column surrogate used only for proposing the strip tensors.
    period_terms = [
        (0, 1, 0.75116), (0, 2, 0.001554), (0, 6, 0.66995),
        (0, 7, 0.001626), (0, 8, 0.002269), (1, 2, 0.678862),
        (1, 6, -0.004908), (1, 7, 0.680023), (1, 8, 0.991256),
        (2, 3, 0.68485), (2, 8, 0.68485), (3, 4, 0.684623),
        (3, 5, 0.000116), (3, 9, 0.68485), (3, 10, 0.991261),
        (3, 11, 0.00227), (4, 5, 0.677183), (4, 10, 0.680018),
        (4, 11, 0.00162), (5, 10, -0.004894), (5, 11, 0.669917),
        (6, 7, 0.677183), (6, 8, 0.000116), (6, 12, 0.671701),
        (6, 13, 0.004448), (7, 8, 0.684623), (7, 12, 0.992692),
        (7, 13, 0.683831), (8, 9, 0.68485), (8, 14, 0.68485),
        (9, 10, 0.678865), (9, 11, 0.001554), (9, 14, 1.0),
        (9, 15, 0.68485), (10, 11, 0.751141), (10, 16, 0.683836),
        (10, 17, 0.004448), (11, 16, 0.992687), (11, 17, 0.671704),
    ]
    N=L*W
    bonds=[(base+i,base+j,w) for base in range(0,N,2*W)
           for i,j,w in period_terms if base+j<N]
    max_j, by_i = {}, {}
    for i, j, w in bonds:
        max_j[i] = max(max_j.get(i, -1), j)
        by_i.setdefault(i, []).append((j, w))
    cut_states = []
    for k in range(N - 1):
        act = sorted(i for i, mj in max_j.items() if i <= k and mj > k)
        st = [("START",), ("END",)]
        for i in act:
            st.extend([(i, "z"), (i, "+"), (i, "-")])
        cut_states.append(st)
    mpo_trans = []
    for k in range(N):
        ls = [("START",)] if k == 0 else cut_states[k - 1]
        rs = [("END",)] if k == N - 1 else cut_states[k]
        lm = {s: i for i, s in enumerate(ls)}
        rm = {s: i for i, s in enumerate(rs)}
        trans = []

        def add_op(ml, mr, op, c):
            if op == "I":
                trans.extend([(ml, mr, 0, 0, c), (ml, mr, 1, 1, c)])
            elif op == "Sz":
                trans.extend([(ml, mr, 0, 0, 0.5 * c), (ml, mr, 1, 1, -0.5 * c)])
            elif op == "Sp":
                trans.append((ml, mr, 0, 1, c))
            elif op == "Sm":
                trans.append((ml, mr, 1, 0, c))

        if ("START",) in lm and ("START",) in rm:
            add_op(lm[("START",)], rm[("START",)], "I", 1.0)
        if ("END",) in lm and ("END",) in rm:
            add_op(lm[("END",)], rm[("END",)], "I", 1.0)
        if k in by_i and (k, "z") in rm:
            add_op(lm[("START",)], rm[(k, "z")], "Sz", 1.0)
            add_op(lm[("START",)], rm[(k, "+")], "Sp", 1.0)
            add_op(lm[("START",)], rm[(k, "-")], "Sm", 1.0)
        for s in ls:
            if len(s) == 2:
                i, ch = s
                if s in rm:
                    add_op(lm[s], rm[s], "I", 1.0)
                for j, w in by_i.get(i, []):
                    if j == k:
                        if ch == "z":
                            add_op(lm[s], rm[("END",)], "Sz", w)
                        elif ch == "+":
                            add_op(lm[s], rm[("END",)], "Sm", 0.5 * w)
                        else:
                            add_op(lm[s], rm[("END",)], "Sp", 0.5 * w)
        merged = {}
        for ml, mr, sb, sk, c in trans:
            merged[(ml, mr, sb, sk)] = merged.get((ml, mr, sb, sk), 0.0) + c
        mpo_trans.append(
            [(ml, mr, sb, sk, c) for (ml, mr, sb, sk), c in merged.items() if abs(c) > 1e-15]
        )
    return N, mpo_trans


def init_vdimer_u1_mps(N, d_pad=3, qmax=4, seed=11):
    rng = np.random.default_rng(seed)
    q_list = [
        {
            q: (1 if k == 0 or k == N else d_pad)
            for q in range(-min(k, N - k, qmax), min(k, N - k, qmax) + 1)
            if (q - k) % 2 == 0
        }
        for k in range(N + 1)
    ]
    A = []
    for k in range(N):
        Ak = {}
        for ql, dl in q_list[k].items():
            for s in (0, 1):
                qr = ql + (1 if s == 0 else -1)
                if qr in q_list[k + 1]:
                    M = rng.standard_normal((dl, q_list[k + 1][qr])) * 0.05
                    if k % 2 == 0 and ql == 0:
                        M[0, 0] = 1.0
                    elif k % 2 == 1 and qr == 0:
                        if ql == 1 and s == 1:
                            M[0, 0] = 1.0 / math.sqrt(2.0)
                        elif ql == -1 and s == 0:
                            M[0, 0] = -1.0 / math.sqrt(2.0)
                    Ak[(ql, s, qr)] = M
        A.append(Ak)
    for k in range(N - 1, 0, -1):
        by_ql = {}
        for (ql, s, qr), m in A[k].items():
            by_ql.setdefault(ql, []).append((s, qr, m))
        Ak_new, R_factors = {}, {}
        for ql, items in by_ql.items():
            items.sort(key=lambda t: (t[0], t[1]))
            dl = items[0][2].shape[0]
            tot_r = sum(t[2].shape[1] for t in items)
            M = np.zeros((dl, tot_r))
            off = 0
            for s, qr, m in items:
                M[:, off : off + m.shape[1]] = m
                off += m.shape[1]
            U, S, Vt = np.linalg.svd(M, full_matrices=False)
            R_factors[ql] = U * S[None, :]
            off = 0
            for s, qr, m in items:
                Ak_new[(ql, s, qr)] = Vt[:, off : off + m.shape[1]].copy()
                off += m.shape[1]
        A[k] = Ak_new
        A[k - 1] = {
            (ql, s, qr): m @ R_factors[qr]
            for (ql, s, qr), m in A[k - 1].items()
            if qr in R_factors
        }
    nrm = math.sqrt(sum(float(np.sum(m * m)) for m in A[0].values()))
    for key in A[0]:
        A[0][key] /= nrm
    return A


def update_L_u1(Lk, Ak, trans_k):
    out = {}
    Ak_by_s = {0: [], 1: []}
    for (ql, s, qr), mat in Ak.items():
        Ak_by_s[s].append((ql, qr, mat))
    for ml, mr, sb, sk, c in trans_k:
        for ql_b, qr_b, Ab in Ak_by_s[sb]:
            for ql_k, qr_k, Ak_m in Ak_by_s[sk]:
                Lmat = Lk.get((ml, ql_b, ql_k))
                if Lmat is None:
                    continue
                term = c * (Ab.T @ Lmat @ Ak_m)
                key = (mr, qr_b, qr_k)
                if key in out:
                    out[key] += term
                else:
                    out[key] = term
    return out


def update_R_u1(Rk, Ak, trans_k):
    out = {}
    Ak_by_s = {0: [], 1: []}
    for (ql, s, qr), mat in Ak.items():
        Ak_by_s[s].append((ql, qr, mat))
    for ml, mr, sb, sk, c in trans_k:
        for ql_b, qr_b, Ab in Ak_by_s[sb]:
            for ql_k, qr_k, Ak_m in Ak_by_s[sk]:
                Rmat = Rk.get((mr, qr_b, qr_k))
                if Rmat is None:
                    continue
                term = c * (Ab @ Rmat @ Ak_m.T)
                key = (ml, ql_b, ql_k)
                if key in out:
                    out[key] += term
                else:
                    out[key] = term
    return out


def propose_u1_mps(L, W, g_opt, D_schedule, n_lanc_sched):
    N, mpo_trans = build_tile_mpo(L, W, g_opt)
    A = init_vdimer_u1_mps(N, d_pad=3, qmax=4, seed=11)

    def make_two_site(k):
        t1_by_mr = {}
        for ml, mr, sb, sk, c in mpo_trans[k]:
            t1_by_mr.setdefault(mr, []).append((ml, sb, sk, c))
        comb = {}
        for m_mid, mr, sb2, sk2, c2 in mpo_trans[k + 1]:
            for ml, sb1, sk1, c1 in t1_by_mr.get(m_mid, ()):
                comb[(ml, mr, sb1, sk1, sb2, sk2)] = (
                    comb.get((ml, mr, sb1, sk1, sb2, sk2), 0.0) + c1 * c2
                )
        by_phys = {}
        for (ml, mr, sb1, sk1, sb2, sk2), c in comb.items():
            if abs(c) > 1e-15:
                by_phys.setdefault((sb1, sb2, sk1, sk2), []).append((ml, mr, c))
        return by_phys

    Lenv = [None] * N
    Renv = [None] * N
    Lenv[0] = {(0, 0, 0): np.ones((1, 1))}
    Renv[N - 1] = {(0, 0, 0): np.ones((1, 1))}
    for k in range(N - 1, 0, -1):
        Renv[k - 1] = update_R_u1(Renv[k], A[k], mpo_trans[k])

    def get_dims(Ak, side):
        d = {}
        for (ql, _, qr), m in Ak.items():
            d[ql if side == "L" else qr] = m.shape[0 if side == "L" else 1]
        return d

    def solve2(k, nl):
        dl_map = get_dims(A[k], "L")
        dr_map = get_dims(A[k + 1], "R")
        bkeys, bshapes, th0 = [], {}, {}
        for ql, dl in dl_map.items():
            for s1 in (0, 1):
                qm = ql + (1 if s1 == 0 else -1)
                for s2 in (0, 1):
                    qr = qm + (1 if s2 == 0 else -1)
                    if qr in dr_map:
                        key = (ql, s1, s2, qr)
                        bkeys.append(key)
                        bshapes[key] = (dl, dr_map[qr])
                        M1 = A[k].get((ql, s1, qm))
                        M2 = A[k + 1].get((qm, s2, qr))
                        th0[key] = (
                            (M1 @ M2)
                            if (M1 is not None and M2 is not None)
                            else np.zeros((dl, dr_map[qr]))
                        )
        offsets, tot = {}, 0
        for key in bkeys:
            dl, dr = bshapes[key]
            offsets[key] = (tot, tot + dl * dr, dl, dr)
            tot += dl * dr
        v0 = np.zeros(tot)
        for key in bkeys:
            a, b, _, _ = offsets[key]
            v0[a:b] = th0[key].ravel()
        v0 /= np.linalg.norm(v0)
        Lk, Rk = Lenv[k], Renv[k + 1]
        t2 = make_two_site(k)
        grouped = {}
        for (sb1, sb2, sk1, sk2), lst in t2.items():
            ds_b = (1 if sb1 == 0 else -1) + (1 if sb2 == 0 else -1)
            ds_k = (1 if sk1 == 0 else -1) + (1 if sk2 == 0 else -1)
            for ml, mr, c in lst:
                for ql_b in dl_map:
                    qr_b = ql_b + ds_b
                    if qr_b not in dr_map:
                        continue
                    ob = offsets[(ql_b, sb1, sb2, qr_b)]
                    for ql_k in dl_map:
                        Lmat = Lk.get((ml, ql_b, ql_k))
                        if Lmat is None:
                            continue
                        qr_k = ql_k + ds_k
                        Rmat = Rk.get((mr, qr_b, qr_k))
                        if Rmat is None:
                            continue
                        ok = offsets[(ql_k, sk1, sk2, qr_k)]
                        gkey = (ok, ml, ql_b, ql_k)
                        if gkey not in grouped:
                            grouped[gkey] = (Lmat, [(ob, np.multiply(c, Rmat.T, order="C"))])
                        else:
                            grouped[gkey][1].append((ob, np.multiply(c, Rmat.T, order="C")))
        fast_ops = []
        for (ok, _, _, _), (Lmat, targets) in grouped.items():
            by_ob = {}
            for ob, cr in targets:
                if ob in by_ob:
                    by_ob[ob] = by_ob[ob] + cr
                else:
                    by_ob[ob] = cr
            fast_ops.append((ok, Lmat, list(by_ob.items())))

        del grouped, by_ob, targets

        def mv(vec):
            out = np.zeros(tot)
            for ok, Lm, tlist in fast_ops:
                LX = Lm @ vec[ok[0] : ok[1]].reshape(ok[2], ok[3])
                for ob, crT in tlist:
                    out[ob[0] : ob[1]] += (LX @ crT).ravel()
            return out

        V = [v0]
        Hsub = np.zeros((nl, nl))
        m = 1
        for j in range(min(nl, tot)):
            w = mv(V[j])
            for i in range(j + 1):
                Hsub[i, j] = Hsub[j, i] = 0.0
            for _ in range(2):
                for i in range(j + 1):
                    h = float(np.dot(V[i], w))
                    Hsub[i, j] += h
                    w -= h * V[i]
            for i in range(j):
                Hsub[j, i] = Hsub[i, j]
            nrm = float(np.linalg.norm(w))
            m = j + 1
            if j == min(nl, tot) - 1 or nrm < 1e-12:
                break
            V.append(w / nrm)
        _, ec = np.linalg.eigh(Hsub[:m, :m])
        bv = sum(ec[i, 0] * V[i] for i in range(m))
        return {
            key: bv[offsets[key][0] : offsets[key][1]].reshape(offsets[key][2], offsets[key][3])
            for key in bkeys
        }

    def svd_split(rb, Dlim, direction):
        by_qm = {}
        for (ql, s1, s2, qr), mat in rb.items():
            qm = ql + (1 if s1 == 0 else -1)
            by_qm.setdefault(qm, []).append((ql, s1, s2, qr, mat))
        svds, all_sv = {}, []
        for qm, items in by_qm.items():
            l_keys = sorted({(ql, s1) for (ql, s1, _, _, _) in items})
            r_keys = sorted({(s2, qr) for (_, _, s2, qr, _) in items})
            l_off, r_off, tot_l, tot_r = {}, {}, 0, 0
            for ql, s1 in l_keys:
                dl = next(m.shape[0] for (q1, p1, _, _, m) in items if q1 == ql and p1 == s1)
                l_off[(ql, s1)] = (tot_l, tot_l + dl)
                tot_l += dl
            for s2, qr in r_keys:
                dr = next(m.shape[1] for (_, _, p2, q2, m) in items if p2 == s2 and q2 == qr)
                r_off[(s2, qr)] = (tot_r, tot_r + dr)
                tot_r += dr
            M = np.zeros((tot_l, tot_r))
            for ql, s1, s2, qr, mat in items:
                a, b = l_off[(ql, s1)]
                c, d = r_off[(s2, qr)]
                M[a:b, c:d] = mat
            U, S, Vt = np.linalg.svd(M, full_matrices=False)
            svds[qm] = (U, S, Vt, l_off, r_off)
            for idx_s, sv in enumerate(S):
                all_sv.append((sv, qm, idx_s))
        all_sv.sort(reverse=True)
        keep = {}
        for sv, qm, _ in all_sv[:Dlim]:
            if sv > 1e-14 or not keep:
                keep[qm] = keep.get(qm, 0) + 1
        inv_n = 1.0 / math.sqrt(
            sum(float(np.sum(svds[qm][1][:cnt] ** 2)) for qm, cnt in keep.items())
        )
        Ak_n, Ak1_n = {}, {}
        for qm, cnt in keep.items():
            U, S, Vt, l_off, r_off = svds[qm]
            U, S, Vt = U[:, :cnt], S[:cnt] * inv_n, Vt[:cnt, :]
            Lp = U if direction == "R" else U * S[None, :]
            Rp = S[:, None] * Vt if direction == "R" else Vt
            for (ql, s1), (a, b) in l_off.items():
                Ak_n[(ql, s1, qm)] = Lp[a:b, :].copy()
            for (s2, qr), (c, d) in r_off.items():
                Ak1_n[(qm, s2, qr)] = Rp[:, c:d].copy()
        return Ak_n, Ak1_n

    Renv[0] = None
    def shift_center_right(k):
        by_right={}
        for (q,spin,r),a in A[k].items():
            by_right.setdefault(r,[]).append((q,spin,a))
        fixed={}
        rest={}
        for r,entries in by_right.items():
            entries.sort(key=lambda x:(x[0],x[1]))
            Q,R=np.linalg.qr(np.vstack([a for _,_,a in entries]),mode='reduced')
            offset=0
            for q,spin,a in entries:
                count=a.shape[0]
                fixed[q,spin,r]=Q[offset:offset+count]
                offset+=count
            rest[r]=R
        A[k]=fixed
        A[k+1]={(q,spin,r):rest[q]@a for (q,spin,r),a in A[k+1].items() if q in rest}
        Lenv[k+1]=update_L_u1(Lenv[k],A[k],mpo_trans[k])

    half_widths = [4]
    first_window = len(D_schedule)-len(half_widths)
    center_at = 0

    def window_edges(half_width):
        start=(L//2-half_width)*W
        end=(L//2+half_width)*W-1
        return sorted(set(range(start,end,7)) | {end})

    for sw, Dcur in enumerate(D_schedule):
        nl = n_lanc_sched[sw]
        if sw >= first_window:
            stage=sw-first_window
            cuts=window_edges(half_widths[stage])
            start,end=cuts[0],cuts[-1]
            future=(set(window_edges(half_widths[stage+1]))
                    if stage+1<len(half_widths) else set())
            for k in range(center_at,start):
                shift_center_right(k)
                Lenv[k]=None
                Renv[k+1]=None
            center_at=start
            for k in range(end+1,N):
                Renv[k]=None
            right_at_end=Renv[end]
            for lo,hi in zip(cuts,cuts[1:]):
                for j in range(hi-1,lo,-1):
                    if Renv[j] is None:
                        Renv[j]=update_R_u1(Renv[j+1],A[j+1],mpo_trans[j+1])
                for k in range(lo,hi):
                    rb=solve2(k,nl)
                    A[k],A[k+1]=svd_split(rb,Dcur,"R")
                    Lenv[k+1]=update_L_u1(Lenv[k],A[k],mpo_trans[k])
                    if k>lo: Lenv[k]=None
                    Renv[k+1]=None
            Renv[end]=right_at_end
            for lo,hi in reversed(list(zip(cuts,cuts[1:]))):
                for j in range(lo+1,hi):
                    Lenv[j]=update_L_u1(Lenv[j-1],A[j-1],mpo_trans[j-1])
                for k in range(hi-1,lo-1,-1):
                    rb=solve2(k,nl)
                    A[k],A[k+1]=svd_split(rb,Dcur,"L")
                    Renv[k]=update_R_u1(Renv[k+1],A[k+1],mpo_trans[k+1])
                    if k+1 not in future: Renv[k+1]=None
                    if k>start: Lenv[k]=None
            continue
        for k in range(N - 1):
            rb = solve2(k, nl)
            A[k], A[k + 1] = svd_split(rb, Dcur, "R")
            Lenv[k + 1] = update_L_u1(Lenv[k], A[k], mpo_trans[k])
            Renv[k + 1] = None
        Lenv[N - 1] = None
        Renv[N - 1] = {(0, 0, 0): np.ones((1, 1))}
        for k in range(N - 2, -1, -1):
            rb = solve2(k, nl)
            A[k], A[k + 1] = svd_split(rb, Dcur, "L")
            Renv[k] = update_R_u1(Renv[k + 1], A[k + 1], mpo_trans[k + 1])
            if k > 0:
                Lenv[k] = None
        Renv[0] = None
    del Lenv, Renv, mpo_trans

    # Convert to left-canonical form via QR
    used_prefix=(L//2+2)*W
    for k in range(used_prefix):
        by_qr = {}
        for (ql, s, qr), mat in A[k].items():
            by_qr.setdefault(qr, []).append((ql, s, mat))
        Ak_new, L_factors = {}, {}
        for qr, items in by_qr.items():
            items.sort(key=lambda t: (t[0], t[1]))
            dr = items[0][2].shape[1]
            tot_in = sum(t[2].shape[0] for t in items)
            M = np.zeros((tot_in, dr))
            off = 0
            for ql, s, mat in items:
                M[off : off + mat.shape[0], :] = mat
                off += mat.shape[0]
            Q, R = np.linalg.qr(M, mode="reduced")
            L_factors[qr] = R
            off = 0
            for ql, s, mat in items:
                Ak_new[(ql, s, qr)] = Q[off : off + mat.shape[0], :].copy()
                off += mat.shape[0]
        A[k] = Ak_new
        A[k + 1] = {
            (ql, s, qr): L_factors[ql] @ mat
            for (ql, s, qr), mat in A[k + 1].items()
            if ql in L_factors
        }
    return A[:used_prefix]


def matched_cell(base, left, right):
    """Align the right and left virtual bases of the periodic candidate."""
    # Compare canonical Schmidt bases shifted by one cell, contracting the
    # identical physical labels in the left portions of the two strips.
    shift = right-left
    initial = next(v for (q,s,r),v in base[shift].items() if q==0)
    overlap = {0: np.ones((1,initial.shape[0]),dtype=float)}
    for k in range(left):
        nxt = {}
        for (ql,s,qr), a in base[k].items():
            b = base[k+shift].get((ql,s,qr))
            if b is None or ql not in overlap:
                continue
            t = (a.T @ overlap[ql]) @ b
            nxt[qr] = nxt.get(qr,0)+t
        scale=max(np.max(np.abs(m)) for m in nxt.values())
        require(scale>0, "vanishing mixed transfer")
        overlap = {q:m/scale for q,m in nxt.items()}
    glue = {}
    for q,m in overlap.items():
        # The polar factor maps the left basis of the cell to the translated
        # basis at its right boundary. Rectangular polar maps are allowed.
        U, _, Vt = np.linalg.svd(m,full_matrices=False)
        glue[q]=(U@Vt).T
    head = {(q,s,r):glue[q]@a for (q,s,r),a in base[left].items() if q in glue}
    return [head]+base[left+1:right]


def make_period(base, W):
    # Match the virtual bases, then propose near-isometries by thin SVD.
    left,right=10*W,14*W
    raw=matched_cell(base,left,right)
    cell=[]
    for tensor in raw:
        by_r={}
        for (q,s,r),a in tensor.items():
            by_r.setdefault(r,[]).append((q,s,a))
        fixed={}
        for r,parts in by_r.items():
            parts.sort(key=lambda p:(p[0],p[1]))
            stack=np.vstack([a for _,_,a in parts])
            # thin SVD computes the closest isometry; output is only a proposal
            U,_,Vt=np.linalg.svd(stack,full_matrices=False)
            V=U@Vt
            require(V.shape==stack.shape,"isometry shape")
            off=0
            for q,s,a in parts:
                n=a.shape[0]
                fixed[q,s,r]=V[off:off+n]
                off+=n
        cell.append(fixed)
    return cell


# From strip_data.py
PERIOD = 4


WIDTH = 6


GRID = 1 << 50


GENERATOR_PERMUTATIONS = ((1, 2, 0, 3), (0, 2, 3, 1), (1, 3, 2, 0), (1, 2, 3, 0))


VERTICAL_PARAMETERS = ((547, -3476, 824, 137), (4290, 268, 824, -1781))


def permutation(perm):
    """Map a ket to the same bits in the given output order."""
    size = 1 << len(perm)
    source = np.arange(size)
    target = np.zeros(size, dtype=int)
    for bit in perm:
        target = 2 * target + ((source >> (len(perm) - 1 - bit)) & 1)
    matrix = np.zeros((size, size), dtype=np.int64)
    matrix[target, source] = 1
    return matrix


@lru_cache(None)
def swap(n, a, b):
    order = list(range(n))
    order[a], order[b] = order[b], order[a]
    return permutation(order)


@lru_cache(None)
def q_operator(n, a, b):
    return 2 * swap(n, a, b) - np.eye(1 << n, dtype=np.int64)


def generators():
    result = []
    for perm in GENERATOR_PERMUTATIONS:
        matrix = permutation(perm)
        result.append(matrix - matrix.T)
    return np.stack(result)


def periodic_key(sites):
    if not sites:
        return sites
    shift = sites[0] // (PERIOD * WIDTH) * (PERIOD * WIDTH)
    return tuple(site - shift for site in sites)


def strip_site(site, width=WIDTH):
    x, y = site
    strip, row = divmod(y - 1, width)
    return strip, width * x + row


def old_gate(site, width=WIDTH):
    x, y = site
    strip, row = divmod(y - 1, width)
    if row in (width - 2, width - 1):
        return (x, strip), row - width + 2
    if row in (0, 1):
        return (x, strip - 1), row + 2
    return None


def old_gate_sites(key, width=WIDTH):
    x, strip = key
    return tuple((x, width * strip + row) for row in range(width - 1, width + 3))


def bond_partner(site):
    x, y = site
    return x + (1 if y % 2 == 0 else -1), y + (1 if x % 2 == 0 else -1)


def physical_bonds(width=WIDTH, period=PERIOD):
    """Each unoriented bond orbit has one representative."""
    for x in range(period):
        for y in range(1, width + 1):
            site = (x, y)
            yield "square", (site, (x + 1, y))
            yield "square", (site, (x, y + 1))
            if x % 2 == 0:
                yield "dimer", (site, bond_partner(site))


def incident_bonds(support):
    edges = set()
    for x, y in support:
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            edges.add(("square", tuple(sorted(((x, y), (x + dx, y + dy))))))
        edges.add(("dimer", tuple(sorted(((x, y), bond_partner((x, y)))))))
    return sorted(edges)


# From seam.py
PAULI = np.array([[[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, 1], [-1, 0]]])


KINDS = ("dimer", "square")


def packed_density(center, legs):
    positions = sorted(site for _, sites in legs for site in sites)
    n = len(positions)
    axes = []
    shape = []
    for _, sites in legs:
        indices = [positions.index(site) for site in sites]
        axes.extend(indices + [n + i for i in indices])
        shape.append(4 ** len(indices))
    return center.reshape((2,) * (2 * n)).transpose(axes).reshape(shape)


class FirstLayer:
    def plan(self, sites):
        """Get local circuit inputs and outputs for a requested set of physical sites."""
        old_outputs = defaultdict(list)
        inputs = defaultdict(list)
        for index, site in enumerate(sites):
            location = old_gate(site, self.width)
            if location is None:
                strip, idx = strip_site(site, self.width)
                inputs[strip].append((index, (idx,)))
            else:
                key, slot = location
                old_outputs[key].append((index, slot))

        label = len(sites)
        gates = []
        for key, outputs in old_outputs.items():
            x, strip = key
            gate_sites = old_gate_sites(key, self.width)
            for offset, pair in enumerate((gate_sites[:2], gate_sites[2:])):
                inputs[strip + offset].append((label + offset, tuple(strip_site(s, self.width)[1] for s in pair)))
            gates.append((x % len(self.gates), tuple(slot for _, slot in outputs),
                          [label, label + 1] + [idx for idx, _ in outputs]))
            label += 2
        return gates, inputs


def translate(sites, horizontal):
    return tuple((x + horizontal, y) for x, y in sites)


def one_spin(operator, n, slot):
    return np.kron(np.kron(np.eye(1 << slot, dtype=int), operator),
                   np.eye(1 << (n - slot - 1), dtype=int))


# From verify_plaquette.py
CHANNEL_GRID = 1 << 45


CELL_SITES = PERIOD * WIDTH


@dataclass(frozen=True)
class Interval:
    center: Fraction = Fraction(0)
    radius: Fraction = Fraction(0)

    def __add__(self, other):
        return Interval(self.center + other.center, self.radius + other.radius)

    def scale(self, factor):
        return Interval(self.center * factor, self.radius * abs(factor))

    @property
    def upper(self):
        return self.center + self.radius

    def contains(self, value):
        return abs(self.center - value) <= self.radius


def sqrt_upper(value):
    if value < 0:
        raise ValueError("Square root needs a nonnegative input")
    numerator = value.numerator * GRID**2
    denominator = value.denominator
    k = math.isqrt(numerator // denominator)
    return Fraction(k + (k * k * denominator != numerator), GRID)


def exact_inverse(matrix):
    original = np.asarray(matrix, dtype=object)
    n = len(original)
    rows = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
            for i, row in enumerate(original)]
    for column in range(n):
        pivot_row = next(i for i in range(column, n) if rows[i][column])
        rows[column], rows[pivot_row] = rows[pivot_row], rows[column]
        pivot = rows[column][column]
        rows[column] = [value / pivot for value in rows[column]]
        for i in range(n):
            if i != column and rows[i][column]:
                factor = rows[i][column]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[column])]
    inverse = np.array([row[n:] for row in rows], dtype=object)
    if not np.array_equal(original @ inverse, np.eye(n, dtype=int)):
        raise ValueError("Invalid rational inverse")
    return inverse


def exact_gate(parameters):
    basis = generators().astype(object)
    if len(parameters) != len(basis):
        raise ValueError("Expected one parameter per spin permutation generator")
    skew = sum(p * g for p, g in zip(parameters, basis))
    eye = np.eye(len(skew), dtype=object)
    if not np.array_equal(skew, -skew.T):
        raise ValueError("Invalid spin generator")
    result = exact_inverse(eye - skew) @ (eye + skew)
    if not np.array_equal(result.T @ result, eye):
        raise ValueError("Invalid rational rotation")
    return result


@lru_cache(None)
def rational_dual_basis(n):
    dimension = 1 << n
    basis = [np.eye(dimension, dtype=np.int64)]
    basis.extend(q_operator(n, *p) for p in itertools.combinations(range(n), 2))
    if n == 4:
        for a, b, c in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
            basis.append(q_operator(n, 0, a) @ q_operator(n, b, c))
    rows = np.array(basis).reshape(len(basis), -1)
    dual = exact_inverse(rows @ rows.T) @ rows
    return dual.reshape(-1, dimension, dimension)


def round_array(matrix, grid):
    integers = [round(Fraction(value) * grid) for value in matrix.flat]
    if max(map(abs, integers), default=0) >= 1 << 53:
        raise ValueError("Dyadic center cannot be stored exactly in binary64")
    return np.asarray(integers, dtype=np.float64).reshape(matrix.shape) / grid


def exact_channel(gate, retained):
    rest = tuple(i for i in range(4) if i not in retained)
    k = len(retained)
    moved = gate.reshape((2,) * 4 + (16,)).transpose(retained + rest + (4,))
    blocks = moved.reshape(1 << k, 1 << (4 - k), 16)
    product = np.empty((16, 16, 1 << k, 1 << k), dtype=object)
    for a, b in itertools.product(range(1 << k), repeat=2):
        product[:, :, a, b] = blocks[a].T @ blocks[b]
    axes = (0, 2, 1, 3) + tuple(i for j in range(k) for i in (4 + j, 4 + k + j))
    return product.reshape((4, 4, 4, 4) + (2,) * (2 * k)).transpose(axes).reshape(
        (16, 16) + (4,) * k)


def bind_tensor(exact, exact_frobenius_upper):
    rounded = round_array(exact, CHANNEL_GRID)
    radius = sqrt_upper(Fraction(exact.size)) / (2 * CHANNEL_GRID)
    return rounded, exact_frobenius_upper, radius


def contract(parts):
    """Contract dyadic inputs with exact rational forward-error accounting."""
    if len(parts) > 6 or any(n + e > 1024 or not np.isfinite(a).all() for a, _, n, e in parts):
        raise ValueError("Contraction outside the binary64 range argument")
    label_counts = Counter(label for _, labels, _, _ in parts for label in labels)
    if any(count != 2 for count in label_counts.values()):
        raise ValueError("Contraction expects pairwise labels")
    args = []
    for values, labels, _, _ in parts:
        args.extend((values, list(labels)))
    path = np.einsum_path(*args, [], optimize=("greedy", 2_000_000))[0][1:]
    for pair in path:
        if len(pair) != 2 or pair[0] == pair[1]:
            raise ValueError("Contraction expects pairwise products")
        a, i, na, ea = parts[pair[0]]
        b, j, nb, eb = parts[pair[1]]
        for index in sorted(pair, reverse=True):
            parts.pop(index)
        common = tuple(label for label in i if label in j)
        ai = tuple(i.index(label) for label in common)
        bj = tuple(j.index(label) for label in common)
        d = math.prod(a.shape[k] for k in ai)
        k = 2 * d + 2
        gamma = Fraction(k, (1 << 53) - k)
        center = np.tensordot(a, b, axes=(ai, bj))
        labels = tuple(label for label in (*i, *j) if label not in common)
        radius = (na + ea) * (nb + eb) * (1 + gamma) - na * nb
        parts.append((center, labels, na * nb, radius))
    if len(parts) != 1 or parts[0][1] or not np.isfinite(parts[0][0]):
        raise ValueError("Contraction did not produce a finite scalar")
    return Interval(Fraction(float(parts[0][0])), parts[0][3])


class CheckedLayer(FirstLayer):
    def __init__(self, data, parameters=VERTICAL_PARAMETERS):
        self.strip_data = data
        self.width = WIDTH
        self.gates = tuple(exact_gate([Fraction(p, 100_000) for p in row])
                           for row in parameters)

    @lru_cache(None)
    def channel(self, x, slots):
        matrix = exact_channel(self.gates[x % len(self.gates)], slots)
        return bind_tensor(matrix, sqrt_upper(Fraction(1 << (4 + len(slots)))))


# From refined.py
def integer_matrix(matrix):
    """Return an integer numerator with a shared positive denominator."""
    denominator = math.lcm(*(Fraction(value).denominator for value in matrix.flat))
    values = np.array([int(value * denominator) for value in matrix.flat], dtype=object)
    return values.reshape(matrix.shape), denominator


@lru_cache(None)
def integer_duals(n):
    basis = rational_dual_basis(n)
    return integer_matrix(basis.reshape(len(basis), -1))


def moment_intervals(data, sites):
    key = periodic_key(sites)
    if len(key) == 4:
        entries = data.quads[key]
    else:
        entries = [(Fraction(1), Fraction(0))]
        entries += [data.pairs[periodic_key(p)] for p in itertools.combinations(key, 2)]
    return tuple(Interval(center, radius) for center, radius in entries)


def multiply_intervals(a, b):
    radius = abs(a.center) * b.radius + abs(b.center) * a.radius + a.radius * b.radius
    return Interval(a.center * b.center, radius)


class ExactBaseline:
    """Evaluate the first layer in the moment basis before interval propagation."""

    def __init__(self, layer):
        self.data = layer.strip_data
        self.gates = tuple(integer_matrix(gate) for gate in layer.gates)

    @lru_cache(None)
    def pull_gate(self, parity, slots):
        v, d = self.gates[parity]
        z = np.eye(16, dtype=object)
        for location in slots:
            z = z @ one_spin(PAULI[0], 4, location).astype(object)
        return v.T @ z @ v, d * d

    def bond(self, sites):
        slots = defaultdict(list)
        supports = []
        numerators = []
        denominator = 1
        for site in sites:
            gate = old_gate(site)
            if gate is None:
                supports.append(site)
                numerators.append(PAULI[0].astype(object))
            else:
                key, slot = gate
                slots[key].append(slot)
        for key, locations in slots.items():
            supports.extend(old_gate_sites(key))
            matrix, scale = self.pull_gate(key[0] % len(self.gates), tuple(locations))
            numerators.append(matrix)
            denominator *= scale
        matrix = numerators[0]
        for item in numerators[1:]:
            matrix = np.kron(matrix, item)

        by_strip = defaultdict(list)
        for index, site in enumerate(supports):
            strip, phase = strip_site(site)
            by_strip[strip].append((phase, index))
        groups = tuple(tuple(sorted(items)) for items in by_strip.values())
        if len(groups) not in (1, 2) or any(len(group) > 4 for group in groups):
            raise ValueError("First-layer geometry exceeds the moment basis")
        order = tuple(index for group in groups for _, index in group)
        if len(order) != len(set(supports)):
            raise ValueError("First-layer inputs repeat a site")
        n = len(order)
        axes = tuple(axis for group in groups
                     for shift in (0, n) for _, index in group for axis in (index + shift,))
        shapes = tuple(4 ** len(group) for group in groups)
        flat = matrix.reshape((2,) * (2 * n)).transpose(axes).reshape(shapes)
        left, lden = integer_duals(len(groups[0]))
        left_intervals = moment_intervals(self.data, tuple(i for i, _ in groups[0]))
        coeff = left @ flat
        scale = Fraction(3, 4 * denominator * lden)
        if len(groups) == 1:
            return sum((entry.scale(scale * q) for entry, q in zip(left_intervals, coeff) if q), Interval())
        right, rden = integer_duals(len(groups[1]))
        right_intervals = moment_intervals(self.data, tuple(i for i, _ in groups[1]))
        coeff = coeff @ right.T
        scale /= rden
        return sum((multiply_intervals(a, b).scale(scale * coeff[i, j])
                    for i, a in enumerate(left_intervals) for j, b in enumerate(right_intervals) if coeff[i, j]),
                   Interval())

    def energy(self):
        result = {kind: Interval() for kind in KINDS}
        for kind, sites in physical_bonds():
            result[kind] += self.bond(sites).scale(Fraction(1, CELL_SITES))
        return result


@lru_cache(None)
def lift_indices(inner, n):
    dim = 1 << n
    indices = np.arange(dim)
    code = np.zeros(dim, dtype=int)
    for index in inner:
        code = 2 * code + ((indices >> (n - 1 - index)) & 1)
    mask = (1 << n) - 1 - sum(1 << (n - 1 - index) for index in inner)
    same_exterior = (indices[:, None] & mask) == (indices & mask)
    return code, same_exterior


def lift(matrix, support, union):
    code, same_exterior = lift_indices(tuple(union.index(site) for site in support), len(union))
    return np.where(same_exterior, matrix[np.ix_(code, code)], 0)


# From ../upper-fast/gauge.py
def propose_gauge(cell, rounds=7, refine=2):
    n = len(cell)
    sizes = [{q:a.shape[0] for (q,s,r),a in tile.items()} for tile in cell]
    start = min(range(n),key=lambda i:sum(sizes[i].values()))
    total = sum(sizes[start].values())
    rho = {q:np.eye(d)/total for q,d in sizes[start].items()}
    order = [(start-1-k)%n for k in range(n)]
    for _ in range(rounds):
        for j in order:
            prev = {}
            for (q,s,r),a in cell[j].items():
                y = (a@rho[r])@a.T
                prev[q] = prev[q]+y if q in prev else y
            rho = prev
        tr = sum(float(np.trace(a)) for a in rho.values())
        rho = {q:.5*(a+a.T)/tr for q,a in rho.items()}
    bases = [None]*n
    norms = [None]*n
    vals, vec = {}, {}
    for q,mat in rho.items():
        u,v = np.linalg.eigh(mat)
        vals[q] = np.sqrt(np.maximum(0,u))[::-1].copy()
        vec[q] = v[:,::-1].copy()
    for lap in range(refine):
        for j in order:
            factors = {r:vec[r]*vals[r] for r in vec}
            y = {q:[] for q in sizes[j]}
            for (q,s,r),a in cell[j].items():
                y[q].append(a@factors[r])
            vec,vals = {},{}
            for q,parts in y.items():
                a = np.concatenate(parts,axis=1)
                left, weights, _ = np.linalg.svd(a,full_matrices=False)
                vec[q] = left
                vals[q] = weights
            norms[j], bases[j] = vals,vec
    for j in range(n):
        for q in list(norms[j]):
            keep = norms[j][q] > 1.e-8
            if not np.any(keep):
                del norms[j][q], bases[j][q]
                continue
            bases[j][q] = bases[j][q][:,keep]
            norms[j][q] = norms[j][q][keep]
    prop = []
    for j,tile in enumerate(cell):
        t = {}
        for key,a in tile.items():
            q,s,r = key
            if q not in bases[j] or r not in bases[(j+1)%n]:
                continue
            t[key] = np.ascontiguousarray((bases[j][q].T@a)@bases[(j+1)%n][r])
        prop.append(t)
    return prop,norms


# From ../upper-fast/check_channel.py
def channel_assert(cond, reason):
    if not cond:
        raise ValueError(reason)


def validate_channel(tensors, weights):
    n = len(tensors)
    channel_assert(1 <= n == len(weights) <= 64, "invalid cell period")
    for diag in weights:
        channel_assert(0 < sum(map(len, diag.values())) <= 768,"bad virtual dimension")
        z = Fraction(0)
        for q,d in diag.items():
            channel_assert(d.ndim == 1 and len(d) <= 288 and d.dtype == np.float64
                           and np.all((2.**-32 <= d) & (d < 2.)), "invalid Schmidt weights")
            z += sum(Fraction(float(x))**2 for x in d)
        channel_assert(abs(z-1) <= Fraction(1,10**12), "virtual mass outside budget")

    def gram(rows):
        a = np.vstack(rows)
        channel_assert(a.shape[0] <= 576 and a.shape[1] <= 288 and
                       np.all(np.isfinite(a)) and np.max(abs(a)) < 2, "invalid frame")
        residual = a.T@a - np.eye(a.shape[1])
        return float(np.max(np.sum(abs(residual), axis=1)))

    worst = 0.
    for j,tile in enumerate(tensors):
        left, right = weights[j],weights[(j+1)%n]
        direct = {r:[] for r in right}
        other = {q:[] for q in left}
        for (q,s,r),a in tile.items():
            channel_assert(s in (0,1) and r == q+1-2*s and
                           a.shape == (len(left[q]),len(right[r])) and
                           a.dtype == np.float64 and np.max(abs(a)) < 2, "invalid charge block")
            a[abs(a)<2.**-200] = 0.
            direct[r].append(a)
            other[q].append((a*right[r]/left[q][:,None]).T)
        for blocks in (direct,other):
            for rows in blocks.values():
                channel_assert(1 <= len(rows) <= 2, "incomplete charge block")
                defect = gram(rows)
                channel_assert(0 <= defect <= 5.e-10,"excessive channel Gram residual")
                worst = max(worst,defect)
    print("Maximum measured two-sided channel defect",worst,flush=True)
    return worst


def word_matchings(sites):
    if not sites:
        return [()]
    return [((sites[0],sites[j]),)+rest for j in range(1,len(sites))
            for rest in word_matchings(sites[1:j]+sites[j+1:])]


def transfer_prices(cell, weights):
    """Choose separate completion factors and error bounds for each site."""
    costs = []
    for j,tile in enumerate(cell):
        left, right = weights[j], weights[(j+1)%len(cell)]
        d = max(max(map(len,left.values())),max(map(len,right.values())))
        dim = max(sum(map(len,left.values())),sum(map(len,right.values())))
        root = math.isqrt(dim-1)+1
        x,y = {r:[] for r in right}, {q:[] for q in left}
        for (q,s,r),a in tile.items():
            x[r].append(a)
            y[q].append((a*right[r]/left[q][:,None]).T)
        residual = 0.
        for rows in list(x.values())+list(y.values()):
            mat = np.vstack(rows)
            e = float(np.max(np.sum(abs(mat.T@mat-np.eye(mat.shape[1])),axis=1)))
            channel_assert(0<=e<=5.e-10,"channel residual outside cap")
            residual = max(residual,e)
        eta = (Fraction(residual)*Fraction(10001,10000)
               + Fraction(d*(4*d+32),1<<53) + Fraction(3,10**12))
        channel_assert(eta < Fraction(1,10**9),"excessive completion")
        cost = (3*eta+Fraction(3*(4*d+8)*d*root,2<<53))*Fraction(10001,10000)
        costs.append(Fraction(math.ceil(cost*10**14)+1,10**14))
    return costs


def pages_for_measurement(supports, n):
    """Place each support in a common periodic window, without imposing reflection."""
    shelves = {}
    for sites in sorted(set(supports),key=lambda row:(-len(row),row)):
        channel_assert(len(sites) in (2,4,6,8) and tuple(sorted(set(sites)))==sites
            and sites[-1]-sites[0]<64,"invalid support")
        for page in shelves:
            shift = next((i-sites[0] for i in page if (i-sites[0])%n==0 and
                          all((j+i-sites[0]) in page for j in sites)),None)
            if shift is not None:
                shelves[page].append((sites,tuple(page.index(t+shift) for t in sites)))
                break
        else:
            shelves[sites]=[(sites,tuple(range(len(sites))))]
    return shelves


def matching_terms(page, requests):
    """Group paired Pauli words by the parities of the left counts."""
    mid = len(page)//2
    runs = {}
    ans = {}
    for sites,positions in requests:
        matches = word_matchings(positions)
        ans[sites]=[Fraction(0)]*len(matches)
        for j,matching in enumerate(matches):
            for letters in itertools.product("ZXJ", repeat=len(matching)):
                word = ["I"]*len(page)
                for label,(u,v) in zip(letters,matching):
                    word[u]=word[v]=label
                a,b="".join(word[:mid]),"".join(word[mid:])
                parity=tuple(a.count(t)%2 for t in "ZXJ")
                links=runs.setdefault(parity,{})
                links.setdefault((a,b),[]).append((sites,j,(-1)**letters.count("J")))
    return runs,ans


def channel_moments(cell, supports, budget):
    mats, weights = propose_gauge(cell)
    validate_channel(mats,weights)
    n = len(mats)
    costs = transfer_prices(mats,weights)
    orders = [
        [{(q,s):(r,v) for (q,s,r),v in tile.items()} for tile in mats],
        [{(r,s):(q,v.T) for (q,s,r),v in tile.items()} for tile in mats]]
    letters = {"I":((0,0,1),(1,1,1)), "Z":((0,0,1),(1,1,-1)),
               "X":((0,1,1),(1,0,1)), "J":((0,1,1),(1,0,-1))}
    def move(x,j,op,reverse):
        tile = orders[reverse][j%n]
        out = {}
        for u,v,sgn in letters[op]:
            for (q,r),a in x.items():
                f,g=tile.get((q,u)),tile.get((r,v))
                if f is None or g is None:
                    continue
                tag=f[0],g[0]
                prod=(f[1].T@a)@g[1]
                if tag not in out:
                    out[tag]=prod if sgn==1 else -prod
                elif sgn==1:
                    out[tag]+=prod
                else:
                    out[tag]-=prod
        for b in out.values():
            b[abs(b)<2.**-200]=0.
        return out

    def bank(sites, keys, cut, reverse):
        boundary=(sites[-1]+1 if reverse else sites[0])%n
        start = {(q,q):np.diag(d*d) if reverse else np.eye(len(d))
                 for q,d in weights[boundary].items()}
        order = range(sites[-1],cut-1,-1) if reverse else range(sites[0],cut)
        root = {}
        for index,k in enumerate(keys):
            vals=dict(zip(sites,k))
            node=root
            for j in order:
                op=vals.get(j,"I")
                node=node.setdefault(op,{})
            channel_assert(None not in node,"repeated prefix word")
            node[None]=index
        ans = [None]*len(keys)
        def visit(tree,x,p):
            if p==len(order):
                ans[tree[None]]=x
                return
            for letter,child in tree.items():
                visit(child,move(x,order[p],letter,reverse),p+1)
        visit(root,start,0)
        return ans

    def join(a,b):
        out = np.zeros((len(a),len(b)))
        total = 0
        shared = set().union(*a).intersection(set().union(*b))
        for key in sorted(shared):
            ai = [i for i,x in enumerate(a) if key in x]
            bi = [i for i,x in enumerate(b) if key in x]
            x = np.stack([a[i][key] for i in ai]).reshape(len(ai),-1)
            y = np.stack([b[i][key] for i in bi]).reshape(len(bi),-1)
            channel_assert(x.shape[1]==y.shape[1],"wrong cut dimension")
            slab=np.ix_(ai,bi)
            for j in range(0,x.shape[1],2048):
                out[slab] += x[:,j:j+2048]@y[:,j:j+2048].T
                total += 1
        channel_assert(total<=4096 and np.isfinite(out).all() and np.max(abs(out))<=1.001,
                       "unbounded transfer inner products")
        return out

    def group(page,requests):
        runs,values=matching_terms(page,requests)
        mid=len(page)//2
        cut=(page[mid-1]+page[mid]+1)//2
        error=sum(costs[t%n] for t in range(page[0],page[-1]+1))+Fraction(1,10**10)
        channel_assert(error<=budget,"transfer error exceeds budget")
        for links in runs.values():
            l=sorted({p[0] for p in links})
            r=sorted({p[1] for p in links})
            li={k:i for i,k in enumerate(l)}
            ri={k:i for i,k in enumerate(r)}
            a=bank(page[:mid],l,cut,0)
            b=bank(page[mid:],r,cut,1)
            scores=join(a,b)
            del a,b
            for (u,v),terms in links.items():
                z=Fraction(float(scores[li[u],ri[v]]))
                for sites,j,sgn in terms:
                    values[sites][j]+=sgn*z
        return {key: [(z,error*(3**(len(key)//2))) for z in row] for key,row in values.items()}

    answer={}
    pages=pages_for_measurement(supports,n)
    for page,requests in pages.items():
        answer.update(group(page,requests))
    channel_assert(set(answer)==set(supports),"missing Pauli moment support")
    print("Windows, supports, moments, largest per-site error",len(pages),len(answer),
          sum(map(len,answer.values())),float(max(costs)),flush=True)
    return answer

# From ../upper-fast/checked_gate.py
QGRID = 1 << 47


def cayley_witness(candidate):
    nums, den = candidate["numerators"], candidate["denominator"]
    n = len(candidate["support"])
    assert n in (4,6,8) and type(den) is int and 0 < den < (1 << 28)
    assert all(type(x) is int and abs(x)<den for x in nums)
    assert den + 2 * sum(map(abs, nums)) < (1 << 30)
    size = 1 << n
    perms = candidate["permutations"]
    skew = np.zeros((size, size),dtype=np.int64)
    if perms is None:
        assert n==4 and len(nums)==len(generators())
        for x,op in zip(nums,generators()):
            skew += x*op
    else:
        assert len(perms)==len(nums)
        for x,perm in zip(nums,perms):
            assert sorted(perm)==list(range(n))
            p = permutation(perm)
            skew += x*(p-p.T)
    assert np.array_equal(skew.T, -skew)
    charge = np.array([bin(i).count("1") for i in range(size)])
    assert not np.any(skew[charge[:,None]!=charge])
    sectors = []
    residual_sq = 0
    for m in range(n+1):
        ids = np.flatnonzero(charge==m)
        a = den * np.eye(len(ids),dtype=np.int64)-skew[np.ix_(ids,ids)]
        b = a.T.copy()
        proposal = np.linalg.solve(a.astype(float),b.astype(float))
        assert np.max(abs(proposal))<1.01
        x = np.rint(proposal*QGRID).astype(np.int64)
        # The induced infinity norms of A and B are below 2^30. Split
        # the residual before multiplying so the two pieces fit int64.
        hi,lo = np.divmod(x,1<<23)
        r0 = a@hi - b*(QGRID >> 23)
        assert int(np.max(abs(r0))) < (1 << 37)
        r = r0*(1<<23) + a@lo
        residual_sq += sum(int(v)**2 for v in r.flat)
        digits = []
        for _ in range(2):
            x1, d = np.divmod(x,1<<16)
            digits.append(d)
            x=x1
        digits.append(x)
        assert max(int(np.max(abs(z))) for z in digits)<1<<16
        sectors.append((ids,digits))
    residual = sqrt_upper(Fraction(residual_sq,(den*QGRID)**2))
    assert residual < Fraction(1,10**9)
    print("Cayley gate Frobenius error at most",float(residual),flush=True)
    return size, sectors, residual


def rotated_word(size, sectors, signs):
    """Return a signed dyadic approximation to 3/4 times U'ZU - Z."""
    assert signs.dtype == np.int64 and np.all(abs(signs)==1)
    op = -np.diag(signs)*(3*QGRID)
    for ids, digits in sectors:
        assert len(ids)<=70
        accum = np.zeros((len(ids),len(ids)),dtype=object)
        for i,d in enumerate(digits):
            for j,e in enumerate(digits):
                small = d.T@(signs[ids,None]*e)
                accum += small.astype(object)*(1<<(16*(i+j)))
        rounded = (3*accum + QGRID//2)//QGRID
        assert max(abs(int(v)) for v in rounded.flat)<4*QGRID
        op[np.ix_(ids,ids)] += rounded.astype(np.int64)
    assert int(abs(op).max())<8*QGRID and np.array_equal(op,op.T)
    return op


def small_energy(layer, sites, observable):
    """Contract a dyadic observable. Handle the gate error on the true state."""
    gates, inputs = layer.plan(sites)
    parts = []
    for x, slots, labels in gates:
        channel,norm,radius = layer.channel(x, slots)
        parts.append((channel, tuple(labels), norm, radius))
    density_factor = Fraction(1)
    for legs in inputs.values():
        indices = tuple(sorted(i for _,positions in legs for i in positions))
        center,radius = layer.strip_data.certified_marginal(indices)
        scaled = np.ldexp(center,50)
        assert 0 <= radius < 1 and np.array_equal(scaled,np.rint(scaled))
        packed = packed_density(center,legs)
        parts.append((packed,tuple(i for i,_ in legs),1+radius,Fraction(0)))
        density_factor *= 1 + radius
    n = len(sites)
    assert n<=9 and observable.shape==(1<<n,1<<n)
    assert int(abs(observable).max())<8*QGRID
    norm = Fraction(int(abs(observable).sum(axis=1).max()),4*QGRID)
    axes = tuple(i for j in range(n) for i in (j,j+n))
    tensor = observable.reshape((2,)*(2*n)).transpose(axes).reshape((4,)*n)
    z = np.ldexp(tensor.astype(np.float64),-49)
    parts.append((z,tuple(range(n)),norm*sqrt_upper(Fraction(1<<n)),Fraction(0)))
    estimate = contract(parts)
    return Interval(estimate.center,estimate.radius+(density_factor-1)*norm)


# From search_staggered.py
def bridges_between(a, b):
    for kind, edge in incident_bonds(a):
        if any(site in b for site in edge):
            x = next(site for site in edge if site in a)
            y = next(site for site in edge if site in b)
            yield KINDS.index(kind), a.index(x), b.index(y)


def periodic_bond(kind, edge):
    x = min(u for u, _ in edge) // 4 * 4
    y = (min(v for _, v in edge) - 1) // 6 * 6
    return kind, tuple(sorted((u - x, v - y) for u, v in edge))


def staggered_cover(groups):
    images = [frozenset((x + dx, y + dy) for x, y in group)
              for group in groups for dx in (-4, 0, 4) for dy in (-6, 0, 6)]
    if sum(map(len, images)) != len(set().union(*images)):
        raise ValueError("Staggered seam gates overlap")
    actual = {periodic_bond(k, edge): sum(bool(set(edge) & gate) for gate in images)
              for k, edge in physical_bonds()}
    single = Counter(periodic_bond(k, edge) for group in groups for k, edge in incident_bonds(group))
    shared = Counter()
    for a, b in ((groups[0], groups[1]), (groups[1], translate(groups[0], 4))):
        for kind, i, j in bridges_between(a, b):
            shared[periodic_bond(KINDS[kind], (a[i], b[j]))] += 1
    if single != Counter({k: n for k, n in actual.items() if n}):
        raise ValueError("Incomplete single-gate coverage for staggered gates")
    if shared != Counter({k: 1 for k, n in actual.items() if n == 2}):
        raise ValueError("Incomplete bridge coverage for staggered gates")


# From verify_thin.py
def bridge_gamma(operations):
    if not 0 <= operations < 1 << 53:
        raise ValueError("Float roundoff operation count outside the proof")
    return Fraction(operations, (1 << 53) - operations)


def bounded_matrix(values, norm, error):
    if not np.isfinite(values).all() or not 0 <= norm + error <= (1 << 24):
        raise ValueError("Matrix outside the binary64 roundoff proof")
    return values, norm, error


def exact_matrix(matrix, norm):
    return bounded_matrix(*bind_tensor(matrix, norm))


def bounded_transpose(matrix):
    value, norm, error = matrix
    return value.T, norm, error


def bounded_product(left, right):
    a, na, ea = left
    b, nb, eb = right
    norm = na * nb
    error = (na + ea) * (nb + eb) * (1 + bridge_gamma(2 * a.shape[1] + 2)) - norm
    return bounded_matrix(a @ b, norm, error)


def observed_norm_upper(matrix):
    rows = np.max(np.sum(np.abs(matrix), axis=1))
    columns = np.max(np.sum(np.abs(matrix), axis=0))
    return Fraction(float(max(rows, columns))) / (1 - bridge_gamma(2 * len(matrix)))


# From haar_eight.py
@lru_cache(None)
def pair_matchings(sites):
    if not sites:
        return ((),)
    return tuple(((sites[0], sites[j]),) + rest for j in range(1, len(sites))
                 for rest in pair_matchings(sites[1:j] + sites[j + 1:]))


def gram_entry(left, right):
    """Count the independent equal-Pauli choices on the two matching cycles."""
    vertices = {site: site for pair in left for site in pair}
    for a, b in left + right:
        u, v = vertices[a], vertices[b]
        vertices = {key: u if value == v else value for key, value in vertices.items()}
    return 3 ** len(set(vertices.values()))


@lru_cache(None)
def matching_inverse(support_size):
    specs = {0: ((1,), 1), 2: ((3,), 1), 4: ((6, 15), 3),
             6: ((6, 30, 105), 15), 8: ((0, 30, 120, 210, 945), 91)}
    eigenvalues, expected_rank = specs[support_size]
    matchings = pair_matchings(tuple(range(support_size)))
    count = len(matchings)
    gram = np.array([[gram_entry(p, q) for p in matchings] for q in matchings], dtype=object)
    eye = np.eye(count, dtype=object)
    factors = []
    for value in eigenvalues:
        if value == 0:
            continue
        other = tuple(e for e in eigenvalues if e != value)
        divisor = value * math.prod(value - e for e in other)
        numerator = eye
        for e in other:
            numerator = numerator @ (gram - e * eye)
        factors.append((numerator, divisor))
    common = math.lcm(*(d for _, d in factors))
    numerator = sum((common // divisor) * array for array, divisor in factors)
    g_times_n = gram @ numerator
    if (not np.array_equal(numerator, numerator.T)
            or not np.array_equal(g_times_n, g_times_n.T)
            or not np.array_equal(g_times_n @ gram, common * gram)
            or not np.array_equal(numerator @ g_times_n, common * numerator)
            or np.trace(g_times_n) != common * expected_rank):
        raise ValueError("Matching Gram inverse or certified rank failed")
    return numerator, common, expected_rank


@lru_cache(None)
def supported_matchings(n):
    blocks = tuple((sites, pair_matchings(sites))
                   for k in range(0, n + 1, 2) for sites in combinations(range(n), k))
    rank = sum(matching_inverse(len(sites))[2] for sites, _ in blocks)
    multiplicities = [math.comb(n, k) - (math.comb(n, k - 1) if k else 0)
                      for k in range(n // 2 + 1)]
    dimension = sum(m * (m + 1) // 2 for m in multiplicities)
    if dimension != rank:
        raise ValueError("Matchings do not span the symmetric real invariant space")
    return blocks


@lru_cache(None)
def spin_swap_indices(n, a, b):
    source = np.arange(1 << n)
    mask = ((source >> (n - a - 1)) ^ (source >> (n - b - 1))) & 1
    return source ^ (mask << (n - a - 1)) ^ (mask << (n - b - 1))


def add_matching(matrix, matching, value):
    """Apply the short product of (2 swap - identity) matrices on the grid."""
    n = len(matrix).bit_length() - 1
    columns = np.arange(len(matrix))
    terms = [(columns, value)]
    for a, b in matching:
        mapping = spin_swap_indices(n, a, b)
        terms = [(map_, -coef) for map_, coef in terms] + [(mapping[map_], 2 * coef) for map_, coef in terms]
    for rows, coefficient in terms:
        matrix[rows, columns] += coefficient


def wanted_moments(supports):
    return {periodic_key(tuple(sites[i] for i in offsets))
            for sites in supports for offsets, _ in supported_matchings(len(sites)) if offsets}


class HaarMoments:
    def __init__(self, moments):
        self.moments = moments
        self.pairs = {p: values[0] for p, values in moments.items() if len(p) == 2}
        self.quads = {}
        for key, values in moments.items():
            if len(key) == 4:
                pairs = tuple(self.pairs[periodic_key(p)] for p in combinations(key, 2))
                self.quads[key] = ((Fraction(1), Fraction(0)), *pairs, *values)

    @lru_cache(None)
    def certified_marginal(self, sites):
        key = periodic_key(sites)
        n = len(key)
        if n > 8 or tuple(sorted(set(key))) != key:
            raise ValueError("Density needs at most eight ordered distinct sites")
        dim = 1 << n
        center = np.zeros((dim, dim), dtype=np.int64)
        errors_squared = Fraction(0)
        rounding = Fraction(0)
        growth = 0
        for offsets, matchings in supported_matchings(n):
            values = self.moments[periodic_key(tuple(key[i] for i in offsets))] if offsets else ((Fraction(1), Fraction(0)),)
            num, den, _ = matching_inverse(len(offsets))
            if len(values) != len(matchings) or any(radius < 0 for _, radius in values):
                raise ValueError("Invalid matching moment intervals")
            means, errors = tuple(zip(*values))
            for i, matching in enumerate(matchings):
                coefficient = sum(num[i, j] * means[j] for j in range(len(values))) / (den * dim)
                grid_value = round(GRID * coefficient)
                growth += abs(grid_value) * 3 ** len(matching)
                if growth >= 1 << 62:
                    raise ValueError("Matching assembly can exceed its int64 bound")
                add_matching(center, matching, grid_value)
                operator_trace_norm = 6 ** len(matching) * (1 << (n - len(offsets)))
                rounding += abs(Fraction(grid_value, GRID) - coefficient) * operator_trace_norm
                errors_squared += errors[i] * sum(abs(num[i, j]) * errors[j] for j in range(len(values))) / den
        if np.max(abs(center)) >= (1 << 53) or not np.array_equal(center, center.T):
            raise ValueError("Invalid dyadic density center")
        radius = sqrt_upper(errors_squared) + rounding
        return center.astype(float) / GRID, radius

    marginal = certified_marginal


# From direct_bridge.py
def full_old_support(group):
    keys = sorted({old_gate(s)[0] for s in group})
    if (len(keys) != 2 or keys[1][0] != keys[0][0] + 1 or keys[0][1] != keys[1][1]
            or not all(s in old_gate_sites(keys[0]) + old_gate_sites(keys[1]) for s in group)):
        raise ValueError("Expected two adjacent vertical gates in the same seam")
    return old_gate_sites(keys[0]) + old_gate_sites(keys[1])


def bridge_strip_supports(groups):
    a, b = map(full_old_support, groups)
    if set(a) & set(b) or b[0][0] != a[4][0] + 1:
        raise ValueError("Expected adjacent old-gate footprints for each bridge")
    by_strip = {}
    for site in a + b:
        strip, phase = strip_site(site)
        by_strip.setdefault(strip, []).append(phase)
    if len(by_strip) != 2 or any(len(sites) != 8 for sites in by_strip.values()):
        raise ValueError("Expected eight spins in each of the two bridge strips")
    return tuple(periodic_key(tuple(sorted(sites))) for _, sites in sorted(by_strip.items()))


LOWER_AXES = (0, 1, 4, 5)


UPPER_AXES = (2, 3, 6, 7)


BRIDGE_AXES = LOWER_AXES + tuple(i + 8 for i in LOWER_AXES) + UPPER_AXES + tuple(i + 8 for i in UPPER_AXES)


def rearrange_density(matrix):
    return matrix.reshape(16, 16, 16, 16).transpose(0, 2, 1, 3).reshape(256, 256)


def rearrange_operator(matrix):
    return matrix.reshape((2,) * 16).transpose(BRIDGE_AXES).reshape(256, 256)


class DirectBridge:
    def __init__(self, layer, data, groups):
        self.groups = groups
        self.old_sites = tuple(map(full_old_support, groups))
        self.old = tuple(np.kron(layer.gates[s[0][0] % 2], layer.gates[s[4][0] % 2]) for s in self.old_sites)
        self.inputs = tuple((rearrange_density(center), radius) for center, radius in
                            (data.certified_marginal(p) for p in bridge_strip_supports(groups)))

    def certified_scaled_changes(self, integer_changes, grid, gate_errors):
        """Use verified dyadic approximations to 3/4 of the two Z changes."""
        upper_norm = tuple(Fraction(int(abs(change).sum(axis=1).max()), grid) for change in integer_changes)
        matrices = []
        for change, group, sites, norm in zip(integer_changes, self.groups, self.old_sites, upper_norm):
            if np.any(np.abs(change) >= 1 << 53) or not np.array_equal(change, change.T):
                raise ValueError("Invalid dyadic Z change")
            matrix = lift(change, group, sites).astype(float) / grid
            matrices.append((matrix, 16 * norm, Fraction(0)))
        interval = self.bound_matrix_product(matrices, upper_norm)
        na, nb = upper_norm
        ea, eb = gate_errors
        gate_error = ea * nb + na * eb + ea * eb
        return Interval(interval.center, interval.radius + gate_error).scale(Fraction(4, 3))

    def bound_matrix_product(self, matrices, upper_norm):
        pullbacks = []
        for old, matrix in zip(self.old, matrices):
            old_matrix = exact_matrix(old, Fraction(16))
            value, _, error = bounded_product(bounded_transpose(old_matrix), bounded_product(matrix, old_matrix))
            pullbacks.append((rearrange_operator(value), matrix[1], error))

        left, right = ((center, 1 + radius, Fraction(0)) for center, radius in self.inputs)
        env, ne, ee = bounded_product(bounded_product(left, pullbacks[1]), bounded_transpose(right))
        observed, no, eo = pullbacks[0]
        result = Fraction(float(np.sum(observed * env)))
        roundoff = (no + eo) * (ne + ee) * (1 + bridge_gamma(2 * observed.size + 2)) - no * ne
        product_error = (left[1] * right[1] - 1) * upper_norm[0] * upper_norm[1]
        return Interval(result, roundoff + product_error)


# From direct_moments.py
def required_supports(groups):
    bridges = set(bridge_strip_supports(groups))
    bridges.update(bridge_strip_supports((groups[1], translate(groups[0], 4))))
    layout = FirstLayer.__new__(FirstLayer)
    layout.width = WIDTH
    layout.gates = (None, None)

    def inputs(sites):
        _, parts = layout.plan(sites)
        for legs in parts.values():
            rows = tuple(sorted(i for _, values in legs for i in values))
            yield periodic_key(rows)

    local = {rows for _, edge in physical_bonds() for rows in inputs(edge)}
    local.update(rows for group in groups for _, edge in incident_bonds(group)
                 for rows in inputs(tuple(dict.fromkeys(group + edge))))
    return bridges, local


# From direct_power.py
def power_operator_upper(center, row_bound):
    """Enclose the norm of a symmetric dyadic matrix through its eighth power."""
    spread = sqrt_upper(Fraction(len(center)))
    estimate = row_bound
    matrix = center, spread * row_bound, Fraction(0)
    for step in range(1, 4):
        value, _, error = bounded_product(matrix, matrix)
        upper = observed_norm_upper(value) + error
        matrix = value, spread * upper, error
        for _ in range(step):
            upper = sqrt_upper(upper)
        estimate = min(estimate, upper)
    return estimate


class PowerDirectBridge(DirectBridge):
    def certified_scaled_changes(self, integer_changes, grid, gate_errors):
        """Use verified dyadic approximations to 3/4 of the two Z changes."""
        upper_norm = []
        matrices = []
        for change, group, sites in zip(integer_changes, self.groups, self.old_sites):
            if np.any(np.abs(change) >= 1 << 53) or not np.array_equal(change, change.T):
                raise ValueError("Invalid dyadic Z change")
            row = Fraction(int(abs(change).sum(axis=1).max()), grid)
            n = power_operator_upper(change.astype(float) / grid, row)
            matrix = lift(change, group, sites).astype(float) / grid
            matrices.append((matrix, 16 * n, Fraction(0)))
            upper_norm.append(n)
        interval = self.bound_matrix_product(matrices, upper_norm)
        na, nb = upper_norm
        ea, eb = gate_errors
        gate_error = ea * nb + na * eb + ea * eb
        return Interval(interval.center, interval.radius + gate_error).scale(Fraction(4, 3))


# From verify_direct.py
class CertifiedDirectGate:
    def __init__(self, candidate):
        self.support = tuple(tuple(site) for site in candidate["support"])
        self.size, self.sectors, error = cayley_witness(candidate)
        self.error = Fraction(3, 4) * error * (2 + error) + Fraction(self.size, 8 * QGRID)
        self.z = tuple(np.diag(one_spin(np.diag([1, -1]), len(self.support), i)).astype(np.int64)
                       for i in range(len(self.support)))

    @lru_cache(None)
    def change(self, slots):
        signs = np.ones(self.size, dtype=np.int64)
        for i in slots:
            signs *= self.z[i]
        return rotated_word(self.size, self.sectors, signs)

    def corrections(self, layer):
        result = {kind: Interval() for kind in KINDS}
        for kind, edge in incident_bonds(self.support):
            slots = tuple(self.support.index(site) for site in edge if site in self.support)
            matrix = self.change(slots)
            sites = tuple(dict.fromkeys(self.support + edge))
            if len(slots) == 1:
                matrix = np.kron(matrix, np.diag([1, -1]).astype(np.int64))
            estimate = small_energy(layer, sites, matrix)
            result[kind] += Interval(estimate.center, estimate.radius + self.error).scale(Fraction(1, CELL_SITES))
        return result


def direct_energy(layer, proposals):
    gates = [CertifiedDirectGate(p) for p in proposals]
    groups = tuple(gate.support for gate in gates)
    if len(groups) != 2 or [{x for x, _ in group} for group in groups] != [{0, 1}, {2, 3}]:
        raise ValueError("Expected exactly one gate in each two-column pair of the cell")
    staggered_cover(groups)
    baseline = ExactBaseline(layer).energy()
    changes = {kind: Interval() for kind in KINDS}
    for gate in gates:
        corrections = gate.corrections(layer)
        for kind, estimate in corrections.items():
            changes[kind] += estimate
    bridges = {kind: Interval() for kind in KINDS}
    for a, b in ((0, 1), (1, 0)):
        pair = groups[a], translate(groups[b], 4 if a else 0)
        bridge = PowerDirectBridge(layer, layer.strip_data, pair)
        for kind, i, j in bridges_between(*pair):
            ga, gb = gates[a], gates[b]
            estimate = bridge.certified_scaled_changes((ga.change((i,)), gb.change((j,))),
                                                        4 * QGRID, (ga.error, gb.error))
            bridges[KINDS[kind]] += estimate.scale(Fraction(1, CELL_SITES))
    return baseline, changes, bridges


def check_direct(data, proposals, coupling):
    if coupling < 0:
        raise ValueError("The coupling must be nonnegative")
    start = time.monotonic()
    baseline, changes, bridges = direct_energy(CheckedLayer(data), proposals)
    upper = {kind: (baseline[kind] + changes[kind] + bridges[kind]).upper for kind in KINDS}
    if upper["square"] >= 0:
        raise ValueError("Expected a negative square-bond coefficient")
    crossing = (-Fraction(3, 8) - upper["dimer"]) / upper["square"]
    margin = -Fraction(3, 8) - (upper["dimer"] + coupling * upper["square"])
    for label, coefficients in (("First layer", baseline), ("Single-gate corrections", changes), ("Direct bridges", bridges)):
        print(label, {k: (float(v.center), float(v.radius)) for k, v in coefficients.items()}, flush=True)
    print("Exact upper crossing", float(crossing), "margin", float(margin), "energy check seconds",
          time.monotonic() - start, flush=True)
    if margin <= 0:
        raise ValueError(f"Energy upper estimate is not below -3/8 at {coupling}")
    return coupling


DIRECT_PERMUTATION_TEXT = """
01234675 01235647 01235764 01236574 01245367 01245376 01246537 01246735 01247563 01247653 01254637 01254763
01256743 01257634 01264573 01265473 01342567 01342576 01342657 01342765 01354267 01354276 01356247 01357264
01364527 01364725 01365427 01367524 01374562 01374652 01375462 01376542 01435267 01435276 01436527 01436725
01437562 01437652 01456327 01457362 01465237 01467532 01475263 01476523 01534627 01534762 01536742 01537624
01543627 01543762 01564732 01574623 01634572 01635472 01643572 01654372 02314567 02314576 02314657 02314765
02315467 02315476 02316547 02316745 02317564 02317654 02431567 02431576 02431657 02431765 02451367 02451376
02461537 02461735 02471563 02471653 02534167 02534176 02536147 02537164 02543167 02543176 02564137 02567134
02574163 02576143 02634517 02634715 02635417 02637514 02643517 02643715 02654317 02657314 02674513 02675413
02734561 02734651 02735461 02736541 02743561 02743651 02754361 02756341 02764531 02765431 03241567 03241576
03241657 03241765 03254167 03254176 03256147 03257164 03264517 03264715 03265417 03267514 03274561 03274651
03275461 03276541 03452167 03452176 03462517 03462715 03472561 03472651 03541267 03541276 03564217 03567214
03574261 03576241 03641527 03641725 03654127 03657124 03674521 03675421 03741562 03741652 03754162 03756142
03764512 03765412 04235167 04235176 04236517 04236715 04237561 04237651 04256317 04257361 04265137 04267531
04275163 04276513 04325167 04325176 04326517 04326715 04327561 04327651 04536217 04537261 04567231 04576213
04635127 04637521 04675123 04735162 04736512 05234617 05234761 05236741 05237614 05243617 05243761 05264731
05274613 05324617 05324761 05326741 05327614 05432617 05432761 05634721 05734612 06234571 06235471 06243571
06254371 06324571 06325471 06432571 06534271 12034567 12034576 12034657 12034765 12035467 12035476 12036547
12036745 12037564 12037654 12043567 12043576 12043657 12043765 12054367 12054376 12056347 12057364 12064537
12064735 12065437 12067534 12074563 12074653 12075463 12076543 13204567 13204576 13204657 13204765 13205467
13205476 13206547 13206745 13207564 13207654 13402567 13402576 13402657 13402765 13504267 13504276 13506247
13507264 13604527 13604725 13605427 13607524 13704562 13704652 13705462 13706542 14230567 14230576 14230657
14230765 14250367 14250376 14260537 14260735 14270563 14270653 14320567 14320576 14320657 14320765 14530267
14530276 14560237 14570263 14630527 14630725 14650327 14670523 14730562 14730652 14750362 14760532 15234067
15234076 15236047 15237064 15243067 15243076 15264037 15267034 15274063 15276043 15324067 15324076 15326047
15327064 15432067 15432076 15462037 15472063 15634027 15637024 15643027 15674023 15734062 15736042 15743062
15764032 16234507 16234705 16235407 16237504 16243507 16243705 16254307 16257304 16274503 16275403 16324507
16324705 16325407 16327504 16432507 16432705 16452307 16472503 16534207 16537204 16543207 16574203 16734502
16735402 16743502 16754302 17234560 17234650 17235460 17236540 17243560 17243650 17254360 17256340 17264530
17265430 17324560 17324650 17325460 17326540 17432560 17432650 17452360 17462530 17534260 17536240 17543260
17564230 17634520 17635420 17643520 17654320 21304567 21304576 21304657 21304765 21305467 21305476 21306547
21306745 21307564 21307654 21430567 21430576 21430657 21430765 21450367 21450376 21460537 21460735 21470563
21470653 21534067 21534076 21536047 21537064 21543067 21543076 21564037 21567034 21574063 21576043 21634507
21634705 21635407 21637504 21643507 21643705 21654307 21657304 21674503 21675403 21734560 21734650 21735460
21736540 21743560 21743650 21754360 21756340 21764530 21765430 23410567 23410576 23410657 23410765 23514067
23514076 23516047 23517064 23614507 23614705 23615407 23617504 23714560 23714650 23715460 23716540 24301567
24301576 24301657 24301765 24531067 24531076 24561037 24571063 24631507 24631705 24651307 24671503 24731560
24731650 24751360 24761530 25304167 25304176 25306147 25307164 25430167 25430176 25460137 25470163 25634107
25637104 25643107 25674103 25734160 25736140 25743160 25764130 26304517 26304715 26305417 26307514 26430517
26430715 26450317 26470513 26534017 26537014 26543017 26574013 26734510 26735410 26743510 26754310 27304561
27304651 27305461 27306541 27430561 27430651 27450361 27460531 27534061 27536041 27543061 27564031 27634501
27635401 27643501 27654301 31240567 31240576 31240657 31240765 31254067 31254076 31256047 31257064 31264507
31264705 31265407 31267504 31274560 31274650 31275460 31276540 31452067 31452076 31462507 31462705 31472560
31472650 31540267 31540276 31564207 31567204 31574260 31576240 31640527 31640725 31654027 31657024 31674520
31675420 31740562 31740652 31754062 31756042 31764502 31765402 32140567 32140576 32140657 32140765 32154067
32154076 32156047 32157064 32164507 32164705 32165407 32167504 32174560 32174650 32175460 32176540 34251067
34251076 34261507 34261705 34271560 34271650 34561207 34571260 34651027 34671520 34751062 34761502 35240167
35240176 35264107 35267104 35274160 35276140 35640127 35674120 35740162 35764102 36240517 36240715 36254017
36257014 36274510 36275410 36740512 36754012 37240561 37240651 37254061 37256041 37264501 37265401 41235067
41235076 41236507 41236705 41237560 41237650 41256307 41257360 41265037 41267530 41275063 41276503 41325067
41325076 41326507 41326705 41327560 41327650 41536207 41537260 41567230 41576203 41635027 41637520 41675023
41735062 41736502 42135067 42135076 42136507 42136705 42137560 42137650 42156307 42157360 42165037 42167530
42175063 42176503 43215067 43215076 43216507 43216705 43217560 43217650 45236107 45237160 45267130 45276103
45637120 45736102 46235017 46237510 46275013 46735012 47235061 47236501 51234607 51234760 51236740 51237604
51243607 51243760 51264730 51274603 51324607 51324760 51326740 51327604 51432607 51432760 51634720 51734602
52134607 52134760 52136740 52137604 52143607 52143760 52164730 52174603 53214607 53214760 53216740 53217604
54231607 54231760 56234710 57234601 61234570 61235470 61243570 61254370 61324570 61325470 61432570 61534270
62134570 62135470 62143570 62154370 63214570 63215470 64231570 65234170
"""
DIRECT_PERMUTATIONS = tuple(tuple(map(int, row)) for row in DIRECT_PERMUTATION_TEXT.split())

DIRECT_GATE_0_TEXT = """
-5271 -9468 -423 6726 985 2631 803 -1499 1390 -979 -3881 906 362 1026 -1386 57 1921 -2808 -3460 -1865 5311
-18065 2557 2467 -10600 11298 572 567 744 -2658 362 226 4251 -5071 -5904 8079 1866 -1691 -1021 994 3128 -908
-3507 -1537 -23442 4854 183 -8048 49 -1176 -10005 -3703 -5670 927 919 9367 11235 -1778 -1050 493 -2650 709 72
336 1382 -1361 2559 1630 2284 194 -1563 -1728 985 -826 -664 220 25984 3984 4849 -1468 4778 -507 -5962 1395
-937 1113 8103 -795 -6516 -1264 -198 -898 -255 1779 -2981 -1220 4436 -3262 842 212 -2286 3442 -279 -657 -8579
-2001 -1934 -27 1293 -372 3597 12 -356 448 -7509 -1473 80 638 -396 -206 -525 -632 -4188 -707 1613 -312 -349
1260 3348 400 1594 -246 -772 935 -722 320 -2542 1184 2139 -1282 1526 -647 5200 1849 12573 -400 3041 460 235
2265 -2446 1987 -432 -21 178 755 210 -450 277 1400 -631 257 2307 -2084 -1221 424 -405 733 2746 -22 -1363 309
664 -4612 -1261 -3151 -680 512 -359 529 -300 1266 2459 3324 -2491 5919 -1080 1251 -118 -27687 -1622 -331 -540
-2304 -2373 -197 3238 -1235 44 1672 -2281 3685 348 -469 1416 1037 -1439 -731 -842 356 3 7796 2241 418 -689
-678 4195 621 -563 1445 -347 -2509 -364 -4283 -616 2226 -69 2041 -660 429 20 151 -275 1259 -330 -639 448 -7482
-2074 -307 388 -1737 1281 -287 -305 2527 -2978 -1278 -57 15135 -247 -13063 -1851 -1731 2124 -768 -104 -850 396
68 -1497 -208 1133 -11662 -1309 1172 547 184 1571 1038 728 -316 1241 629 -379 -244 737 4236 -724 -2682 -363
-1026 1511 414 -49 -1093 -13 -398 738 -1940 932 -86 443 971 -1240 1853 -1165 -380 457 -1011 829 24394 2915
14716 -510 516 -372 -1339 -921 -342 -1092 758 2164 -840 1504 -2291 88 1807 373 -4560 -257 -1230 1311 -2744
-4696 52 1347 660 -4236 780 789 -90 -800 101 776 4426 730 -1306 -940 429 -918 -876 1143 110 770 2878 -497 -952
-4477 -1247 -12 1263 -1367 -1336 -1620 630 -401 3584 708 -472 -76 464 -333 -8217 1157 -5367 889 -2467 1324 445
-1985 1323 -1400 1611 -1011 919 -369 1327 74 2444 -423 -171 664 -2095 1627 879 -2713 573 51 -426 -301 26 114
-1345 -496 -485 151 -396 -292 188 340 410 2053 2792 -1754 -79 -738 898 921 -1018 918 2756 -1031 1268 1561 -493
413 -354 613 -2411 80 -1711 23 -3152 995 -3187 1560 190 -2353 1025 -824 2598 -903 -1488 -3651 4268 1063 2169
-851 20008 -308 -2613 -2288 1811 2079 -446 118 -3390 -17 2769 2194 -1766 1507 -734 -775 83 1533 -985 -521
-1879 -1982 -1163 -473 388 159 74 207 402 -499 -184 10 -1927 373 813 2048 237 -170 -2021 854 -152 -878 -1785
-244 -2086 -267 -608 880 327 833 -833 556 956 -1792 529 1358 -67 -105 59 221 825 413 62 970 -111 -415 2186
-753 -211 -220 -449 847 552 -1106 73 85 -374 627 -1516 467 -1560 380 1988 -3374 -1818 1574 -467 1141 -1378
-598 1386 -390 -3465 723 19 -1051 509 -98 -1186 954 -292 -1791 -695 769 -1375 1907 153 656 -821 -1413 1962 605
2316 -1093 2655 -401 181 -1249 -119 1396 401 -3115 -22 -1354 -85 48 362 -574 1135 -925 537 -1214 -1522 1715 28
687 -5165 -865 10235 -1681 421 2835 -928 -606 -649 629 1972 -219 -1274 1230 39 1515 -53 -2220 -4723 1820 -1489
-984 -227 -657 -659 -392 -587 10528 -1113 682 2423 -712 -2212 -424 2978 260 1270 -1529 -107 1684 1374 -232
-1099 -253 -918 -14962 -2103 -137 929 2549 -22 1212 -2707 -1232 -45 191 2094 -3415 138 -221 93 161 951 -535
116 1 -220 -743 2070 -229 -1324 451 -1387 -305 1510 68 -2788 517 -1764 79 585 -422 -1087 369 487 13257 612
1164 -516 -3154 649 1499 -346 -2222 1270 -373 1131 951 -200 -1773 904 531 677 -1543 3161
"""
DIRECT_GATE_0 = dict(support=((0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8)), denominator=1000000,
    numerators=tuple(map(int, DIRECT_GATE_0_TEXT.split())), permutations=DIRECT_PERMUTATIONS)

DIRECT_GATE_1_TEXT = """
-5300 -9396 -419 6702 990 2643 809 -1510 1394 -994 -3819 900 369 1030 -1373 58 1932 -2818 -3471 -1877 5309
-18040 2570 2477 -10648 11273 574 566 818 -2635 362 244 4244 -5068 -5868 8079 1852 -1675 -1031 998 3136 -893
-3519 -1552 -23328 4822 159 -8050 60 -1175 -9953 -3715 -5728 929 904 9324 11168 -1788 -1046 507 -2663 711 88
319 1379 -1361 2499 1637 2297 193 -1567 -1740 995 -834 -673 221 25875 3970 4847 -1455 4790 -508 -5973 1391
-945 1106 8077 -810 -6531 -1268 -212 -900 -251 1788 -3002 -1212 4395 -3270 837 212 -2286 3447 -281 -664 -8605
-2001 -1939 -33 1296 -383 3606 17 -363 452 -7604 -1476 82 635 -418 -209 -538 -634 -4218 -689 1635 -329 -354
1257 3367 405 1604 -237 -761 930 -729 325 -2567 1183 2152 -1279 1522 -640 5180 1851 12554 -389 3073 459 298
2271 -2433 1975 -438 -30 177 764 203 -449 274 1405 -639 270 2291 -2070 -1213 418 -411 739 2732 -22 -1356 304
656 -4566 -1250 -3153 -672 516 -352 531 -300 1254 2449 3314 -2498 5917 -1067 1252 -100 -27728 -1625 -326 -541
-2379 -2365 -201 3216 -1205 39 1653 -2268 3689 351 -460 1420 1031 -1438 -733 -849 362 14 7786 2257 419 -691
-690 4196 625 -551 1435 -349 -2512 -362 -4263 -637 2251 -42 2051 -668 429 12 161 -282 1255 -321 -644 441 -7482
-2076 -309 389 -1752 1278 -281 -306 2535 -2989 -1273 -49 15153 -256 -13064 -1844 -1751 2136 -767 -102 -844 382
66 -1489 -208 1126 -11622 -1308 1174 542 181 1577 1045 731 -325 1244 644 -376 -134 746 4247 -715 -2691 -370
-1017 1506 411 -50 -1096 -10 -400 741 -1924 929 -105 442 971 -1249 1872 -1163 -392 472 -1015 836 24466 2926
14772 -517 523 -372 -1361 -915 -335 -1087 763 2167 -840 1502 -2311 90 1820 374 -4552 -253 -1237 1322 -2739
-4715 51 1347 689 -4244 798 782 -92 -805 74 785 4442 736 -1312 -937 419 -917 -867 1132 109 766 2867 -503 -959
-4488 -1246 -25 1271 -1361 -1337 -1619 638 -404 3599 704 -471 -72 462 -336 -8187 1167 -5355 875 -2460 1322 446
-1988 1324 -1400 1608 -1013 914 -358 1315 79 2450 -429 -173 662 -2113 1649 864 -2722 577 41 -433 -297 27 114
-1344 -509 -489 141 -408 -280 193 330 419 2055 2785 -1753 -79 -731 924 929 -1017 906 2781 -1043 1274 1570 -508
419 -350 624 -2412 79 -1715 28 -3157 1006 -3199 1571 203 -2359 1035 -824 2599 -903 -1487 -3650 4260 1062 2175
-843 19995 -327 -2616 -2295 1801 2083 -454 117 -3372 -11 2770 2192 -1783 1508 -736 -775 55 1538 -992 -509
-1870 -1990 -1157 -483 402 157 69 209 404 -503 -184 3 -1925 376 809 2040 222 -172 -2018 861 -158 -875 -1778
-251 -2108 -280 -599 880 344 836 -825 560 981 -1790 520 1349 -90 -105 72 227 826 415 65 970 -99 -426 2199 -754
-212 -211 -449 843 571 -1117 82 82 -363 616 -1505 468 -1562 376 1986 -3365 -1804 1578 -481 1138 -1406 -595
1389 -394 -3492 728 16 -1042 519 -104 -1186 939 -315 -1787 -710 770 -1390 1917 152 662 -820 -1414 1967 621
2334 -1087 2675 -404 190 -1251 -119 1403 393 -3119 -24 -1351 -84 43 368 -561 1133 -920 544 -1221 -1518 1719 15
691 -5250 -865 10278 -1697 415 2845 -922 -613 -650 647 1964 -219 -1279 1236 45 1518 -50 -2220 -4711 1817 -1491
-981 -235 -654 -654 -389 -611 10502 -1122 669 2438 -709 -2214 -436 2987 264 1248 -1532 -101 1688 1378 -233
-1101 -245 -923 -15007 -2103 -146 914 2549 -4 1244 -2719 -1233 -51 193 2106 -3454 116 -221 115 171 953 -536
127 3 -220 -750 2066 -225 -1325 447 -1395 -275 1504 62 -2794 511 -1773 85 569 -408 -1070 364 487 13327 623
1172 -530 -3177 661 1492 -345 -2235 1274 -371 1137 942 -200 -1749 909 525 680 -1549 3165
"""
DIRECT_GATE_1 = dict(support=((2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8)), denominator=1000000,
    numerators=tuple(map(int, DIRECT_GATE_1_TEXT.split())), permutations=DIRECT_PERMUTATIONS)

DIRECT_WITNESS = (DIRECT_GATE_0, DIRECT_GATE_1)


DIRECT_COUPLING = Fraction('68063/100000')


def certify_upper_bound():
    start = time.monotonic()
    require(__debug__, "The certificate requires Python assertions")
    base = propose_u1_mps(24, WIDTH, 0.684, [64, 160, 320, 672], [6, 7, 8, 9])
    cell = make_period(base, WIDTH)
    del base
    gc.collect()
    print("Proposed periodic strip in seconds", time.monotonic() - start, flush=True)
    groups = tuple(tuple(tuple(s) for s in gate["support"]) for gate in DIRECT_WITNESS)
    bridges, local = required_supports(groups)
    moments = channel_moments(cell, wanted_moments(bridges | local), Fraction(1, 1_000_000))
    del cell
    gc.collect()
    upper = check_direct(HaarMoments(moments), DIRECT_WITNESS, DIRECT_COUPLING)
    print("Upper verifier seconds", time.monotonic() - start, flush=True)
    return upper


if __name__ == "__main__":
    require(__debug__ and len(sys.argv) == 1, "Run without optimization or arguments")
    started = time.monotonic()
    lower = certified_lower_bound()
    gc.collect()
    print("Lower check in seconds", time.monotonic()-started, flush=True)
    upper = certify_upper_bound()
    require(lower <= upper, "inconsistent endpoints")
    print("Total seconds", time.monotonic()-started, flush=True)
    print(json.dumps({"interval": [str(lower), str(upper)]}), flush=True)
