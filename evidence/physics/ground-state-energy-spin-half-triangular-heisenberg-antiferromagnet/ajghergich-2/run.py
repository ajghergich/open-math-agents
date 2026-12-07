"""Exact 19-site triangular-Heisenberg computation. See README.md."""

import base64
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb, isqrt, prod, sqrt
import os
from time import monotonic
from types import SimpleNamespace
import zlib

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[variable] = "1"

import numpy as np


CORE_14 = frozenset(product(range(4), repeat=2)) - {(0, 0), (3, 3)}


CORE_16 = CORE_14 | {(4 - x - y, y) for x, y in CORE_14}


def move(point, transform):
    turns, reflected, tx, ty = transform
    x, y = point
    if reflected:
        x, y = y, x
    for _ in range(turns):
        x, y = -y, x + y
    return x + tx, y + ty


def image(sites, transform):
    return frozenset(move(point, transform) for point in sites)


SITES = tuple(sorted(CORE_16))
DIRECTIONS = ((1,0), (0,1), (1,-1))
LIMIT = (1 << 63) - 1

def next_varint(data, index):
    value = 0
    shift = 0
    while True:
        assert index < len(data) and shift <= 70
        byte = data[index]
        index += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value, index
        shift += 7


def unpack_matching_terms(data):
    pairs = tuple(combinations(sorted(CORE_16), 2))
    assert len(pairs) == 120
    position = 0
    key = 0
    result = []
    while position < len(data):
        increment, position = next_varint(data, position)
        weight_code, position = next_varint(data, position)
        assert increment > 0
        key += increment
        assert key < 1 << 21
        ids = ((key >> 14), (key >> 7) & 127, key & 127)
        active = tuple(i for i in ids if i != 127)
        assert 1 <= len(active) <= 3 and all(i < len(pairs) for i in active)
        assert ids == tuple(sorted(set(active))) + (127,) * (3-len(active))
        weight = -(weight_code + 1)//2 if weight_code % 2 else weight_code//2
        assert weight
        result.append((weight, tuple(pairs[i] for i in active)))
    return tuple(result)


def transform(point, turns, swap):
    x,y = point
    if swap:
        x,y = y,x
    for _ in range(turns):
        x,y = -y,x+y
    return x,y


def images(edges, fn):
    return tuple(sorted(tuple(sorted((fn(a),fn(b)))) for a,b in edges))


def orbit_key(edges):
    keys = []
    for r,f in product(range(6),(False,True)):
        transformed = images(edges,lambda p: transform(p,r,f))
        ox,oy = transformed[0][0]
        keys.append(images(transformed,lambda p: (p[0]-ox,p[1]-oy)))
    return min(keys)


def reflection(point):
    x,y = point
    return 4-x-y,y


def check_geometry():
    neighborhood = set(DIRECTIONS) | {(-x,-y) for x,y in DIRECTIONS}
    ox,oy = reflection((0,0))
    assert {(x-ox,y-oy) for x,y in map(reflection,neighborhood)} == neighborhood
    assert len(SITES) == len(set(SITES)) == 16
    assert all(reflection(p) in SITES and reflection(reflection(p)) == p for p in SITES)
    for values in ([x for x,y in SITES], [y for x,y in SITES], [x+y for x,y in SITES]):
        assert max(values) - min(values) <= 4
    images = {tuple(transform(p,r,f) for p in sorted(neighborhood))
              for r,f in product(range(6),(False,True))}
    assert len(images) == 12 and all(set(image) == neighborhood for image in images)


def load_terms():
    terms = {}
    for weight, pairs in DOT_PRODUCTS:
        assert type(weight) is int and weight != 0 and 1 <= len(pairs) <= 3
        assert pairs == images(pairs, lambda p: p) and pairs not in terms
        sites = {point for pair in pairs for point in pair}
        assert len(sites) == 2 * len(pairs) and sites <= set(SITES)
        terms[pairs] = weight
    assert all(terms.get(images(pairs,reflection)) == weight for pairs,weight in terms.items())
    return terms


def orbit_sums(terms):
    sums = defaultdict(int)
    for edges,w in terms.items():
        sums[orbit_key(edges)] += w
    return {shape:w for shape,w in sums.items() if w}


def check_sums(terms):
    expected = {orbit_key((((0,0),(1,0)),)):3*COEFFICIENT_DENOMINATOR}
    assert orbit_sums(terms) == expected
    broken = terms.copy()
    first = next(iter(broken))
    broken[first] += 1
    assert orbit_sums(broken) != expected
    print("exact lattice orbit sums passed; +1 coefficient mutation rejected",flush=True)


def permutation_terms(terms):
    index = {point:i for i,point in enumerate(SITES)}
    geom = tuple(index[reflection(point)] for point in SITES)
    swaps = defaultdict(int)
    # For k disjoint pairs, scale the product of (2 P_ij - I) factors by 4^(3-k).
    for support,weight in terms.items():
        pairs = tuple(tuple(index[point] for point in edge) for edge in support)
        for size in range(len(pairs) + 1):
            scale = (-1)**(len(pairs)-size) * 2**size * 4**(3-len(pairs))
            for group in combinations(pairs,size):
                swaps[group] += weight * scale
    swaps = {group:weight for group,weight in swaps.items() if weight}
    assert all(swaps[tuple(sorted(tuple(sorted((geom[a],geom[b]))) for a,b in term))] == weight
               for term,weight in swaps.items())
    print("sites", SITES, "permutation terms", len(swaps), flush=True)
    return geom, swaps


def spin_states(n):
    return np.array(sorted(sum(1<<i for i in ones)
                           for ones in combinations(range(n),n//2)),dtype=np.int32)


def sectors(geom):
    n = len(geom)
    states = spin_states(n)
    mask = (1<<n)-1
    moved = np.zeros_like(states)
    for i,j in enumerate(geom):
        moved |= ((states>>i)&1)<<j
    group = (states,states^mask,moved,moved^mask)
    first = states == np.minimum.reduce(group)
    for f,r in product((1,-1),repeat=2):
        signs = (1,f,r,f*r)
        valid = first.copy()
        for states_in_orbit,s in zip(group,signs):
            if s<0:
                valid &= states_in_orbit != states
        orbit = [v[valid] for v in group]
        reps = orbit[0]
        size = np.ones(len(reps),dtype=np.int64)
        lookup = np.full(1<<n,-1,dtype=np.int32)
        phase = np.zeros(1<<n,dtype=np.int64)
        for i,(points,s) in enumerate(zip(orbit,signs)):
            lookup[points] = np.arange(len(reps))
            phase[points] = s
            if i:
                size += np.logical_and.reduce([v != points for v in orbit[:i]])
        assert int(size.sum()) == np.count_nonzero(lookup>=0)
        yield (f,r),reps,size,lookup,phase


def assemble(reps,size,lookup,phase,terms):
    dim = len(reps)
    assert int(max(size))*sum(abs(w) for w in terms.values()) <= LIMIT
    a = np.zeros((dim,dim),dtype=np.int64)
    rows = np.arange(dim)
    for swaps,w in terms.items():
        dest = reps.copy()
        for i,j in swaps:
            dest ^= (((reps>>i)^(reps>>j))&1)*((1<<i)+(1<<j))
        # lookup = -1 on discarded orbits, where phase is zero.
        a[rows,lookup[dest]] += w*size*phase[dest]
    assert np.array_equal(a,a.T)
    return a


def rhombus_upper():
    amplitudes = {3:-1,5:-1,6:2,9:2,10:-1,12:-1}
    edges = ((0,1),(0,2),(1,2),(1,3),(2,3))
    norm = sum(value*value for value in amplitudes.values())
    # All masks have two up spins, so the one-site off-diagonal entries vanish.
    assert all(state.bit_count() == 2 for state in amplitudes)
    for bit in range(4):
        assert sum(value**2 * (1 - 2 * ((state >> bit) & 1))
                   for state,value in amplitudes.items()) == 0
    energy4 = 0
    for state,value in amplitudes.items():
        for a,b in edges:
            swap = (((state>>a)^(state>>b))&1)*((1<<a)+(1<<b))
            energy4 += value*(2*amplitudes.get(state^swap,0)-value)
    assert norm == 12 and energy4 == -84
    return Fraction(energy4,16*norm)



def checker_with_operator(data):
    global COEFFICIENT_DENOMINATOR, DOT_PRODUCTS
    COEFFICIENT_DENOMINATOR = data["coefficient_denominator"]
    d = COEFFICIENT_DENOMINATOR
    assert type(d) is int and d > 0 and d & (d - 1) == 0
    DOT_PRODUCTS = tuple((num, tuple(tuple(tuple(p) for p in pair) for pair in pairs))
                         for num, pairs in data["terms"])
    check_geometry()
    terms = load_terms()
    check_sums(terms)
    geometry, swaps = permutation_terms(terms)
    core = SimpleNamespace(SCALE=64*d, sectors=sectors, assemble=assemble,
                           rhombus_upper=rhombus_upper)
    return core, geometry, swaps


@lru_cache(maxsize=None)
def states(n, k):
    return np.array(sorted(sum(1 << i for i in ones) for ones in combinations(range(n), k)), dtype=np.int32)


def bit_projection(masks, chosen):
    result = np.zeros_like(masks)
    for to_idx, from_idx in enumerate(chosen):
        result |= ((masks >> from_idx) & 1) << to_idx
    return result


def ladder(vector, n, target, raising):
    if target < 0 or target > n:
        raise ValueError("out-of-range ladder target")
    target_masks = states(n, target)
    result = np.zeros(1 << n, dtype=np.int64)
    assert n * int(np.max(np.abs(vector))) < 1 << 63
    for i in range(n):
        matching = target_masks[((target_masks >> i) & 1) == raising]
        result[matching] += vector[matching ^ (1 << i)]
    return result


def casimir(vector, n):
    return ladder(ladder(vector, n, n // 2 + 1, True), n, n // 2, False)


def dot(x, y):
    keep = (x != 0) & (y != 0)
    a, b = x[keep], y[keep]
    if not len(a):
        return 0
    if int(np.abs(a).max()) * int(np.abs(b).max()) * len(a) < 1 << 63:
        return int(a @ b)
    return sum(int(v) * int(w) for v, w in zip(a, b))


def fixed_spin(vector, n, spin, flip):
    m = n // 2
    masks = states(n, m)
    assert n % 2 == 0 and flip in (-1, 1)
    assert np.count_nonzero(vector) == np.count_nonzero(vector[masks])
    assert np.array_equal(vector[masks ^ ((1 << n) - 1)], flip * vector[masks])
    spins = [j for j in range(m + 1) if (-1)**(m + j) == flip and j != spin]
    multipliers = [j * (j + 1) for j in spins]
    scale = prod(spin * (spin + 1) - beta for beta in multipliers)
    assert scale != 0
    result = vector.copy()
    for beta in multipliers:
        assert (n*n + beta) * int(np.max(np.abs(result))) < 1 << 63
        result = casimir(result, n) - beta * result
    eigenvalue = spin*(spin+1)
    assert eigenvalue * int(np.max(np.abs(result))) < 1 << 63
    assert np.array_equal(casimir(result, n), eigenvalue * result)
    assert dot(result, vector) * scale == dot(result, result)
    return result, scale


SCALE = 1 << 52


INT_LIMIT = (1 << 63) - 1


CORE_SIZE = len(CORE_16)


UNION_CENTER = 1, 2


UNION_SITES = frozenset((x + 1, y + 2) for x in range(-2, 3) for y in range(-2, 3)
                        if abs(x + y) <= 2)


def max_abs(array):
    return max(int(array.max()), -int(array.min())) if array.size else 0


def exact_float_product(a, b):
    assert a.ndim == b.ndim == 2 and a.shape[0] == b.shape[0]
    assert a.dtype == b.dtype == np.int64
    assert a.shape[0] * max_abs(a) * max_abs(b) < 1 << 53
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
        product = a.astype(np.float64).T @ b.astype(np.float64)
    assert np.isfinite(product).all() and np.equal(product, np.trunc(product)).all()
    return product.astype(np.int64)


def integer_cross(a, b):
    """Return a.T@b exactly, splitting an overlarge sum of products if needed."""
    bound = a.shape[0] * max_abs(a) * max_abs(b)
    assert bound <= INT_LIMIT
    if bound < 1 << 53:
        return exact_float_product(a, b)
    base = 1 << 14
    ah, al = np.divmod(a, base)
    bh, bl = np.divmod(b, base)
    high = exact_float_product(ah, bh)
    mid_left = exact_float_product(ah, bl)
    mid_right = exact_float_product(al, bh)
    low = exact_float_product(al, bl)
    assert max_abs(high) * base**2 + (max_abs(mid_left) + max_abs(mid_right)) * base + max_abs(low) <= INT_LIMIT
    return high * base**2 + (mid_left + mid_right) * base + low


def scaled_floor(value):
    scaled = value * SCALE
    return Fraction(scaled.numerator // scaled.denominator, SCALE)


def sqrt_upper(value):
    assert value >= 0
    grid = 1 << 48
    units = isqrt((value.numerator * grid**2) // value.denominator)
    if Fraction(units**2, grid**2) < value:
        units += 1
    return Fraction(units, grid)


def factor_floor(matrix, metric, shift, tile=384):
    """Prove a lower bound for an integer matrix in a weighted basis."""
    q = 1 << 28
    radix = 1 << 14
    shift = scaled_floor(shift)
    scaled_shift = int(SCALE * shift)
    dim = len(metric)
    assert dim == len(matrix) and np.all(metric > 0)
    assert np.array_equal(matrix, matrix.T)
    assert max_abs(matrix) + abs(scaled_shift)*max_abs(metric) <= INT_LIMIT
    diagonal = np.arange(dim)
    matrix[diagonal, diagonal] -= scaled_shift*metric

    proposal = matrix.astype(np.float64)
    proposal /= SCALE
    factor = np.linalg.cholesky(proposal)
    del proposal
    factor *= q
    np.rint(factor, out=factor)
    assert np.isfinite(factor).all() and max_abs(factor) < 1 << 31
    integers = factor.astype(np.int32)
    del factor
    high = integers // radix
    low = (integers % radix).astype(np.int16)
    del integers
    assert high.dtype == np.int32 and low.dtype == np.int16
    assert dim * max(max_abs(high), max_abs(low))**2 < 1 << 53
    multiplier, remainder = divmod(q*q, SCALE)
    assert not remainder

    def product_slice(a, b):
        with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
            product = a @ b.T
        assert np.isfinite(product).all() and np.equal(product, np.trunc(product)).all()
        return product.astype(np.int64)

    row_sums = np.zeros(dim, dtype=np.int64)
    for i in range(0, dim, tile):
        left = slice(i, min(i + tile, dim))
        high_left = high[left].astype(np.float64)
        low_left = low[left].astype(np.float64)
        for j in range(0, i + 1, tile):
            right = slice(j, min(j + tile, dim))
            high_right = high_left if i == j else high[right].astype(np.float64)
            low_right = low_left if i == j else low[right].astype(np.float64)
            hh = product_slice(high_left, high_right)
            hl = product_slice(high_left, low_right)
            lh = hl.T if i == j else product_slice(low_left, high_right)
            ll = product_slice(low_left, low_right)
            target = matrix[left, right]
            bound = max_abs(hh)*radix**2 + (max_abs(hl) + max_abs(lh))*radix + max_abs(ll)
            assert bound + multiplier*max_abs(target) <= INT_LIMIT
            hh *= radix**2
            hh += (hl + lh)*radix
            hh += ll
            hh -= multiplier*target
            assert dim*max_abs(hh) <= INT_LIMIT
            residual = np.abs(hh)
            row_sums[left] += residual.sum(axis=1, dtype=np.int64)
            if i != j:
                row_sums[right] += residual.sum(axis=0, dtype=np.int64)
    return shift - max(Fraction(int(r), q*q*int(m)) for r, m in zip(row_sums, metric))


def propose_core_columns(matrix, sizes, lookup, phase, flip, cap):
    """Generate correction columns. The exact checker verifies the result."""
    norm = 1 / np.sqrt(sizes)
    normalized = matrix.astype(np.float64)
    normalized /= SCALE
    normalized *= norm[:, None]
    normalized *= norm[None, :]
    values, vectors = np.linalg.eigh(normalized)
    active = values < float(cap)
    heights = np.sqrt(SCALE * (float(cap + Fraction(1, 200_000)) - values[active]))
    proposal = np.rint(vectors[:, active] * heights * norm[:, None])
    assert np.isfinite(proposal).all() and max_abs(proposal) < 1 << 31
    amplitudes = proposal.astype(np.int64)
    possible_spins = [j for j in range(CORE_SIZE//2 + 1) if (-1)**(CORE_SIZE//2 + j) == flip]
    spins = []
    for z in amplitudes.T:
        vector = z[lookup] * phase
        numerator = dot(vector, casimir(vector, CORE_SIZE))
        denominator = dot(vector, vector)
        assert denominator > 0
        best = min(possible_spins, key=lambda j: abs(numerator - j*(j+1)*denominator))
        spins.append(best)
    print("numerical proposal below cap", float(values[0]), "rank", len(spins), flush=True)
    return amplitudes, np.asarray(spins, dtype=np.int64)


def check_rounding(raw, rounded, divisor, squared_norm_ratio):
    """Check |raw/(divisor*sqrt(squared_norm_ratio)) - rounded| <= 1 entrywise."""
    assert divisor > 0 and squared_norm_ratio > 0
    grid = 1 << 30
    lower = isqrt(grid**2 * squared_norm_ratio)
    main = divisor * lower
    error_squared = 0
    for u, v in zip(raw, rounded):
        u, v = int(u), int(v)
        error = abs(grid*u - main*v) + divisor*abs(v)
        assert error <= main
        error_squared += error**2
    return Fraction(error_squared, main**2)


def rounded_column(vector, divisor, squared_norm_ratio, weight):
    if divisor < 0:
        vector, divisor = -vector, -divisor
    masks = states(CORE_SIZE, weight)
    assert np.count_nonzero(vector) == np.count_nonzero(vector[masks])
    source = vector[masks]
    proposal = np.rint(source.astype(np.float64)/(divisor*sqrt(squared_norm_ratio)))
    assert np.isfinite(proposal).all() and np.max(np.abs(proposal), initial=0) < 1 << 31
    rounded = proposal.astype(np.int32)
    return rounded, check_rounding(source, rounded, divisor, squared_norm_ratio)


def spin_project_and_round(vector, spin, flip):
    center = CORE_SIZE // 2
    projected, divisor = fixed_spin(vector, CORE_SIZE, spin, flip)
    assert max_abs(projected) > 0
    mass = Fraction(dot(projected, projected), divisor**2)
    leak = dot(vector, vector) - mass
    assert leak >= 0
    lifts = {0: rounded_column(projected, divisor, 1, center)}
    for sign in (1, -1):
        lifted = projected
        norm_ratio = 1
        # At weight 9 on 19 sites, the core magnetization can be -2,-1,0,1.
        maximum = min(spin, 1 if sign == 1 else 2)
        for delta in range(1, maximum + 1):
            weight = center + sign * delta
            lifted = ladder(lifted, CORE_SIZE, weight, sign == 1)
            norm_ratio *= (spin + 1 - delta) * (spin + delta)
            assert Fraction(dot(lifted, lifted), divisor**2 * norm_ratio) == mass
            lifts[sign * delta] = rounded_column(lifted, divisor, norm_ratio, weight)
    return lifts, leak / SCALE


def local_certificate(check, geom, swaps, vector_data, shift, propose_cap):
    factor, remainder = divmod(SCALE, check.SCALE)
    assert factor and not remainder
    swaps = {term: w * factor for term, w in swaps.items()}
    local_floor = scaled_floor(shift)
    all_columns = {}
    all_errors = {}
    all_reflection_signs = {}
    projection_inputs = []
    witnesses = {}
    loss = Fraction(0)
    seen = 0
    for i, (signs, reps, sizes, lookup, phase) in enumerate(check.sectors(geom)):
        sector_matrix = check.assemble(reps, sizes, lookup, phase, swaps)
        if vector_data is None:
            amplitudes, spins = propose_core_columns(sector_matrix, sizes, lookup, phase, signs[0], propose_cap)
        else:
            assert tuple(vector_data[f"signs_{i}"]) == signs
            amplitudes = vector_data[f"amplitudes_{i}"]
            spins = vector_data[f"spins_{i}"]
        assert amplitudes.dtype == spins.dtype == np.int64
        assert amplitudes.ndim == 2 and amplitudes.shape == (len(reps), len(spins))
        assert max_abs(amplitudes) * int(sizes.max()) <= INT_LIMIT
        assert all(0 <= int(spin) <= CORE_SIZE//2 and (-1)**(CORE_SIZE//2 + int(spin)) == signs[0]
                   for spin in spins)
        # Congruence in the signed orbit basis. B^T multiplies by the orbit sizes.
        weighted = amplitudes * sizes[:, None]
        update = integer_cross(weighted.T, weighted.T)
        assert max_abs(sector_matrix) + max_abs(update) <= INT_LIMIT
        sector_matrix += update
        del update
        floor = factor_floor(sector_matrix, sizes, shift)
        del sector_matrix
        local_floor = min(local_floor, floor)
        seen += len(reps)
        print("core", signs, len(reps), "rank", len(spins), "certified", str(floor), float(floor), flush=True)
        projection_inputs.append((signs, amplitudes, spins, lookup, phase))
        witnesses[f"signs_{i}"] = np.asarray(signs, dtype=np.int64)
        witnesses[f"amplitudes_{i}"] = amplitudes
        witnesses[f"spins_{i}"] = spins
    assert seen == comb(CORE_SIZE, CORE_SIZE//2)
    for (flip, reflection_sign), amplitudes, spins, lookup, phase in projection_inputs:
        for z, spin in zip(amplitudes.T, spins):
            full = z[lookup] * phase
            columns, leakage = spin_project_and_round(full, int(spin), flip)
            for m, (column, err) in columns.items():
                all_columns.setdefault(m, []).append(column)
                all_errors[m] = all_errors.get(m, Fraction(0)) + err
                all_reflection_signs.setdefault(m, []).append(reflection_sign)
            loss += leakage
    lifted = {m: np.asarray(columns).T for m, columns in all_columns.items()}
    return local_floor, loss, lifted, all_errors, all_reflection_signs, witnesses


def hexagon_rotations():
    assert len(UNION_SITES) == 19 and CORE_16 <= UNION_SITES
    rotations = []
    for r in range(6):
        a, b = move(UNION_CENTER, (r, 0, 0, 0))
        g = r, 0, UNION_CENTER[0] - a, UNION_CENTER[1] - b
        assert image(UNION_SITES, g) == UNION_SITES
        rotations.append(g)
    for point in UNION_SITES:
        rotated = point
        for g in rotations:
            assert move(point, g) == rotated
            rotated = move(rotated, rotations[1])
        assert rotated == point
    assert len({image(CORE_16, g) for g in rotations}) == 6
    return rotations


def rotation_labels(rotations):
    support = sorted(UNION_SITES)
    external = sorted(UNION_SITES - CORE_16)
    masks = states(len(support), len(support)//2)
    result = []
    for g in rotations:
        inside = [support.index(move(p, g)) for p in sorted(CORE_16)]
        outside = [support.index(move(p, g)) for p in external]
        result.append((bit_projection(masks, inside), bit_projection(masks, outside)))
    return result


def weight_index(m):
    masks = states(CORE_SIZE, CORE_SIZE//2 + m)
    rank = np.full(1 << CORE_SIZE, -1, dtype=np.int32)
    rank[masks] = np.arange(len(masks), dtype=np.int32)
    return rank


def base_column_reflection(column_groups, reflection_signs):
    reflection = (2, 1, 4, 0)
    outside = sorted(UNION_SITES - CORE_16)
    inside = sorted(CORE_16)
    outside_reflect = [outside.index(move(p, reflection)) for p in outside]
    inside_reflect = [inside.index(move(p, reflection)) for p in inside]
    outside_masks = bit_projection(np.arange(1 << len(outside), dtype=np.int32), outside_reflect)
    dimension = sum(sl.stop - sl.start for _, sl, _ in column_groups.values())
    permutation = np.empty(dimension, dtype=np.int64)
    signs = np.empty(dimension, dtype=np.int64)
    checked_weights = set()
    for outside_mask, (columns, source, compact) in column_groups.items():
        target_mask = int(outside_masks[outside_mask])
        targets, destination, _ = column_groups[target_mask]
        assert targets is columns
        m = len(UNION_SITES)//2 - CORE_SIZE//2 - bin(outside_mask).count("1")
        factors = np.asarray(reflection_signs[m], dtype=np.int32)
        assert len(factors) == source.stop - source.start == destination.stop - destination.start
        assert np.all((factors == 1) | (factors == -1))
        if m not in checked_weights:
            masks = states(CORE_SIZE, CORE_SIZE//2 + m)
            reflected = bit_projection(masks, inside_reflect)
            assert np.all(compact[reflected] >= 0)
            assert np.array_equal(columns[compact[reflected]], columns*factors)
            checked_weights.add(m)
        permutation[source] = np.arange(destination.start, destination.stop)
        signs[source] = factors
    assert np.array_equal(permutation[permutation], np.arange(dimension))
    assert np.all(signs[permutation]*signs == 1)
    return permutation, signs


def indexed_cross(left, rows_left, right, rows_right, tile=1024):
    assert left.dtype == right.dtype == np.int32
    assert len(rows_left) == len(rows_right)
    assert np.all(rows_left >= 0) and np.all(rows_right >= 0)
    assert len(rows_left) * max_abs(left) * max_abs(right) <= INT_LIMIT
    result = np.zeros((left.shape[1], right.shape[1]), dtype=np.int64)
    for start in range(0, len(rows_left), tile):
        portion = slice(start, start + tile)
        a = left[rows_left[portion]].astype(np.int64)
        b = right[rows_right[portion]].astype(np.int64)
        result += integer_cross(a, b)
    return result


def gram_from_rotations(columns, errors, reflection_signs):
    """Exact Gram of columns lifted to central union weight, using cyclic rotations."""
    rotations = hexagon_rotations()
    labels = rotation_labels(rotations)
    label_count = 1 << (len(UNION_SITES) - CORE_SIZE)
    column_groups = {}
    count = 0
    rounded_entries = 0
    rounding_squared_mass = Fraction(0)
    for label in range(label_count):
        m = len(UNION_SITES)//2 - CORE_SIZE//2 - bin(label).count("1")
        if m in columns:
            vectors = columns[m]
            width = vectors.shape[1]
            rounded_entries += width * comb(CORE_SIZE, CORE_SIZE//2 + m)
            rounding_squared_mass += errors[m]
            column_groups[label] = vectors, slice(count, count + width), weight_index(m)
            count += width
    q = len(rotations)
    blocks = []
    first_inside, first_outside = labels[0]
    for step in range(q//2 + 1):
        other_inside, other_outside = labels[step]
        block = np.zeros((count, count), dtype=np.int64)
        pairs = label_count * first_outside + other_outside
        order = np.argsort(pairs, kind="stable")
        cuts = np.flatnonzero(np.diff(pairs[order])) + 1
        for rows in np.split(order, cuts):
            a, b = divmod(int(pairs[rows[0]]), label_count)
            if a in column_groups and b in column_groups:
                left, i, left_index = column_groups[a]
                right, j, right_index = column_groups[b]
                block[i, j] = indexed_cross(left, left_index[first_inside[rows]],
                                            right, right_index[other_inside[rows]])
        blocks.append(block)
    assert np.array_equal(blocks[0], blocks[0].T)
    assert np.array_equal(blocks[q//2], blocks[q//2].T)
    assert 0 <= rounding_squared_mass <= rounded_entries
    action = None if reflection_signs is None else base_column_reflection(column_groups, reflection_signs)
    return blocks, q, rounding_squared_mass, action


def cyclic_gram_sectors(blocks):
    """Real rational congruences for the four distinct Fourier blocks."""
    b0, b1, b2, b3 = blocks
    assert len({b.shape for b in blocks}) == 1
    assert 24 * max(max_abs(b) for b in blocks) <= INT_LIMIT
    p = len(b0)
    assert p > 0
    add1, add2 = b1 + b1.T, b2 + b2.T
    sub1, sub2 = b1 - b1.T, b2 - b2.T
    sizes = np.ones(p, dtype=np.int64)
    yield 0, b0 + b3 + add1 + add2, sizes, 1
    yield 3, b0 - b3 - add1 + add2, sizes, 1
    for k, sign in ((1, 1), (2, -1)):
        real = 2*(b0 - sign*b3) + sign*add1 - add2
        imag = sub1 + sign*sub2
        # The corresponding Fourier block is (real + i*sqrt(3)*imag)/2.
        matrix = np.block([[real, -3*imag], [3*imag, 3*real]])
        metric = np.concatenate((sizes, sizes * 3))
        assert np.array_equal(matrix, matrix.T)
        yield k, matrix, metric, 2


def overlap_certificate(blocks, q, rounding_squared_mass, action, ceiling, splitter=None):
    print("rotation Gram dimension", q * len(blocks[0]), "column block", len(blocks[0]), flush=True)
    verified = Fraction(0)
    sectors = cyclic_gram_sectors(blocks) if splitter is None else splitter(blocks, *action)
    for k, congruence, metric, scale in sectors:
        assert max_abs(congruence) <= INT_LIMIT
        congruence *= -1
        bound = -factor_floor(congruence, metric, -q*scale*ceiling) / (q * scale)
        del congruence
        verified = max(verified, bound)
        print("Gram mode", k, "dimension", len(metric), "upper", str(bound), float(bound), flush=True)
    ceiling = (sqrt_upper(verified) + sqrt_upper(rounding_squared_mass / SCALE))**2
    print("rounded Gram upper", str(verified), float(verified), "after rounding", float(ceiling), flush=True)
    return ceiling


def exact_controls(splitter=None):
    a = np.array([[-2, 3], [1, 2], [2, -3]], dtype=np.int64) * (1 << 29)
    exact = np.array([[9, -10], [-10, 22]], dtype=np.int64) * (1 << 58)
    assert np.array_equal(integer_cross(a, a), exact)
    rows = np.array([2, 0, 1])
    compact = a.astype(np.int32)
    assert np.array_equal(indexed_cross(compact, rows, compact, rows, tile=1), exact)
    try:
        indexed_cross(compact, np.array([-1]), compact, np.array([0]))
    except AssertionError:
        pass
    else:
        raise AssertionError("invalid spin row control passed")
    check_rounding([1, -1], [1, -1], 1, 1)
    try:
        check_rounding([1], [3], 1, 1)
    except AssertionError:
        pass
    else:
        raise AssertionError("broken rounding control passed")
    assert sqrt_upper(Fraction(1, 4)) == Fraction(1, 2)
    # Six rotations of the two columns e_0,e_1 on a six-site ring have
    # Gram eigenvalues 0 and 2 in each Fourier mode. The real congruences
    # preserve those eigenvalues after dividing by their scales and metrics.
    unit = np.eye(6, dtype=np.int64)[:, :2]
    ring = [unit.T @ np.roll(unit, shift, axis=0) for shift in range(4)]
    for _, matrix, metric, scale in cyclic_gram_sectors(ring):
        normalized, remainder = np.divmod(matrix, metric[:, None])
        assert not remainder.any()
        assert np.trace(normalized) == scale * len(metric)
        assert np.array_equal(normalized @ normalized, 2*scale*normalized)
    if splitter is not None:
        traces = {}
        for (mode, _), matrix, metric, scale in splitter(ring, np.array([1, 0]), np.ones(2, dtype=np.int64)):
            normalized, remainder = np.divmod(matrix, metric[:, None])
            assert not remainder.any()
            assert np.array_equal(normalized @ normalized, 2*scale*normalized)
            traces[mode] = traces.get(mode, 0) + int(np.trace(normalized)) // scale
        assert traces == {0: 2, 3: 2, 1: 2, 2: 2}
    small = np.array([[4, -2], [-2, 4]], dtype=np.int64)*(SCALE//2)
    sample = factor_floor(small, np.ones(2, dtype=np.int64), Fraction(9, 10), tile=1)
    assert Fraction(899, 1000) < sample < 1
    try:
        factor_floor(-np.eye(2, dtype=np.int64)*SCALE, np.ones(2, dtype=np.int64), Fraction(0), tile=1)
    except np.linalg.LinAlgError:
        pass
    else:
        raise AssertionError("indefinite factor control passed")


def certificate(operator_data, vectors, shift, overlap_trial, requested, propose_cap=None, save_ranks=None,
                splitter=None):
    start = monotonic()
    exact_controls(splitter)
    check, geom, swaps = checker_with_operator(operator_data)
    assert vectors is not None or propose_cap is not None
    local_floor, leak, columns, errors, signs, witness = local_certificate(check, geom, swaps, vectors, shift,
                                                                         propose_cap)
    if save_ranks is not None:
        np.savez_compressed(save_ranks, **witness)
    print("pinching loss", str(leak), float(leak), "seconds", monotonic() - start, flush=True)
    gram = gram_from_rotations(columns, errors, signs if splitter is not None else None)
    del columns
    overlap_bound = overlap_certificate(*gram, overlap_trial, splitter)
    lower = local_floor - leak - overlap_bound
    print("final exact floor", str(lower), float(lower), "seconds", monotonic() - start, flush=True)
    assert lower >= requested, (lower, requested)
    print(json.dumps({"interval": [str(requested), str(check.rhombus_upper())]}))


def reflection_orbit_basis(permutation, signs, parity):
    """Sparse unnormalized columns for one reflection sign."""
    rows = np.arange(len(permutation))
    paired = rows < permutation
    fixed = (rows == permutation) & (signs == parity)
    roots = rows[paired | fixed]
    partners = permutation[roots]
    is_pair = roots != partners
    factors = parity * signs[roots] * is_pair
    return roots, partners, factors, 1 + is_pair.astype(np.int64)


def reflection_linear_tile(terms, rows, columns):
    """Evaluate a signed sum of source Gram slices without a full-size temporary."""
    tile = np.zeros((len(rows), len(columns)), dtype=np.int64)
    for matrix, coefficient in terms:
        values = matrix[rows[:, None], columns]
        values *= coefficient
        tile += values
    return tile


def reflection_project_into(target, terms, left, right, scale, tile):
    """Fill a congruence on two reflection bases paired by the matrix parity."""
    roots_left, _, _, sizes_left = left
    roots_right, partners_right, factors_right, _ = right
    has_pairs = np.any(factors_right)
    for begin in range(0, len(roots_left), tile):
        part = slice(begin, begin + tile)
        rows = roots_left[part]
        product = reflection_linear_tile(terms, rows, roots_right)
        if has_pairs:
            other = reflection_linear_tile(terms, rows, partners_right)
            other *= factors_right
            product += other
        product *= (scale * sizes_left[part])[:, None]
        target[part] = product


def dihedral_gram_sectors(blocks, permutation, signs, tile=128):
    """Yield (mode and parity, integer congruence, metric diagonal, Fourier scale).

    Use G_d = X.T @ U**d @ X in order d=0,1,2,3. The reflection sends
    column i to signs[i] times column permutation[i] and reverses U.
    Paired modes 1 and 2 each need only one real reflection half.
    """
    assert len(blocks) == 4 and tile > 0
    b0, b1, b2, b3 = blocks
    count = len(b0)
    assert count > 0
    assert all(b.dtype == np.int64 and b.shape == (count, count) for b in blocks)
    magnitude = max(max(int(b.max()), -int(b.min())) for b in blocks)
    assert 96 * magnitude <= (1 << 63) - 1
    permutation = np.asarray(permutation)
    signs = np.asarray(signs)
    assert permutation.shape == signs.shape == (count,)
    assert permutation.dtype.kind in "iu" and signs.dtype.kind in "iu"
    assert np.all((0 <= permutation) & (permutation < count))
    assert np.all((signs == 1) | (signs == -1))
    permutation, signs = permutation.astype(np.intp), signs.astype(np.int64)
    assert np.array_equal(permutation[permutation], np.arange(count))
    assert np.array_equal(signs[permutation], signs)
    assert np.array_equal(b0, b0.T) and np.array_equal(b3, b3.T)
    for block in blocks:
        for begin in range(0, count, tile):
            part = slice(begin, begin + tile)
            reflected = block[permutation[part, None], permutation]
            reflected *= signs[part, None]
            reflected *= signs
            assert np.array_equal(reflected, block.T[part])

    even = reflection_orbit_basis(permutation, signs, 1)
    odd = reflection_orbit_basis(permutation, signs, -1)
    n_even, n_odd = len(even[0]), len(odd[0])
    assert n_even + n_odd == count
    for mode, sign in ((0, 1), (3, -1)):
        terms = ((b0, 1), (b3, sign), (b1, sign), (b1.T, sign), (b2, 1), (b2.T, 1))
        for parity, basis in ((1, even), (-1, odd)):
            sizes = basis[3]
            if len(sizes):
                congruence = np.empty((len(sizes), len(sizes)), dtype=np.int64)
                reflection_project_into(congruence, terms, basis, basis, 1, tile)
                assert np.array_equal(congruence, congruence.T)
                yield (mode, parity), congruence, sizes, 1
                del congruence

    metric = np.concatenate((even[3], 3 * odd[3]))
    for mode, sign in ((1, 1), (2, -1)):
        real = ((b0, 2), (b3, -2 * sign), (b1, sign), (b1.T, sign), (b2, -1), (b2.T, -1))
        imag = ((b1, 1), (b1.T, -1), (b2, sign), (b2.T, -sign))
        congruence = np.empty((count, count), dtype=np.int64)
        reflection_project_into(congruence[:n_even, :n_even], real, even, even, 1, tile)
        reflection_project_into(congruence[n_even:, n_even:], real, odd, odd, 3, tile)
        cross = congruence[:n_even, n_even:]
        reflection_project_into(cross, imag, even, odd, -3, tile)
        congruence[n_even:, :n_even] = cross.T
        assert np.array_equal(congruence, congruence.T)
        yield (mode, 1), congruence, metric, 2
        del cross, congruence




OPERATOR_BASE85 = """
c-kzQcU)9w`u0E9{hTxB%o$*S0qh9&h$Xhz5~HM;LeLZwlU-vrF)=YF#&tK@-E1~Pm);RjdItdk0UK4M2#6p>Q3Rz(5wW5o<$d^l-ai}<FmuXt-}
iNWuQMlamfsP;%by|QK5(*Bf~ynIx*bk~pgU7B+zH%RfSyc-{th5s!a08tQTq{k4)ESU&o@#z-@)Jo;Nf({=7}i2Nyusy1jlT^aRqv!Bs}w$QNLL
5_!>2j0gn_F@&gE`Um=$=;Cdv()mDb<GQyq%_b(GA=>?p=1{5qpWfP(258PXbSbKz93hCv*^Uca|t7d7%8|J}oU@t@zO=n}?gr@yse>cN~C`B&Di
<PR<%fQV{pz&3N@5MNO$D@Y~4)Zl_&Y*Ig*ttfzbCGO<9YMFQGjvB2UbqU#c4J8HRnbv<DxE2m-(!e8p`y`$Bj!iuJJX=QQ>4Sy0=!KzvYBq#F&}
=+ry5KY65Q^S=&iw}41!k(A#ExO8~O2Li8{&&_uGIFKfte&aM%~r>JJw2CB?pm&{uHce`4}YQjRwo+BghItkvBBO@mB{ttDLY5rm`HA^BbbI?pn=
1rZvLf*#J(xQq%&;*}`-4h4EO&c6`ExGH``D={FDU;Jt|YC^3S2^oAfZ*D|ut$@Hi2%bf*)5NklO867e=DDC9%MxV&cje?4VE2tpUsxe0oTMHLc1
faprl?B;tJ!YscAjkNYDIQY5}N)YjxRUxvY=Rrb&i3~cYwy-h@CzT^K47<+bul$L`*M)s&*y31?BE@*wkB4LYXMs`e|z7D5*SGsd{Iy+n>roOO?m
L#DbU7wVg<P%eXLJu(`gJE^26E3+}cG)NQ63fMIF|QTKdtc&~7z406Y>7~Lk-Mv%(K5$bbhs*AHV0me23cT^NC<75bw@;T^w8@Ixs?!685i%6n^6
$m*2y4?b8_z%M6Zm2Vt>XNtb&XUC9<uj9tM4OXcp!!@0Lx)L@F~W%t<%b98#1xFx3#b}_kkmnR<|9@q2;sj7i4DAuLrH3JgcxdSShiAo=YS1ghIw
AH`FRJ-bPRw^b{pu*t18demo|Q9(&R<jD{9-}*N|pKNen&jP(wMxdEO4S3#jl@dK5t@ZI)2_9&@s#t2F`|-$B5j2IZ-Ss;f50cm%{G0Y?pSybv^y
BO&c;I`0CEO{EcI6l}r;HM(noN*go`5FXqn_?rkPKSt08iqELL(RIB^l}u5K<%+2kcpj=e4X#MYQK8`sRMD<rK1q-YXJ{*W#kD0*81;szQJ$ru;~
7kd&n0m@L@++-C?G+Dhp~pZcugZE?}U>cXh{QktU!=0^NtqS@GV085zxId0X0+697`y9pPZAxn%8KaL@FEViupx1Lm2nv{gxuKSU-V$`@ycJK}bG
II5VMv{~m2&k%*)T2wo#V(Fau643xf4<+a2d`2uF85+?Kv<-bv*ExR;JQ*eT<FT5of_*OBo{tTwq?@(R%hp4wzg_&utmC<MYTXiWqi`Y|mt?EY>P
z;0P?+IBm=f@gqg2UMQ+<XD4r^&qkGRgjYHXnVfNk23*Kb|%umXLYXO{i;nm=qT+Sa(;^hUjfHzE9T}fE9fjJv^UdQ~f5B+&i?w#|QSU)lhq-bJ<
eF&L!wKhGzzsHLgBqDxe)$ga=bZA3^DI5OzM_BBctr^#n+I0jYYs&=U#vRIRG`O_RRKHlSZ%C1Jp^CdlQ>aqbi^$zvEC`-C1|A@~LI63?THyO4ib
#d2)flL3Yo)A6tntgj2I(pNC?hf;Q!**4!7Q4&Vf77NOpgR}RzigYsgI}qJJDN;?b0G~h!qvt`V=ZcxTFfay`ABN_}GloVD5_w6=EpTNadBjRc{V
#5FneGVz0(fD@*J4Bi2Y<p?6|u~3(07!S%5=rH><!X~LJr)d4ta@2L%}ZBL-0^zWIL)7fXv;R%)g00Xor5a_gti0ZGzY{pLrc4^0L$g&(m~Yl)s7
!CgdFj5=M!Jy}-OoglrpxELHP@)~B$yLR?9DUPhYgmk_>La<>$2hCq{LZ<;dAt~nB#=zho%SD`6$fE53+_Rb}GGjj^AIzkD|7L1+SL7_jI)vnYew
PE-1&v3Pdv_X4KPE24&?0rJ_HD16BhI4PJ{BnRZsi63Du)}(R3U=Yt2@(09(=~;jR5Cbaf}Zn1tlfl$WYRwSpZ(nn%<{0>EGGwcCGRn>jpkw8)#3
!<hE_~XCyJe_jdvhBR~KR}#Za9ZWt2P)Jj-WN%^`H{qia*-^IH(?N;vmBD$jsA_tBUe#F#0{#cr}|Gp2<1<tHzxFUN4LFCe*Zg><P1CefeUwQd#P
*18)CSzBoMC5$LyP8H0?zOftqf|B-0w+_k2eLx-WsjAkBPpmA;$lj0Z%E?G(+&V?PZY&g9)9^+q?t5+PTXv(-yl9bxv+s(@pUD1Gq`YykxObUj0x
VpXwZZo*w7rR*YHnx}+JeFAdI`R-pm`lijgbP1EELdVg7H*d!w+#}6E24fc>X3TUqR$yf!(yx_%Gc1n6XPhMimrZcHdOmkz`I@eGJ(@;He*>SrR(
;VvKw1sV`9`saw9J(?-l=4cz&H=e#VQcwMRBB}-FKXF?g}yoD{r+#>GuZ?L{-kgp%8`vaxPi=)dt%H-DgXo;rfgRjb0oAbdB>r?Hltb*x-dJ-yTn
4bPdkBm<2^l^uUR~M7GtyH|ab9}q`(_K3MSND{1r|azJm@x!g+C=5oL{#yMPp;>u{~L8)A~f**Cq0Ky`if>C2fJI(5;FgabMLC_Jwf@&5S(mreWo
_ENVThC1$A5m+<1RG^Z>bYMgK&|_ih7;YLTx@oA_nI4)U%8wJ)KhP3$q}o@0MyS#xnqLjMF86h*o;3tlsok|n#hSV!bTkGp61%k7u-@D9Yj!C|oY
IOrzyI55VK(z{mVvNCcLd+yC-<#xC?mqmStI$qzLzsuYtj@l@dU2IR_Mg&h42g{jIKb`T>&<-rvla&Tl_a;`931MKrHc;7<GeuSNvPHi)9q?LZ5)
_LAgX4tS8$i@2V)j}k>ImCkIRK?=jdJq=?W?e{cyJ#3k`9ACo2zS_v+vnisNyynk9y(>n%AKE4W+_erN^x<9CY#{ZO*80pldtaRv7pE<KVGBwHZ$
QvNBxxOT}gUlLMfp${+u@41@8@q$l@J^|-o7ujz1~nr|F=Q3b~W!ufm^k}Eh@uEhlt6#tFRE=K<gBDYW#t{Wk4HZHj^<eq1EaFT1$d(=O|aq4&6H
h~*2XUJk4_2rHKFXVhp*B4;osEBqBZFjhA<_&77(Tt6~jQ(6gafu4&I|(OUIiUOjhiw!c44l}D)^Eu1yoiTJcyOE$qk$_&-Hh*1*TPG&SWK~=Y*x
9-QM2^Sc@4(6`_{M!CZ`ut&1dl1B6)@~N_@Z&@{p*|kA#V0M!`i2&JL@@RBr#z!$G-wDQFM4yQZH8Rm?_*EhWU0*vR?4-4-6Pq>VW%**tS0y6Yt(
s~e~{KvylOXg3RdODLIxiqj$@eMG!?AIIO*7EWs1UQ{SZ?1kiGi}01?yM~pl#1TVWeihHAP{$%_ieQ**%fkVTEg<Iwc#;mv_zNoki|`r}lU<>d#j
s_gL1f@#j}ciJ&SvD<52NA{Vii8n_8Bq1OeQ?$C|;cblj>h>iuIhl)+v{d1HKU)i`P+}y*g*1SddIY`oEApkCl;OieP9i#M&Can6-55UBrDOr1RJ
@woi5b4h-(aLprX<)X;ep`5i__z}o+6R5e?E@R|)L{Wb?t&g}y|O93JbCuJ*!(cMid*H9+k-z^S~F;(5)=)q=qe=g^mDvbwO8l#58WYU!fo3MY-6
RyP51pR8MV3u%ttJolmgWF9e4oHJOFu5opqY%=im9j%JmU>1p6kmqwh6zrr5IlZ@FL#D3pHW>sf6F1MYbgbVa%-7wlDb#Ou~nae?nJL(Gsbb_iX#
k~B01f)Kojf-sXJ0+nTJ#rDtai&d6pWFa#-BIPd0w*sHT()uDK?qnc(aNP0v;-$46kN4nxj~BiY+V99lf{nkQ_o_;WLjW`+;vS)SHu4{O!wCdL_#
WYhR6Wwk-}dVSrM@2J^}Od8dthP^!kE4{;5lQG?$M-Ns}*pQ6F_XRrZ&4lJkAeNt8!wcTpfojRknQ-J2%H@(&Jr$k_e6A-rDNLc;yes3m*5oK~Ux
C26I2sDvT?D5j2!0NrrZw{6JlL;O{QqSTYQ}08FpsYd5=Nm6WSFdv;%e#Ftwzaxut;mMzY{dfktbhbL4BmT`XPCA6H>D!v40I>UO@v-Y~$Y{Igt0
h4O(-F9q}YQIm76pyG&(VTN51^g{+32%XL*3q@0iCv{sX~<t1R@dJ%WlBiapUHV{uA7g$s_Q#Tia&$Jm1J17|E)84t#u!j3iOcAkc4x3F8DkQjo9
JxRo*-7U(-S?-8ERVD3&3GW2FVGcRRqZVKJYGAl5uchHx$*>Ds<mjo4VLK&^05#qx5zPu^4YZ;(r1V_KVUgV%9S<DOJGkni)UU#@)GLE#)7c-Hng
2&Y+#=GBNJ7{vMEun+++;pa5FjZp18hlnMGl(#CY|ybwalBOYRxMhG)lA=3QG<Z4F=zF_04XTA%vw#?aTLGYbqZSi_lP%(30lRS%#^yJ*;5*braN
WdC6p#Hw*}E~_9_!;q*gFc*6TA>>2j)F|4JcZa4mY+CB=1G|<PboCIb%~2l;%5&f`;SMK$o-XfJ0KukWWf+*l0$jbzq3~Tgy^DElW4D}PFf>hxb6
{_}`0z@s6Po^p)2GNRYZ@+?Bi2aB7$#OMVqzWT%%UeVP|X8Fw*`{FS2b8r<!|zl46^k&!<fedMm#+n`#`ww4FugI`0&%Xoue}F)=($!z^EYpZwiH
OLhd;Uk(D6-?I_Vvlb?VK!@#vy(9{CD{uely;M)HXaaa)C-k~-dxuH(99XP?53nz)=MU3UIL%j`^PJnWF4|hBUCftEh4rY%7AUM8`dR~b74j!iYk
UrmlgpC+5LSPXPHx3#ZWr&gxvH^nz=#K`jdUJYQjvU^Var5Xz6)0s2JzgT0wUX_9op@^l3;uvydZ5<7MgEC=qVh;eo{N*Ye07Ztii~xo(XjQ?Fz+
KIM{Cuo-_vzJ$Zl%sreYE@Pj<Ao9nAo1;S*NBUWioK-JQ7KN^qE~Eqa?yB}4Kv79HPKqIk>lp6eVUy9?HI{h*Z02eI#6w9S#)Z$a?vV&+^a{X3cM
$X^wG5h!9GhTc_I&rzkB!6OSsJuc8SY~0qaGpn32t6Q~mY`gqymsP;4JI)>#C@DaKcb-5uK4F!H^weHVXf>iL4s?$$GF%BJst9IuQ-$XNJP%Gs!w
INbK2<Uo+gBaZMrhc@^}^8^EY(yUH^umTg37M@FsNl2Jh#GS208ga<@=W5$>n0oI;xN3*ZE)OFcbH*TK6#CmW^Oe4uqRiam-%G+(#*Vq1}HcQ`}o
Elzf7i*T^FPa_w&F9%lHRj!(slT!tG75X+*W)C>vsd3q?-o8VOhqX#h}YWhivcm@7lWL)b2yNXvR=eU4^FjA#?5gl2rYVrgNXoS#aO4oSDE=Oqr6
B-tnMUF80;1WpBb~0BcK3^=mIAcc0_jX4QQRjN3uh0gqMP?wx<Yhv~r&PJs;?}G71IB2};z+kx%;c*2VlkYiA!&fb>r0j4W*!20lh<THIJUs}a5}
YNB8gGOgaA)t;d(D`>^M-^TGm}D;9d(u%@p{x5vq1!*paB`I>d8kRPu^^VGMgywh5QrpsM8-$-5@W13Ubl2~^oaa10jdln)OTeSl9RSFn%OZu=4B
%a9qu*ti8Ay@iLqBo5D1s#=8|&W8oWagH6UC)~C}?hJVRC`>f)!+ya0IX)%ig6jT2+C4}Emj&d$fjB;~<5i?O@r~^C!tgI1Z?LfU$?YYnZaI2JNC
*!A&Rv0KQrP;X9k*;*d;v*~$DukuPYm*a5qDLO6t>gRUJ89z(>KH7N)mP^9buYmdm&&CYv4HA76Q}jVc3`U8EdH_A#krYa{_yURTNwR@M%4}m%^J
E&IdA_`~{UWsBja?SK+X!*k>~-0kM~)Us@jtxVlq2P>Egl_fnGwL%5zW&NF+#3YI#9{3W@%grPKvaKi%<Usk6&`l{0cr>4`8g1d8BdOJtPJH*E7`
1q~DgreatP~*>$_UQn=E?i9K#hL9d?e#qdb<QE<3!C*kZ)0CeDY15i^~^T*zd?H^HmhBs3VwM~`@);qo}jN;<OGio2iTxFjztML_Od#aCw6Y3CyK
GhkB@!cT5<3!NuArZr-s>{E@wV;pRh|gAg4`IN*c7K4YVhCyTPS5j2&|EQ^RyR`lm^{6Mi{wqbl<w#pS-VzjcKYwnMp}BIptN*}g`e;Ge~lkb6+u
Tq5m@GotaE5CRO06LiD)8*u}TIW6ho`{}{9o6tr^;Xra5;NlMB=y4qMT%`?+#lI%8wj!PM2)W0Jz2MJ()WKkE64X6D)zipb=&5CqUT$zw=WCzy#y
k5H99w}RuEDVviJoqtXP@HsQhMsEqWja(r^20Ca8qdPLl#j^;Hr{mh59;%OYhLg8icN=aLyhN37&eOE>%FHJ#~M|p1(}B?hpdEGv{A$!H~kaU&S-
zYv6Pg)B}nVh0DO<6;ucLc#<j_WxYJWdjj{~#`rLya2<-4unQkyWHUUasYmrH1n|?nw;K<+>R#WEkTf8r5%eNTq$~GDTrZU1Q^Bq9uXJh~8f2tq5
W<fbVB{_dCDy3BB%r8~(8zN@<p#L$L%BQf>~WHz|1)ak=IqGDck~!&a2B5ORPyvHqqYbEZs$2Sze0K5q%^rH))xms!HzsJUVt!cU@}Q4&mQs*AD}
d?)_FF{KSGq9#hF5|)X&-2OxE?0t|*sgCv%x7tp>Za3`c)8zs2$9@)g2;Lowe_n0Oyi<<RBLk_XpFCqKk9g&f`!dn;hl*dkf?n9|Tf1T;VwQ${SI
K#?;fN)XX6sKbuIH1bu06WL^T_am#8Q#>Kfu&DnpRlcd}UC7cuLOj2m7xPTrAHp!I8G^qcr0}royi}KTmd&o>B9>!Imjv^IcTw<xs=p1Q>k=_*o2
qfEIxP(HmGw&N2h{pcvvUQ^Do4){HwJOg)Rg;)OFt6=E{fD{VVHRm^f--!rzujF3(hHE6~7|*BlYn)V(~`#)c;uG7Nej+vJOt?x|M_}E+^C!9!%o
-RYK)T`GT1`=VywofReg`b>)CXOJbC0cJBqOE^-@tYC$pksckm0ECfe0ZO0rqH!)4&E_Jy%&ICi1egpL62y~<UWYIOp%9+E+{VnW@AlB)Ov+{XPJ
A{z!swc9+)nUjPQ*mas+!p}Nt@kbbTrn@oc*=xC*;?{=LmU0ev_wx#>-)gkOOhST<|ZxB-7rJqCbRfW20`jlJP?`ddUfx2?6xn2`z>UUK1)@@C*t
8r2u?i3-~5oGHkmvX*B|Fner1Vi_iZ5c6*zIz$mBv&Y)&21adsWubWtJL9G!fG;zI=L6<O2_awrA{r=xred$E8uTe0XyMtQu!$CtA3_aKTv*`zoJ
DQi8}QQJ{7xNSv&Lf!A+a0(&zBSbQG&W58d?pagyc1pj%$;Vm~<sebT0~yUdjNSf`dLw|E+Z@q(0xn#D3$M|$s|;x^61$Ql;La-Qc2O`?0$d0ZF_
g#P!N<eFoyTx){Uv6s@)fFXg>u(j+>pz2csB`$cd>d#T~kqKsXpfi)1xk;l6t`6Tp+Ej638zAQtEO#$^YX4onrt8p@5Buno6g*7vHc(CimatC%{5
JQoFsPN?a@_Y!Tv?E0JEp+N*nU|4XE-Lj7D;0J<@UReK9`XF9nVs#2!03r`thw$rdJi|GVAoyb_}cD`&hVXoZuVDu!IVW>e6{wW@QNvWM@Tgsui$
p^yOda(Q+sD?MI&W=e^RtBsq>&5kHYB7D4(ETB<?x031L|Y1F9EP0?#ZqqwzI<N72L(8{Gxd3i1M2M2i?AE9#4@_DR#lP0W5sI3*I`jnoUq|G*WU
YwRje<W5zoWSBNT!UPw01Lv?}7&Bc$m6Bc7b9dSPr)eTUX}CP5uI4(Y-<i23WKVr$B|1oNT=W-q+4K6$~4>t-xrlN7hfAW&Un5Os{mCxV}l8`!{H
atwp2?|0<y#Aq>Sd<!etz%tK+`R$~F-xa?F%EP5^U9g(r`iay%eOgYq%GQ$ua6~Zh<Tdd0(U+}8g)3juDj3|^N3NFe)d{zT71p{9Nh+#6PUQDJ9M
;13TV&l(QOYzi;6tUbn%Q1Cr(zceiEEM=S;pw;6~N6$zzbPA>|ubiQ;NZzOFTg4f~8#G`81B9BN062Q1S$yi+MQ7Wgu=j8>=E5-a~QoWakI4O@AG
!TGh4p4Qf_U*q`!?XZ)?)a!obQUPatqcI_u)$4c7z)KGP}5^{|P*jYzNy<D^1A{p+^nC+LxZ0|fEjrT=@e-x>M4oa6_r~4TY?yO-2e5`%kMZ3HcP
-m~9dt6q$Jt4I}6s(hfu+83YHZThbS0LprMamCi=Y5)4bQrczN$Q(o^zeZEG=eDa2Nq&2M~gz`9!l6^bT0#6J+U(J{X^TCh8+&wK!p{$V;OQeX4k
L8iG4KT2)finaMB{l3XQYqx}(HO*RTsa=~@hLheVLG7VcUkmXheWQ3>so_S`g670o7}|A?6<NIMWic0Qlez}IrwOu94ygMtN=c8IFBQ7|v@I_9{E
8vd(wFtRJ)@%C!Cf_@7+Ca~)lctZA+aVkq-gY#L9Is9`7BQ8*yZ!)?wE}(OsaMnQV`A+Hf5%sv=%j_<OGM4qyiYM!Ky04VV-m*@qh260|q~}DVkB
0Ps8|!qWeJ{o=q3hGdKvR{o6+4;^UHnbjR{Q|wZ9C<PLYQ@@q7CO4P}~176i3YOTg13YsO2Y={s_#)o>DnbXY&j&u~^KTuH1Mce&+qNF60}F`<fk
NpHpx+Lvk&{)4xz6Z{#ySAb5cLsy}Z9J9JNx2YQI^aHnmEXY`zxKD=GPM7c_=w^0r!$UB@~a69$q)cyhTPeZ8woJ!BA5n91S7b7~k2oJNF<ep3{e
mRSu$2b<talW);I7T9ea1xFT^K7jWTIZ<huV7k*1KZKrFVN9fRMBe<T_Q!9d)S#E?8~*YC=aC1o^QtZY;FFVEag3w>roiThtN;MR^<1GNmm;7Jc<
H~<0p8519=f|<CCo-Mn-tkEvLFL5q%sTpA<ukn?pPc%e|$_zG$AbPR&Ev7oz8CC1F6?o%JaOvv^o~_J22>BX&`FCkMR`q)R+dKkf&5^C3j?JdpAn
if`Dguab*YC`g&4U=Cpm@uG~e(R2v;rv!wn(J=^IUMMx%!rfm*S8U~pW5RCNv!rPcA)!TQ8rduE9<&!z4OF8mE%a^do2xqEt^>rZ5ka_m55_T<@Y
Sg(W|$wv{^;7GayX=FS*Ucz(q3<iX}Q;Fk9(ZJf;WimF;LEPx^qf`oRA>xySrJ6Kcv0=T(xI-gZhq<aOr(*b|YufBS|>mzK~L$K^w5(z}Qp3YmCq
k!^Dx}P)hEz{Uy$V*~F@SiT}1px=i~*{fR}d*Tp}<zG1CJeLkMRISCk;qxjZv9QL{?9;`e|+AC?&fw)8HFN1Mf1rDS>19>de`Y+HU!G|C9<_LdD-
lrEP?^+{O)YBvt%O_&qJg&X3L(g>vKc2xPUE@ue-RIu>REvlAAYLkF)bVc|*?_iXV!x{jZoCZ_V#rpA`-HXJgW&uQ%kdx<@;CA1At`>NQWGgy9ZL
spzKx1<-p;&%<41|zv&4-OHvRE_)EZIzJ3<^|U2jv0A4AA8%ojPGo|uDceB>HAD&Nph^E9e3W-e!m4QpA(3>15T9SaAGF(z9Id<pIgnb#_I^iR3r
DMg}6%Zk>C;Y;b1p~~kNtP<XkioP-R{9{^GAXz<Ce^q^3uzdV?7WfK{J3+|}7OW2s!ZdUk!j&*++}|+iEzw!#b_i@#hfxFaU!qh7i(<-0(>Taqx6
p)YHMhozotz@-RqXM%<h5(^%RbzAlRUea9JJB0pLg6XcLvYBnz$9S!*7v6qk$Ye0;{kZ%qw23<b1t8X5qBMqvD*$3)Z-;eJQq%EE8=+Cu@!0#~4^
Yt6{!D!mdS`!^|?{BwKd*H_P+41&hdsyzkl}WtdD04B$n(vC%eYE%S?Ig6Cqyc!Rq8iMh5x)$5~X1x19Kha~uIXZbfEq)(;Z*HINhEOw6=HVf|2n
Cv*A<SRv=PU-OO;M^X}<4OP%Pc5H1aYUeqc81CeP@Ue2a-L02aexb)3eO@4r#Kbe{e&W4L68m}oT=k3f+c%`wRb_4GY9vr#Z&)Pjt8)1zu?&%iz9
oCbE5>xmFPSP9<y=bGN^!`S|X1~<@;!CJ!^WO#VMMG>2hl@Y`u7Dc|1#w;+f;>QKn6_VvXa17(0VfoCUFJHKMFo<r=!GGb(*5E*qIpiD%8VO_9Wc
6Nm+#BcZK=sDBP_>xl-ZigmA00`KMU<%T!;4!dWwGh3zJ|B3k<sd9!q6prQoX0rzD*w|@?vx?Y14tDN<T)#vKo52d+)V1!h&56J(+4gd_9?OmxO}
S>I?wV%mt+NXE#ImxNt#ZwzORv~O=Hsnv&jfYd?3L$=@YQe@tTI;eWICk-6%S!`D^}juyh`OZ%eW;A_M<UC(qdz`K|;_VB!4Hy;<&m@1c9;=7}qP
+kRp#b>+G*uD#!9k>pWBLf7ztMm)YIkzq&}z3*R-sw&|xSN3;vQX6~$>yJ+k<&-Rz6=;42uTUhp*Ce0luhQenIU5zlzpUYZ4Wt}0Q)HY0}%&Kp-J
qb*Yx+vI<8?0{q$u7Pd>}flx8c%{1o+7DyDQb(LaPdmn4E;xRrGTXKMoRl%zDjI?HlYP3cfzngYoXb(gF9{uviD-c+Al18Dq(kLJ}X&2!|gaM8p^
RF%LVeeFXyKI-iEqmY^+{X#T>%GSB(Fj`tqT~zpWfSBJPVFhebsq?I;=pjW`fa@`-Og3=F*?UR{oeF(_$QK$mx;U^-<Pn><o>Ox`BVy~)I6L-OI_
xcCDpte52cHc(w4guZA@-T{&?eEeCjmHKELlL{g+?O~0u<9Qt9frW+>8!Y181U&+SxdukI^Oxvg>}i-wu8VPD6-#&n4%{Lt0RKbO{4pM!fp~Ej3*
97#<f(TTo1h?>3@22&i*e%an`bz*@52oz!mURz9GU}{x#ah)Q9z8mEBGo{OEF0mwkFxBB*!*k_x-ijN0;c)_UBil>x?5s<M=}MwNn^bmM39fw8;D
{bWNsuyvP;yv>40riw&x$%K8l2^K>(8MIWyF4LJ}dzwhNyT@|!PuDDM7yx)*6Igz$}!9O28WSV@l1H)RAuEWBC&Q{=rJqG=`wXRVLoO!{I57Ry#c
P#QevF}(Y*dvv$AcSB2m1yoE9xGUdja+t*ugjx6cF^wvX-jp#lp9XQBBQ7Ac!usjWS@Axo3OwA)1?fWp80wNEYOoj7~e%uEPtt8p{H~w=;iQo^E7
QvI-|gi<iCJA9XOp90KEEn+t^hNg{?FkI4aQK4SDkR1#Suy>JFA*$5kAjJdTO%-Wx)zwHR6kc55q3=CNYzGhEzE12%O20mQKHl;ESxIyQxI=)+($
6Ynh4_Dn^;E5ZAqcyqR4%y)=8#sMHsg6}1$H%kq6V)Pz4Wu}>Lt6=Fim$j8}QidjwBf*d-$n!L2RyGoQJX=0zpvqi|;<@Pi9OEBQdnBmiuZAy1Aj
W^MMAQjsI5r5@_VvO+$-LT%+zoLt5<2}kW_|Z<C2IgX{M@kgVl+NJZfJdNs!}l9XkgRKY%<STZZTMj^(`N5P41x$r6%Sb|5y=zmM_~w7uxXHz&z{
a6+z~fdQTYF{$kZ_3csaOZ-~><x1B<UF?@Mcai7n!mS~&Ik^2>rxrpTLK*m?p9ROi)JzYxx>s~7O`SH_qCU)2e5iiq|4b(dYWxoqPZ4mWLxs=M5h
Al(df{zBSAPqgiU@sbgobPe{4<Xr2u<qh5n>q-Cc8;b#X`qHv9G`hk9*3^^q-^i@SIh1dXg@`|GjWnl>~twJ7t<%^%ozK6T3;2G-pvIvGqCcmjgq
^B8tly4<FNGJTT=V<>25n#Ui$B{v@@{Ie|<&R)^sGEAa-`M;<d_rY_@Ue@0#cDS)9H`%PuUos(u%D&(PF7Gx7TOW@%+qgXjODhY+F!mS#`aM3uu#
$`2t5^#&fKLag1*t}dX&#W-iEE{cTm#GOtfoX4tDiG-n3B%JEO)R+N=XRlMUz3A2jocRrbOW;)k3R}e@d439OW8@S>n7AU)>EEbwt{7*fG`P$5gF
E4UPcRBvFJ;bP-WIHNKgEB6Au}Q6zhbncIKF0AYA_>k?X<AZ*4J)@{u9$jrs`Nb%2mt*W+>Mapd@{uN2gxBVYG+LySJ_wzRMN5KaVyJEf9TH8EKL
Jclr36x>yHTw8zl4rdCYN&cw9J2<jre?abyfd=P48n*0+*o3NWVAzyt95p#4kX=LYZOe3?D>V?{BE_WHH!LBdUJ!_^9vQ<jgYx420t)E}yy_LU7k
M?Ji8=3g5A1___`|iuDtvlmco92iOjqVqpEEE#nqx%kE;nURR!%!Oi+0JBR?bT%}{cY%;HqnmMFDc$mNVn2P3N)e<FTN)ZwlKx}tDV_DQ|=~qX@`
=nnx?<Z_BQ`*+R&uV^yP7rYIWhJ<UN3X49%mOm(AQV`7Z~pcSrq)@(N(=u~h5#+TNodsLG*Bj1cq`<%zvbKA6^UiGL*B&R}GovR;pz&-Y9ugViij
1?kk`uB1HqQjeO0d%P9+d?@y7rS?VI$lZG$rh;`ua`SrEq9YbV82doV3M9p2@==Xr-|6wdh4%R`W5YG1J8^`chrgbNaUugs{!RYVsZ1R7U!Wc8=k
G50PEXYbIYy^X^07DcV$qj+C1uzwO<Ou58adA=4})1{#<JTA!PSJd&OwAIaRW06@z*Wr9c6G`W*Ss2AmL3kO<-13frwl0kb66sbY%h#nT$&8DSQ?
<jvK|ti<T3sjPJF>;^M1#u)+9QIiss}4Ek54ya+<}aYE=BFb{hn#@4WYy5>q0vk9D~9T0iOf9cLnmh-#l_ziN`>W(cvgRuxUw{EI->@!yF#aN5Z=
)qC>pIP>r#}lwAeAlS$pmFaz25uItw*`xeF4LNG=0e^fgJx0qtM=~q+8327xt7PSiW!>dMwR7-)yCORAqE(!dWIyNEyvqcyDh7yOW`Y5dd{+Vk_B
Bt71l=>Y(3J#mnl1nzxYjA&(#bbhoKqx!MJM#EX#|K^0AaDOD9RpA$p?4#94kh3)!(hndd4w`WY?Dv!3GgmGLvRO@A@g7nCx}Y*Wn|eF3wh0y;uS
SCytagIc|?^rD%3ZH`HTUR>7d2F-;uY<-x3^_;?1Ia<K)Rb51`@Ol2H7Vi61UR{i}g+R`j9JRDmEOYttC1+!c{C4Qhy}?`X1h4q5-}Sh@aYuJB)Q
<Djqgz<U8rE;5D@<eitIW)<j~Jgp!Ac%#myf!TnC;BSU(F*UyRT?6CmSZDgw{KLwDr-R4em!U|I#MohCog<FKb<$xO)yOJN@H?MK>PsH=dcl^Xa-
p<L~K_wPr_?k6?OZIvX&z=shErq3a*$*fG^l$ATY_)N6+7brhD*DEEC7uhpGx!Or4kx}Xn*JDbSw4IzN9XMZ$g2Y>8nZ-%B}n_>J1x|qcWf`2wS>
_R_<_K>dW40hi8&!X`)oM(3MiO=O#iQ<SuF<#gczHa9I3;43g1ci%?>K4;Ul}X&o2Pz-J#HC2wo67-|+m_jlBHCTcROJh2_-xx3Em$~ZPnNe2ca#
)03z5*7&5<yldxAfq(1?7$HA=JQ%W*^8oz}r&{%tXp51lV?owxtT!jVm^YL}eoqyF2t5p#Q2y0MwUd__4cl{8n!R6o5~r}J8<$2BMHFVPA2ZH*h$
KRSnz`Gus((R*8u*ks!Cd^3B*9j?TRy!}b8v|;Wm<g3xx7q*(!=RkbQ;bc;1YXA6U@D1bsN<RDbDV)VjjT@tR`MvUaLDFpYReABW_O-5(m!!{|Jw
eS>jpu@YJ$}gKhvLC9Ywggl2bwun)fkfpSHi$On$j;0KGAAB4-5ZtErXm~#n0&ZU;o+jho+AojE87)pQN7udlW2onVteU{>ZnE7^P{Sel#WTy*Xn
pP`ez3F7u(rs-N%J!4aZwAW@1VPnp%A$G@o@r&^YIipEbB<MKO#We+HM6$VBb>-d$fe<(HkgRXAX)js0@B&!p*X-}>q-({#D5~Op#%VQEd6~&D1=
fm>mBldN}r<R9RvTF*=+jhMaxC)0KlQ{9Sz}M0={mmFWbrY?9U!9X<CRarQ!9k3&bQJxk)-{D+%cFnp@|`KPX9Jg}T9!`0^7KQVyMjTn+`RnmkoL
(@(cH}gD=xRgCPdhg{0R0fwOASZDbFD<>v4PAhKdQ$@dc{OTZFV}veT>R+l*tsQcnQPJzi)2ULdC!VmTjjA0h;2kl1kxO3MkszV9Wi?_L^NB5(qR
r}0ep40&mmN+?^QzP8M)fumgXETi+jOexYs^szwPPgJ!Y*Y+7lhLcV7U6mO2m2}FQ`LqCWe`iSxad?}Uy8&l(H1HGE&oJvf1$OF9!7+fTs_mI$0;
Aw1G;)z4KZ*%OUnucA({L?cH13q7Q!laXd_jHBcID~Uc`Vqmx>ej5^`}Y6tPKHVUL>tZ<k_m@243!%Zl3s_I(I9IUtUo<nH%nePm0Ml+pc;+xO^S
c^6~}47b}_bN|UxwdE4Q?PCc=FTK)E~PFqR+Z>c-qRt<iwoG2Id^dOxteR3w>L$?Rt!-;YJlAp(|(|2;O*{@%M_u`c|Hgmu(6Y9{o);wbdZXS~E*
`wHyvT|W^y@+g^=UNWSR*&lWC(b|NJ2*e-Yy+wMM@N1YPrdn1wQksxZmq5;W$Gh8Db2b|=uuY2eY&mnwG~l6+vg2qWm5_4JAYq!?0r328epHdY2~
?{dR+Zb&x#|3uX>j#Zab*vV_fkj($IJXiRIRck2igL-GoklIjt^>ALMARq{oP@9>J%uH+kVSzsXxmm)xLN2c%5;uNQw$@#M3h&%^mNmd5j~6KnP0
ndjG_x0Gkk_)-iv^1s~p=%+GcVYCg}6Z80bbBLfKzTx1{*JUV0_~poYV@FrMum97Bq&a%HI`fSPPtptCfqZK`gMY$@Z^^00#WZc-USx=9B{(Ju%z
F_v&sC*&bK+Yn<{OgZzgglGWG|B=c;}Bykz3zF(i(%hAY!#SkRQE7_dnGJ24c4U2E%wF(6og0S?fX^q3Nt=h~$6QVJr*i+9&14bJx4VKlBR*j0~<
Fkn6aF#77I%wOR<;i{eZu750`ve^SL+0XH@yOrd@g>i6O1-p<5=31IXKxY<$hZumK<P{9G<js~~qz|$Xw&o{E0(^**{2_d_Qhi+6J5e2_B?7SC`O
$7|mJT5haf`$y$mz%*FW~1*zN}5Z~i}55J)V`TIf5Q_iy3vWrN6OK=oSyBHyMtgEFkS1C38NC#TMtHI+5gXJeP$FMi50Q4EfRjQOxRC}W<sNZ<(X
Gm-W>J)WvH?ww@tc7->5PL%3I5x+S9SM+T&{?F{GtLBA<5^esH&IFz9_<?K4&B{Ew!m6uJkcusF8Gs(y>1pC6&V4Ie$Igw4Yo6$@2qlDI0Kv!V+}
2?+@h(ibYV#^(A8NCQ!T*8=77Z%S|uS$0@Z>kQ4aZ;Z-55%g<>_AU~hyd;H)to}7Q>>%8&3^JL@>#r7WKD04*gLrh$l;-bsB|k_x%eBdtmQAY``U
pC&*G;qDv>2L9sr6x4n|lz$4uJQ&st{|8d`BJkh;`0G^lK>INQvQK1wkO^IY_=m$Vi)fqD$OGxAFyCasY*xtD|0FozB3GWpqs|R=kQ1E1WQe?;kW
F(7-Ciec!ShzGT*aiz&xG(RkUQ@lWkzqiL1-WE1x*<!@&<58<51LM%kj38LN)b>X2v#9A(rDz`__Cduq(2Pj*`{2PIcZ}8+6XR-N;>$l6|&Vv5UV
oij5J1JN;h<pgszDU713#{)nAt{RC8c&K9mV)zqZA&w3GW}Hs0lykucZ1URvU$r4)tPeOFYsK+%BofL{3f)0$iUqX*tn5=Rj@d%hx++y(*h&%F%?
VZX#3_b?K(*Y-Nx$h%~FER+HPLF1{Z;KT1!=;aJ>Nr=gvX>i08gO2PRjqoZV`#blWU-(jX)N);En-q>s_E+DA}F&J~>gs)TM-x0xeix*V*6tAXi7
3yZK_HpM@)p(SP)*9+%fR^K|L?)-F7i3cy!Sy$Lr2SDt8gSq}d8MA3vOIHRUHRTb?j*~Y1PZqlam)=9FEs9K7jv0C$Ksf#x!fceji?lxPYn{W7N*
|*e3r)S|NkxaWmrAhq-b-{wpnFRVZcQ~FxyjJEU)#5exwtTPN7i-3U~SzDAy%tA{kMAPM-;55lDQVAS7GFJau_4#;={-{5Gbex1|A4v<`f#+E(hJ
AeAJmz%6n=ad_x+rdL$hOFMO#z@6BwT%ndJOl9Kw7ZeWH|KVQl2X6t>X%9HK>mJ(&F&e*o7@Fs0+o26?Ml#fmC{3uO)tnJOhwtKFSPj7&O#iH8D8
1w>m7q`*GtIC5}+E5KkJWrHihjUxi+3zdQCYLMmYukKtp?L~i=1bZCw&=Ufoj!pmf4a7GhBEk^m7>N@I%UN!bU@R~6>I!B7G-baI$g;>+-JA*^3F
vK=V2fG@ygqgTw`-0_^+!^2s^KQ!D{BK@AiU4d<W-^;@HpX?ocS#9r)iXch_Ke9rLt8>`XaY57Y36L^)|3@eL8E!yO*Z+kRFa7$2++hPFSC+1+?|
s^bE7#U0v*7K*-?@1jw*Z{4XboMOlo!aE4s#3kFDwwSy8Ff(>$7h(^pZq#w@<pbFE77H^(te|qAu0)Koel%H7_#81~kv3t1cIHe7?D-reN}}Yga;
Ao|E<qcx?Xx3MWKu^{{gd&T&!U%}tT=ej8`{(m?7KY8B1yPQG3&+VmD-3|2SOH^JZQ$=N1x-CrO>q&`73nEwfyXgo473<eQ*E3JQk}mabEs^hB_o
Y+(M;s5F@@+A{}YJYX_9x50&RUG+qzKzB?OO(^taz5NKn#c~vhR#v4kki5>-)g@ZlowEo;H@232JGRLDZzSb8D=$|(hXsW-^qce@;`jOYTK~C_$U
SFrDfLHZ$dV-v$_46VMj#NpG$(ZZ^wt8f}VN3#a85?F7e}iWqV0a!qeO2`ThxY6g%J>$p-^(r~L=`Kk_+LWG3bB7bwO9+!S5p3m$lWYIGAFm$O3E
_k%)KqL6vpnSV0qFNR9(tJkbA|2Ijr$Bl$<41J=e)v8Tv0-#7Q!Vo{E^+@LNE)7pO+2p*M`k{UdnJ6U*jN$QNi6Rb!^8-bB6j>ZfrahjU;qI*OVj
o?oeWA0f+gKd_i!l4|W)umSb*Ak#6668vFW^R-#p5g6Y3I~_j)>DV92-5#<GSx$p<r!)yv^CMz^w$ulbX%-B^eo<~MvviwI&tEs}*)XkWvATYyam
-9j!2*k<$FR&R#*Apm^1^oAiKVQ6iq7XM;&9hO6Zn?qo(y+)GW1+xbm}D~%o)skm8IiPR(DEa*fc^&?tnqG$}}VbY~;-q^-Gr?S@LmSCM=u&LYI=
ENik#tp)lxp)wK2{R{Mtf+$W2k4#Mi$YhPV-MLq&wXCZo`9%ICtQ}}A;rw3I?)NoW#b;p5)^DunYO!WH;g~)iYkD}id&aJ`qML1asC3Nx`Vk0zXL
p@LkC8`ihV^6?5P!C-M8Kf=HqzA&xL9of$Mo*^W_)69B8i;xo?qoBT6~MG9sf-00<8U&>;u8=n3~+I=5dALF|AOI-C>ev?|2{eY8_p*gJ)MG-zu-
bCiK$0Od3J-@9NvSd8=!GJ)qo3F%ZNbt?NMGpV!}tFuU5$Z92GwpcsvJ-9EEi6EMKVE$o-poFaU6T4Nskk6?qUMendqT#Pb7CiYA1$eTSx=KLV4c
FO^G%7RQz@9R#XUNS*2kikW5PbdNLB4&lTB%SJ<s+mE;f9sR_tcZSrnd2Rb)vdR65js846{&S(YhgkFvCO4K^Ijz&9Fp_K>KS0YFU`T_0UceV?ge
%3o#jN4=KXus~;;^9diUEZis#|7CgWnpZt95;M$aZMWrj(hbxcfeJmqP9Sj@<C35`UeH+W*4*R~bKlYs2Gj%w5)~64t1%7$A3!=A5Cy#StilGuMt
>BnpdEp}C*5t;PmJW_15MJP3j0vj*AiKw2KuscUHXAiC}nMV|s(8w6F;ugbBb!kgj$)7&iO{Q2Ybz^!!QEn#FBs)t`GM-#FA%*^Re|6_6TG|D)H%
(&r(DaY0;yhpa3`F2HHIiG#5{~MCKNe)?NIH*zODKxYPmwK^igy-$*&uVZ!1qOqA<Z)*xrMoCi53{ITdfR8w^z!M3x98~G4Q)ri76Pr+Da*A(^Km
?ZkMv@=7^p*LQS+zDZ6l?>oF@oHxEw@OrjtUBllp}_GfgQ3P5c|}Kk1%ts=<*Zt6QRAJDvq0Yni%*t%%6tr<OZYkGvavBf%3*c(jrxW+L=1$a}t!
Y=poqnwxjP(!N$dIG{M*ocz9EnO$TGV`0u50B6hIQ%!wdqmHF!PD%~VOk$rX`<qG$Q><%q$<8$stB1JgCMkBlAFu8^A?$x*VAeW_4pjX|x%>_lSf
RHH<mx2Qsgn@T-V+q}xjY1HyNbqDbm1GZZ_1RkKqz+#Wj#t_*^Z=THdnaD7UpAT)t`&%gaOnFXgNZNdYfGyf^o*;4)k-Ax%3DKTVuq*%xRt&x>IS
OpPsy=KI%wHPB8y``(!RFpS&A#)Q{;|gA?sP{RNWUNZq?$c{cfIss1t!7HYMX-hA6-^{~W&_%{DwQUMP7WRdpK4dIu9A!dBek%tsN9$r#xxXPa=y
%^UAz2f+Lx;Dud26e}=HN;J@dg>)&#0}z^^U$T7l%?n?^mwb3Hi!9FgX)U}3OOm_`FB!qFT-IYs&#-Ezeszdh^U>x?+?CP10OH4z9|?K-XNUvA!_
~7^vrx#xLED-g;aisg+`E=Yfce7aUA6fIy?kbl{B@zRkSR5mv!$o99+L;%o!$KqE&GNH1z>AyCWM$b+Zjm<U*-?Kqf79!iKCl3;Y*rTgPDXf59v{
gjwJFQY_pe`f%;f&1X3FndaJgAXlDoy_uAxJXmM_B@!)K7S}AWOd}<zP1N}Nb47Vq)mRMqRu6<Ag@RKcU9p#^u*^3x@&4@mL9&ioE(YC#RP-|n+n
Isya?AT?nB<xP>wF`dkj>h07tC;3toW9~+AWE!2Op7Prz06W{AB*kPpk_b^K(1rinVPH+z~H8J@T4(<$H>HR|wJrA#YHqGszE9A!X|1&M&kHdns_
Q99l1O&mM=3*8|?!+$E2eKq$ANK4+*dt~9F-hEh3K>ktpwae+zKhs&ORDSG)sbybJzEGAajtJ2#+$45b#-(qmC=7cTl44r(y71six8p|iqBLtM(K
}dWI>3ocUkyla8wRPBvu5<r=x@+<Ya@pxLcK7}Ohi`CJo}HdYOI>-{ngvz=Av2dqtZvAqr3F{m>h@!p-E)Rz;L$jljhZMSf2TpPpnjsWR!B^MfqN
*d^22ERqfy~ymrG<DVx^@1iyE#%3bj*`y2-k8hi&T*rX5|hB+!LlctaSrdMp;X8eaMhLrsvfmnZ@DcvJ%P{y5twX!8DkJKJ#gQ|;~fXn9xj;tH70
0>qx;^{e9w!j-Y(7cqDZ`FnDV-Hx^+kkdYs`;XIx@(f8lZNWIvvcxZii=W{^FJrefaQ6}@<DP_Sd+mgdCcMB-tfazB!bFBBjW_d@>_EuhER1i*oi
~-X0%39<*&96@)g_LCLEOhvnmfqEsTgN)&X-IFqCp<prG6K(sS2bG*DNe=eY)tJ?fMXVR7{r#witv|GNtGoTa@sQZ8#@azDTH>$-I)GJ^PcoX|8c
Z4WHwaFR(jkg>};muDOnat>>34;Wu^fT9fLzQ%-DBx()10r&{+OAxhS0Z=IU_7WCU1<o&!lkiS3I%=W^RO%7+V_qxfnLg6Y#t;p|V!-hAfO>hFt+
oeaWcDJjV60gB%$eX0N&y+hAsDZ!1>c*_e8y-K|`OK&211pdGKbpQfu8ON$`?uDfnKP%r;cx&^0kMOK#uf!Tw!|8f5KS~{5)u<%jT#e^o8(Onz4s
=)_g)0476b*Q_a+F~1+k!jAm1ME{r(Usb7po~Ydz01d#|-$(i^vUKo4|#0R%@7QLVRR`a54d*iG4Nek4d5IC-BP9*y3CN$Y3b_hXtNd9n0DD;PTG
GM0|NoA?e3@0s?{c<oMad^?jl?y`a}DJF_XQ*<70=-q{>O|za3;Mpin-jGAbwIPgtxvBa7CC=$Q2T+VX!Us?)lgBC~$wl-tw}RnphrZl(r%I5~@0
ZV2m`l|}u&|-&MGyUWj*1!OIv4OG!rFlS1gC<0L8c4{1or|ZxZdkjLTMHiW>BWfkEUy+$z!HNV<Si}oZ9g!k~K^E798VP@$fNm!Z5**LIk%8P_%x
m=6+r|;KmtdZ&x2G6p{J_I?;xZ_XrfFS5RDf7_M#M9D@O$HUO8i5yrM)XFbBRqjW|vc_W`nBr%^!Y}Z=_uhM&~yQC=}jO|jv_~kY7pUHo<n|txM`
VCT-e#SJc8f16WcBsP9z&!>u9^8~nOEg#;9L$A7MF_R_YS69!2*OhsKJ^@lWi;Jez&L)5N%$FgM*whknP6I{RQ4C4$y-elW-RlZy*(+14uJIvv+P
I^zy2J`EJR^H;`4h1Z5E2&8c1I)U><sbDBS_1Ub`g8O?1f0iik;Q6ynog;7%q;JDXW(G1s~<0^&rG^!0J<aAo;~ec(1->|6nos_&QFye;Jlt$_<_
CK6YETKv~sz-OF;18|8ul~c{^_8V#jEo(&&KGJS)h9&VsC{`Vs*42VKMT_;KPngEY;Z_%s_EzAI2^VJN!0N3H8~7{zOe=)Mq48t}nvRNRXPM8+)=
|F6BD)(tGQ8oAT6eEgtFl>P@hFjE`3G{hbQVj05nb8BB^m1l#-Vx4LM<E3<%6-zHn&}xj~s!!Nap6)u;w>3m?xIp%~O(G6+-HLROBTA+}sC&YcXr
F$XNiu=R{Kbg=Er!-CM*hzvv{q<I4i`Av>7;)NFoJ7+V1CtM%MvCLR;SqGFo%?K))aW@|n-RptbM`QrsMWB)ek3l&m4=veyuphdkO5ZASmv{<6<;
)kSXj^X_xW^Y#@z@0YGt5^i3oGkAF@{?ZF$lv~~f{}ixg{)beKV$Mh*dBW8xC+L;f3L?a-`NqV^#;agG0FKE?#^Z+)@VikyjQh*xpxchwO<U)l4b
cp%(0|2R4ecYWoI8)=6`2W`?m@o2Eo4k`>@P+1ojRm<8mjR0dR2xQPoUsms@HFs$#(SX*wRr6|&yvlZP|pnMtU8P{Ue|`T-xYhLnl4FFru&%OFa>
`Yr+{aK_JQgYN{>0m^e{-^Z<!<F*_`-{F*l4K&`^wBa{iIozzWEMA2kZFIsSTH$1ziPohW;hkw1{j~M^0eJD1Ud0g#dq1h*QjPE;de!+?ejvGPOU
JM+f?gCUtctp7sECaaquSl*Pd=F-tZu199>TUll~jf9^c#NUBBaP~EXA~NVq`1TkKLeNveqzw;)l;?=<^i8dpSPauCyrtc<f4~i6_L*4nn{$e7Br
ymtt}yOmA^R{+cToMEpduQxL*svH??YHq!4N2ieR0qQY=c#&1x+SV9c4zGP#*B+iyw%al5a60`nr*wOL>WnPzvfy-UW743lO83fVO#ZbNw+)hEuG
HLrglvS-3jnsp5Kn*S?fu`TLIzB>|oeSuf+l658_!}HwH2ro8$WlB2JQi^o!9>?>4D_4|P(|(pqDjd&*sVXusT?#)zL9q8>-bHe`JHwkX}Wx42#9
)qA+~-1O$^_+Rpf6x+xgh;I0?oCfuyY(jA9n-&D;qs8k{{LZw?yy|7dc{oJ?841vL_{A$nE7g3HfR4|9#~SRfUqYWH@sp4X7ry#%H_iHI71;M0@Q
+-DrNPwX-c_eJTQFSKrcWRSN|r&MBYA4NXs%SIiK>1NiJYX%R?%XQ6ajAa9p0Di^DNA7{{L^O8W$dB8>3$)f!Z<ux)T+A`)2OK}k`yJ3s8AQHIOW
iLBj@FRb?)%JMet?0z-sGRkhz&a4^~Ah30Htrgl62k!jj~dds(#YRj-WyR;XOKd?wct|KEBVr3;FOUP>a;lYkvkRlA{!Y-`9QjVearL>P6q|wbzp
O8e*-+Y?pr6_Sz6?zT$i-Y)34G{2JizwE|qwm3e%@g=C=4#YVLBI<5UK6m(*zQ9o=1E1SRcIxf+vNHcl=PS?_9xuk3x+jUYeS$K8R)*vj;P)Dn;A
mYArqMn`7;vvu}!-IDjBlnwNRpyI&jeIv#wp^_w7<8Oy^V4h5GMpzdCyc_*9JIFwqpsV;a@2z{DQKY`X!++oi=@zAB4m<T9?cUg6Bek){;q;n>Ok
cBQDHUgMDPrq7zw2U57DaBMBE~iHm&2`Dp(ci5SGfj)~aA?KaFGhql}RD9%n;dpqog2LR(ltR}q(d>Q{bZ71tzI@s-a>iri5b9gb-C8EnW~W*Dde
V>~-4CeB;*f>|*QQ*dLwIO2@VW2+h!WAg9@Vld=`8m^JVuuv(g@CLO`R_-X5hquDKzSl(5vSP05MxE@fdaoRXg_{(zulmDf58~0Z=FB2bQ@F2b<f
CQiHCrv*SUWThH#D6zu#?Jb&ggc3zP92jV-N!0-q~EpJh=+|WvafXyg_uu4#YXmfa!WV?pu|QgoUiY8KxI>$b&To*B3zG2g@D}!?MXa>t1hHX342
WpaW2r4kjZK^jgPEe6Mh{6Y5)G#cUEF<F2jH&5|o0KE)+D>po51VS3?1h}9qwpU)f6H+lWv0i4j}vUcj+4<j{@D~DKa*%d?TtuDB(GZVy9TJ!xBI
(C1r_u(|l7R;%Y$yF`1ITgZ!Q{g{m8J-|6pG^`riJa_krN<QPD^&19fneNXhviuNowCRpj2zz5P*+O%$tBZ$ZF`qRtDP9~B043XS@eCN7Wg68udn
+~p|mrjrZs{VujI;Dg}i9KI8sCDZ8d<QpjUmS4O(YvyRT#dc==mTfg8EfHnfm^muGQ)`f8VSrFV8HU(xXNY!@}SBP!xYodX9}QGR3(mW3<u$ve=Q
(pJWOe5mY$`SwEQVrV<HzH5(Q5PVNC_bNbcBiObx4brir<lCP41|2z6l4jcCb9nfNJW6<;!~2fEfX6uH0y?g9pF^^~d|X)l@TMA;WW>>D77KCg3J
u}RJ0C_R4-TaP+s;Za>vxU8qkPBrY~r`-F&osQVsYLzrS?+|vDZ&(fgUI>C_-`L-dRnhXlU&UYEdp=QYjauE(2Ska?etxla*8?5w7V6Y2$IzM3Xt
qKk7H_)oP>8b6HqLZ+wgf=`--9Y-{o+>Cj<C8x6H#XRtj0j#Zi(PTB(#yvV>|k+Rc_zjI`6T@Yh%-3lWTKzbYGz8^r$I>t5==7d^lxo(uk592R3T
I%)F4BP%Q!)*YhMSdurEC9*70uUvv?Zk`@(0uR@iQB_vo*;1&(QN~McoA{fD{Xc|sl6L@wTcW_d2u0k(^RW87$8E8EByyk2a&5fi9Tz2rvPNr#Z3
G68i|Q$GE@U1%2DQa9wMPX%CpRgFNNc{4eBq?sUV&*wM&{aN-n{y0nqdP-ZbGEE*d*)+_V39oW}HMCvJCbI$&lnSsw6>ipn80i!y}Kg<9p?6jxo5
&0DMIzAFXp=ws<OYL4YF|Bk-2^cx-D3ACt@u>Hb5T<(en=jj9_lou6v6TDUi(!O0xsEW~WrqAyggO9U6kiXTF$Lon-oWM>k^<Z=J;ra7pO!@JPFg
@-x^@0D=e`52IUfiCizPsZd;_G@4KUu8idP>jBh_VLd>h2@N>l%=tMT#3A@!emjhtVL}e1#f|%?cH~61F_#y1<F-lRCjEWJl>G5cO{t-#((&BUBE
&2kc`<)GAX@9C$&mY&Aa6dL7m3bAi9A)Oub{f7MK_AYiTviyYwOYhG*cGZhR*|NnR4K~L$ID&5_!n^wNqc^hmj4V?6JT6=K-Uwr@r;eeM@fK(cDw
ZCgj#nVe0Lh*nzh33~mfbkMdJ3}q!U_AIL3`JAF@n!!^e?V~}MTke~6d=NH(oRrSYgH}b-T&nh7pV8Iq)bNbn;Z-7P6mi?F4c&dZ{@t2l#Bt}5Q$
noTWOr45k2`A72c)F=A{mOqP|sH0}^XsFRT`4cZ2lJx)aSZ-c_XjR{KQg2Rc;Opy#wRwts587L--OJ$MXLSBTETT_f1IPWt#2ZFReV0?+DL6?W1{
=q!Z$3q*y!Vijo=tE4`n9C^G9<76g{sMds7z6>jteGsCHwMBqIDahQ{QzRZ{-24HrtdhUo!TH1qY3|}YAHdOH`0-uD*AQQQ%9byaji}HdR9Ei45o
39MPmwrhDc<}Gtm{E^rw`zPLN0v9&yX~ttTYe`U>rp5$EUsdX~vsh<V`~43aAEy;1rZz+0G^eg2qh|7H^gZ?=qwhSG-b&LtPO_sj0OvB<Fikl$b4
Bs_ArsP5cClHp@MZ%P+5zM-GBnxEp}=f4OM!%6OT~L1u7Ik9~duFK_4kQUG7O0CwyUXU&0%RWLk`q+<tpenNS9J65a`eoL>B(rZNb^yC>|6_SY^+
6jm8@+x$t{jd8kddC4jwhR0WrEh-0i$1`-{FGEIlf72qZaR$~$C=TeW{m!#X!L{>@Yu-3@Vu8u@5W!4yA*8dL9@FL$U_Cv5u=|aO(-h~q}}$f2Ge
E+a=&Mz#hl{_ws<opd?LTTRL}i5b7hqxVi3|HF%V=yyQURw#v397+8Fsu<?b*yAU6NSDDm7lnap06f+MtZzA3=8?+|6r;jU~~FJDETjU%-0fEOpY
@>TS=K(CR~Ygjt1nP2rl0wq0kb`)c~<RLpBLt-ls+DIJVr3l@5j82^zZMH8I=TT!W%7a2WurulSnmEX6!REg_ZGo}9te4Q49{ov5`zaVl-GAl9W3
az$DF*G*OFWDdJLFw<*h`JVkltrs@Gdc(-05_l<*$^raD6H5GRgg3vzcM3$qBvfmEQbI`sOD(Xw=YzA(t18!83fj0}~F*JMHjP46me(IpA~xs2#L
0n$#|YnQs$DX&SXz#Y^QAYF+3hQqq?6f~N?_z<}OFh1A4UNC$k7cx+UL>^$MVQAACanxhKoq^bDOohqQV_zXgH6~g2oHEI>o`MqY=84cuiHZqe+Q
a!|B)H}pcE$sV<c%K4Q48U8;c0(NAC*|~M;>CSX&w#L7|JHeQTZBHF$@Rwo9s8M4fNE{VVKIBb8YHEYWX+&RzhoZ1TBugNfw(t-e3F%@x^Q)RCxa
O&943?@dTEpHbL^8!qS2fP@M1pLu7#Xuz(uZt!L3m80GVI|vH-d^qjMCHgkQ1FN)#uSTz{uyK53{O`RTHxDt51DEhDknINg1P+}59`NF=-}?+|tu
M!Rw5Z>@3Woj@RC>x@FL;#zNYW$*Ik{cFwhmu?SuMs9=k1fsPEBZ}FK{?Wi?s$;`CzB7$*Hs{2b)=I+CaqCSrh&0nk%|g;9VXtf_u5+2(^~5EEz>
QUG8!xuAkR<RHm2s5E{UW~pg*@<cblVK+7XXuYp~o&h^9VejhG8<iu$Ub(lKf(E^Jn5&4CHP$f^#UaDPQvA{sc1e2o&3(ETa#JY7^wn5!KreQ5+@
mnU%nM4xz<^dXUtukv@C_;)0pr_J^$Flyd5bWt&n`1RAl^6t~=oMXWC@D%~nc+9oM_1(pNb$?z6Y?<h(;PUyToYcaH8L*I`Uwa-9p>@{$ybMW5Bk
fjv0EoOaI@L?3NE*(|GetfK}9~4uJJaE0G<8177q<H=TDNz?W9>nZ9q<<H@C<Mkm4WRdPROyI<&PWD?_1(03JkX)5mY~q98iRd#zi6bXs9_wGJUm
HiS@bm(S%-imArtoI>dbCftO&HHQ}pg0?Dbhbt#=SuhbW@sK7H?<nP3-A_?}J1&*tooVu*D%XkR-(s%>$4YbSI=y^4?sSAq}cW6oxAk^{k^&(Y<S
JTO<Pf;WdP(?SUrzoPPfIt-kU^%PRomkgq}3W@VQk!AE^^6r+H9a}7^`X6XE5T&l?gxZ1Sze|FDq~tPQdN2*t>VIZa6IfCHQF$??cMv6P#4dwVos
>POSjC0)#|Jk+EsX~ZTr-2LS)}bgVAuiq^<X&mN?YEuTJa(bj+VWnqej)2lfI}Ev1f<e?J^vDx`oNl0=*!AG1VrNa8F$mR_<3khKh|Od!hKLk)&J
D{x6EaDslneG+(RP@@yp!H$GIK8YXAE7s=Cqv2scU-iOi3TBHJ(AUGZAgd!VFN!K+zsWQ^)61J}uI>L$eHXyHlRW^IjpM$?qVZ=3Izt=T9du^8d;
UA}~cyjYYb+0mk{t9GdP@T3TQg|(-qhf^0d%@@57xv&MeD%r=k~G+e5MTnXps3mg#4q=AlYxXhxB=|5nauMpfEqD-;|WM&_pR}yUXj*B4f!avR{`
<$B$#kgmUxTBpkLuis0gwS;FUupKMBD5eJW%{6_U69h*wh(UPS@iyU)U;4n{DTN+Uum<$8J42<mDX=sF8;9}_7354sDL5PpXU7f#;#-_=5L?%Q!C
4ArvGuo*kMkh6{uvhENncQXB}rLE5hM6QIa>i~VD5~y-R^w1}@YoRg|q4gm$j)g3#E+M2mli&jes>C4dVSQW3z<on#)q|LGSjEG@Cy?<mCQ_~0;t
J;1=82*?W_&Yb#1rEY0F_81!&bC9jK^2kk!d~7-hB=bz7d_ifTj)5+d-{i4^D2zs%FXx|K=UU&~sYWyp#+64x+3<h^$v?06cZz&JOB?GP?t2591K
B?SRiN1@NdsXq2J74rw1n&c2xAs**rjo(%H-6Id|_^1vFj2;2i6pQG0{%;F(72-IF^lZVzcvMqwnK`@L;X4c$CC<p`btG}TjiQwgR@MsPbd>(yf;
k|WGcLmUT55(*tck>D4%!YOr-R7g$2GYJwD2K`<C@|wNT+v`-kHed3%CSjGf3?Jaz-tMcKaJ$bMGZvVZl*H(j9J?P@y!ds_vkT26@Yi=$a_z*&Dp
?oY|`~Fz}1!O<rhu4=bD(h9G~jLg+H0rX;P<BkarG)!gK$Ip~G{i@-d{G?zSw!9kJ;y!rlE4aD+{rfssLU8l!-1T#or?@E930A+`(1txsjKOC^y5
WQ*UwT4}2xuo1X|UC<Xp_<_yDK?fa^5GX}y|1UQg0@Chcu*kU}N7ZI1FowQ-WD*vTi`$^`AqUm|Y7m^O4o~U<LJJT}iitRI8K}}(@XX^V-(g`&18
!SE%V+TBIuBk}Y^S#vo^FP?DF#NLAqbngtzU6)a|ob_&R%U0i!?|;e+`n-4SakuYvEP`FqjPJQpSMo7f@-4zDnZqN`ifU9N6CG7<VZM3nKQPz|~t
q@j-QX>;zD}M%c8<hh0PzYM2#9Fz`%_Z><@4y9^%v49z~2kZyn*Z#W2E2|?7w5~lzujtKR9KgBk8!h6`EMGSSVH|NDAHwd}r2F%qhkVgSN@)S<0K
<q(zW{eZc9up=<kIh>sxgACox<5#w>j66rBwh2=CTB@HmMA9LS&Qq|gj{W*hD!-V_b+VIMV6E(NmDdPuj-J;AHZuWv})Xe9d2OYK_T)g3+bi%qTM
5#Nz)XN&1|ebwB8UgSxV9{!7#7BX99G&ZVA)0pS`$R61aO?%9r9|4}<}K!cFeLL6rz<=8LY2;Q3crQ4AV38%S~*O5>VfYmcd<sR$wYJ`fKj>2+f8
kqtunDhN5sRSzO$9AwfPk)-cuhgK2lYfPsprj>%!{Tb{IFv1tqlcju+8VLK+-t5Kew>Y+ElgLGl7j~fDSVvwOqjwWXUIw9MPA3ELPiP|=2(+Dp(L
+p?9(bIB@^BH1y8x3mBF1uUhz%jounnJQA->dxF-qL5>4c2Z;C1_)yyK>HuV*J{%GiKr5Y-$Z4;CvPI>TNEO(^+V{3r@!!)lO)eCZlewNJz5pWRn
X$gnB+l>yuP73K}GkeeWdQ7?qpQ>=Re0q0fNHG{u@o|K%y{3D8<=iKi5AuNU_GuUdt+Az?lg%4jMG&_MPTZ8RUfh2qq6tPQot1L+UM(#y0$fLj1Y
+ESt_kz8{2O;?fF7^aEXh9gS8M#y^{LJ1lW9Zi98uhU+oj~ehjmqsT9d2dD2<&}j0o6uaq9MsmM0xBQwrRbVjX^iutpc17ivKUbyhea$b0Dl$L`t
dg-;$$4FppkJi2N6XOoyro76P7A5NM!t{2HKwhAjl4aITLb-nvS7)d+W>wU$w9w18-RjMXAFC&2DQD7=g?91Y<AGjuFrW2ea`f3SS(!{FO?5ey_q
Af=Rr)StnYDuCOo;6W}6cd27f9fPJh(BDCYcOr}BMf7=U?-L%bZ-x>Tfk0aVlWzbiyn;{!x0Hd&J>u9;ET7V*Uf+%rIU11a%EOZb#94%mbWS7287
TCkKKU02`Lp-s5DAd}8=q6lgTo%Er4igY5ixZ=rqKI7sbl!Yq?wjCN(jE=FwTdt7tFCI9{7qyjQ!_uzk`CAFR<k^$b=?FH~|0TGFp~x$NUI@n@NZ
xJao<=H48a+>aNX3SQSSfJrnIB0Gk*HTMN}5)baP>rGJ>5iy-kXfdjsS08eWeD5cG4j%V1>O(c$vN&wZX#f>7k`GNx0B;dngAPtM5<}#455BYmxU
>R%!Br}j@BK{S(Z>IvB#GGTCPl}4Qqz`VAgTj(>$0W#FdJ&(wBPsX<YM&#PMKRcQnaT<~s^%6*Mk2s!xPpQ7Pr?5)NXw_QF~UKcP+Ou7;b}aBLd5
K72Z&lCREB{^wE$r<cr*Zzs)L<}`1mK{W7cP6<LgNiwfaayi2afDtj5PO$)jQXx>ybE0z_cF5z^+vLl-3WO2)yK;RLgKo=w23h$lmzzpqr?a~xmW
ARiSiI}+B#pidf)x6NS6k5ZE7fI|c-0(o#O2IkFHu+IVt!i25*6Q?Ng%u68r<tX;3w-YeVTfpWF$vg}%wXrlFNXtAB62{UzLEbYU`!+I)V8t>ib?
c5Fj``>@dAmt&FtV4L3AR(Y3QWrpwU|+I)NVOUiWsTbe=(D@pRF{LB+NPS+6&0L&B|zd`2N`%3B{~8VscN1_qo7W<@6JB!wp!!`4DiL7tRB)&ZO#
iE}zsaKJK>`?Uj%o$;mva`e?GHOmTvonAk>cmI5=JO5}x~TRjY-5jhM=&_=u#3e39$7_otL+kw=n1gx?&NMi}|78s;Ya?i;;V##Uh5Q7SET?;~Ol
vmn7*)+JUf^>6yr^9z%6{+B^6Q0OY$0jpK{+a1G$>wPaRd)FZ)1PxW$UnmRnnM2xlB&!5>7RUfl=Pnfr)6Z!4BHP%>t>yZyad9wH?)ffCY1`cH`6
3ubIxV;0MuE%KVzU#9}0elfR%il6L<EdHGzjWfV-6reBpmi(}0R@6y5A7l<UBlJ&>Up{Kahcv_Rfm=Alq#D(4!YzrM7&iaC9CFA9ls(eFT(SPADT
kHqvJ`H(QG8XrD_a|yF>Xrc77J^A%M$l^TUkMu+QR4x4e#6&!(em;7=<bAQ~r&MPMiH$-rJpRIikFV(m*)b$I7U9ViBtA<?aUqKd)dX&K@=$Z1Wh
>IC+h3t^EQkkpeKsK!V8{vzD4fSk2cISH>yDRQA=v4IjKk*`6i8VqPhK@p((@1?_8d|PkkAcq=@9mR!oT<`4PHbMcp1e)Njyc~1Yp`9fbKw?7$g6
NywA8FKt(0{^AU=Ew#e3N!vIxq&Oc#c2K9eA#<~LW6RI>U#o(2A{}B*sED%fe%B`Eg_I)bJbY~W)?8G`7%75tC)=QPQDg7Bkc)1V?W$@$+?4dEo@
2oVBfwWa12LBNbZ3&sQfcuBw$`4Rj0YZX3RMUIMY=ElIaQrnP#oM4h2k@Gb%ik+W?BXrne2b~)fNBDVc4kH)o#_rEoLB=c)4|~oj(h_FA2N@rL=I
byK6;=sgXra~3ny_(2UCxaq1F-D<RO%2{0rqK7;J=-y96;?z81^c5liQi2Vb%cv|sN3YQ)kAbZ;)3aS*+JWnZgH+QW&d`={VOz;J(P1Ra)!f6cj3
?pr-bVCo*VTN?7M7fQpf(m_iE##4j!`&ClDa7+0L3^ixcDuEsPR&sx(QSC>j&*#D5GOgIzLY_(04Di!uUH^lf3b9)uQYtS=@*zy>QOy&QwAo8DJw
fO4QjJtC{>?J(QV*!x&XoJ!$0c_2rloEbMI;e%>IUpp>O_c`$T@QVbrub47<%#TIiegh8d~_2XFy(Of%qP^aY~gHal^#4S+>IVB^bWdZic2)(DxY
NMiU3w2e>hRf(=Q?M1RTL*es56Ao85sxb2#ihV2c+_;wk@hY-=^GY;NSR0>>;9+a?Nq>4aAU3@3JqVRRo7f3G^T|p~_Z~}G72#=NUbQ2k@An@!f9
4tb9>LZKPbi^m4EM$Jl-djsNJ_2uQ%a=U>T4EUpI3#;>8YhZ4xcWi_6zQW^LhBX!B&v)ad=HMxU~oEg&&N(%7Tl@$$)n`;C5^x|AVcy8aMOu{#LF
B$-6GT_heSE{>+qFXGK&D7G`NEDPA?B0e@F|Y<Xs5xS9LJ<4;W4dA{;LfKLJ9iT;BDy!or6lc4Z-G2IylL%QVyICTZNy`|Fat)%<hAZLd90YTqPg
F0_KUT8-3D9T*Zrn5oT>peCY#jCbl-reY;=H0Ce1^Ly^kWFFlm%wU!Xg$nGW#-g%EoZ%Zk_@v`1G8tRJ)0!cDA&jU-gcm8PzP3f0tH(St5+xt!Gb
3>Cy-5&FR8z>_3Tan?=i&KgMX5I9tR_^T<)22A&z&y-sqLjP!k>e7375MKs2ve^C0wonw#$^GQjC;|NbpZmCl%~{@fDPbxSlyAFA4b0dK4w4A#1&
Xw0?}Q7RW1(G)wEe00GK>!rR6qdn44Yfcn4S-5VN@C`x*UQ*qG-SWph+c`k?fQt14WymCdb2i99n^7_8$>qp;+Y#kW2<bCW*BC(qwyD#6Pqx_A?V
I~A!1ZZ1A>^wm1Y(NI(V57%2!~j13N))9ld3+ys*Y1Om1?Xu<<IR57<1*sdJp$=pkid^gJC#Ir1~BvvDV;*T%$wj{8WiuZLcg_eMGda;Y(xN&Jib
cy+G>fCw(#CoWS|3B8%^S@FB;v1w+Dc2(~<<cal3nU;EB4%_&V}@GgEsKGYQ1lQKl@ByqG3QY{xwjdK#{jhg$yyB_>k$FLYF&?w*)|*>fR=VM-Q}
EE7@3zrtz?TOS9^wE)n)x_zHNFZK%oHc%>hOxf)Yym|$udkduY5n$EFP~t0r^!=E60)|`w13m*gF$x=C+Y<>keF@LQ5h}J*LV`}&j8Jt8BWnKlTn
HTuRw3WmEjcjxJ&eV&@|sv6u4xPx@G~T2pip~GI5CAdiutnjmSf!n`&NSE2;$&>;O#%8eknXjBM?rxW^4uGn@ysZ>R2}fjQ<0KD;bCmO7vX|abKY
q)!=rHtYualOK!aY_Vp(i*hQcx0Lhg-%+ME5cSuBOD_#gfp`aOgxdoDFgs$AfCnUmwW-r2(Z4n$o6rhBR)4D;=Im^O#fQ1WStdFpfo1kEwtXVF)v
q1jhbIaj5=xxrYQ>dYHMB-aPmaTzalwmZLpfqNoWeJ7qE5!hJBN)-;6y&4DY~%*gIS5>J7)qU8;6QK$4Zuq9UWC@)F~SbXkV=sBo*|R@h_ObBTft
!E9Z8v-4MB=s<%=L{L=CPl1M5->688!CQ}rOI^YjLQ<Y0=7N=&B+ARMUU_YFq)0bh9wkF`xm;5CmWi6|MLhSp~wCXB#?#e`CujKk8lxnExo0gR%9
E6i`O3qtU>Fj>zs$@vI*TcGk!Zg>GWcp`M&M4=uXMz|8;pp>>h&{c!C&69pTQpbYJrzixyNDK6%toyY+V8$XS8)SgS)p}d10$Zqp+Qix0GMF$0@F
W5;>N4_)NqF?`zsv=yf08K0>|M=XD*!fpoqD2|+G!bj8;h#U_)OXh0WL3W#in-*gv?``kBCF;S&|cs(&Fpf*ROd}|BPWCF6Igh$)&A$-IZ001v4i
m)G+5Ds4SsjA5fK#83#cq(=k&xxQFCk1U_ZXkCB0t|IQG3rXplfqC)wI>s;X^BNDC7KPf>g`=>~X8W9o)f$5K9z(17{-8%pN1gqdN#K6yapI~A|j
gwHn28yLfF$RTjBP7gar=kE%@5xWobztA^5tq5~RzcJ*>YgL>&JKiAsG6ygXs6O4`2%K{3JU85yt|f_gDxr3B2Sw^+O$sEUk+AbRIB)pgHT`z>KC
&mFA(jEP^c3H`CTBCP{Z&KB{w?pv>^Dp-2n#Yzc2e|8!x1r3g^zuMh_ZvOX|q^$YGF7E;%tw326ICCh2ErG-K*%<1cFRW8}ouTS(FYsl*;RC)7N|
j)U|LBx*hXj5~2Di^{ZQAXD1J&lI1Uh#wq1k=+9%aTb;Rm`mAbN+7_v8KxbQsOsQc#3c|`Hr^kwm1ZuKP<i(QpC2MVTM^B{;41Z0NA~nMjVOJzU$
%1f$~rjR`jD#7pRja+y0!dl22UK9$?UoFlR8+|j{?R2Er*j1EkAdK(&&62ls4ruzg9Z~4$hGDjd6dBPUAi2s9<WCoKMk}JXxTE>q5fxZOUOUy(TK
&rhvVq?|BwNJy>X)2Z2Ap$Pu(&kE*9s)T!fDBS@_xB#QEMuVZkxn1c*!+MhefJ-<XCdp8J=eI&=s-7tOx?E`=~mLrzzh9nE5jQZxE>_tD2gd~Ve$
Ag&Jcbq`WeZRa$NFW=46o~hx9B~)ivw*uds1ay0s?BWq7PvEoc*{)p`oEZ@$xN!F!+h*AVrxQx<SZi>)iH?1imD%wa(mI$nUdB)FezQHHfak>Cl+
z-bFk%z;^{V%qCyHce?iP1rgw?xzFZVGSC+H`6R0ib9TRu?g6#fz(q+mP?SQo1*l7wyN4SWU65AZcB+iw^skg|yTp;$b(k@G9IFGf{0;yOYGZS45
0ZC0cntJbpT<t~SXjB&qrkM+%&>2K`^r!c8(93h4zoCzgM!+7f!9<ysgeoWrN7LJTdDZUe9cRGl_holfXp*vFUjLe9L8orR?KT3B&0)Zu0UIM|<<
MG-^e!R8t62%u&44@8$lb#jX+Ruk^fttMHh?ikFk((RmvEuxlJ*uTfYJcK&gTSFGofbdjH&+t#{+DF0X(Lx_RdD2M#nr_j~5n0_BDiozp!Z?zG|l
QxDHUzT4Pi<pJT&jOS~d@bC<O+xK?TRu_g^qOi39Xu4!mDosBjpR0cm@A%Bn!dpj3SzjAK+P$@aszrvtlzN9?{%!^o(si`P+gXtAV`0^Qwg2#;cx
P^9)lzU=gGOD$=ZMGzFiBS`-tzwnQPe5$5(fF0re9#6A8X39j^XZPC+`-G+#n1P%K8wI@xzfHD_hr5Y^?Qr(aul#vH2DD<bM3d|qgpC?2Z1dUNyd
)v_83R3DghkckB*C2rx{S%izIiyI6j<G=DXC%zGJgECXr{o=S#e5a9_|i&iz+Z8A64r=D0d~Q4Vv_i6ZbHbX?dL4aw*Yv<%v$7H?wE8w-|oGcbOc
s5%(L@f*3iW6JUpI9S6NC6>V6sY9YlGi<a5QPBt7gKc^qX}B+d<Gpu)!#a`kuWY3bd9ZhS<Gu&dwEd*$FLGy__^G-iNZ8;v{>6dO-Tcc9LNJm|7z
*gqXQ1)29S&A2)G|K8;7!vbFOuUf-M~egDIb;!YcvjEd22q7&(V20Pig;%sKC7#2jH>{0&@ZHs*_<UzWbR;-wEMAu=jqH*c+XxLydRg_;tZrykU-
Zo4GJezG4wR3I};dA32_8#5HYJwk6Vg_x6BQ?Q}h-^T%(@n(n0e97-0l7f{kz2ghstVfvE`#A;**Q7z<#eiCO>`!BTyD+i^X5LTk}j(hk~y|-CsW
YaK2(=hwcobC8nl0WTK{z7reZb`(5u+=XEPB>=(2^>OZd=ljO1}eyRg4YmV1d`%4D#+72dwYr8Z3n&K6Hp<Q-70XsBJ6_nLKXY^j7pM!fzQ`(EM;
U}K0xlCgg@0=jHEPXO6<+B(2%^eCJO5!#ggu=I*ulgsjhKvrf$b}rSB>eFOJyS0I~j55+j*$eebl(YFa4=RT$tdUJ|1wE&O7Zot{y~QWd0^N>pH<
4Q3%5^_u6JRF2Sj>N7H{`gg|*6BSf!e!u6$vUeJKP1C3e1uk+8Ts0I${6Ge^`5K{~n|Gb45Gpf4&A$PrQ<N9kE+?bW9Oiz9U7N_Q4hl?{7?L$tI8
cC3`1!YNN=1d54n_WGp8lBG{!j%6y!DJdb8+*N2-rCB5X@>1?zrtkN5LhIF|SypUo{hi{oIrP;)9QL(j7o<lSK|Dn~Q=d{8H33%-wYzg3gonDVP>
*B;+kqenf;CeD(>1t!AMA2Ekk!XMJsnP=e<D`?tYAp@PC_ZU>9k%-)}TR<6V{U&3F=#~l>NHKHg9dOJ!qo5q0g+YfJ-ky|l@B>zn!MEq?(+VAj1+
v<#GBrMdh`w*)LlU@m=&Jp<XGUmWNUE`@hI2c~b7`=|gquH}&m+w4~^f_FjPE&kLEqw)vvIa%i)&tEcz#L*~cB&^t5M@anqr#ib?7=2|BbTEpsOl
4}edB@ToyIZNbih0|Tjdz)6+fomKD-N0B^@t;Jl%{1XPCD$z$PEC{59~k!XDZ{A2@pD6rX(&Bx8}t+*gpHR>EI~V^na;!oSu^^c1NesFL0&W}gaj
gss`{%Vb2%7Iu&RR<c3bCS+nzOs0PjP%}|TPkEU~{_yi8{5=~XvJcWPH5O-kknwjwX{fLT>-L^gHtUrMCGcA;#s0K;lJ+Omm_mEuY}gBsr`5wR&#
nSVZwKkMQ2OZ??D?*<_(Gj8{ErIWI+5QB=wH%R@M|oQx!qv}?|8p@`~EC76%4O>UusJ@u|dTbKjW_H-$+H~@j}V7BTN*h`$%1Q38}d4NW0cm&6-?
4jZ+^o57&sww&}#bK%KYOk-VJE)-TjbwPQ@24P{9O)khzTb;H*Y$~I+<zvJ6A&@vBhuhF<w$EASx)@fx&WVy3RpSg0vL>h8b(U$_pdRNO|YAYIh$
hP_+Tw9t2`yFP>+a-oU>r~Jq?3%peC7kRgWH^-_wHRNa|I!2D?!Oe%WZpE|Ius$<ERA@=tQ)X~t&whIqvvM}uF5cFCJDLDu)+&fp^9)?D@elAs5M
ykXiy3h344pK5lmob#rY7l-68J{#LdZ{s>e<7icw<{DA#=Xy|kr@H*a-@?KVOy+<yEtXsN#2d__PJo!0j|_FFE}-#;7Ro(W58Tm@}RdMohGw&GKs
8<dT<u-9n-6!BC1Y#OkRdHf;sT&Gp-D*f()TtBLu&f>E}-vuuP*ZF$S9LTYT3!td62Kkj{=7?7<!*xmdEPXavEYI<S0f=3w7wrf8O7cOYWI8%6l1
=y{W*!z5&XrUZkiEWvWLh^PDNRI0>PZze+!yjIEmdG6Y~|};q$2Tu9ch^bk8}hvAR8|MVsl0j^9a9A)8e~WNvbQ4cDh1UYOZfL-&IVbS63u=;(7(
c`+usQRtZ+Own&?uK<suI_^LTS=YJuZ*eA`Lbt0NlxnVVQQdczOFpv2JJspRyRPf|BW0k@1H=Tg*+A6z~h-cmPg+nd`?O_!n*R$@&<8SwgdzNdI?
Xqg2w=F~LlH%<bNS;}st5D{2@#&OOmb^Jc-gu!jRwyOYENn=i6M4!*jH6zN*WWVokbh3P@>&#~|1TRf++O_N2TzY4Qh5G#y2=fqgRo_98R_T%bNc
Q_nDm)ksBhIXAfs;j`ET`$r0t2KU*q@6!XL8lvFm?#Q@lSbvEU08zM%-h*9L0l>$e$W(;H--rvsbELB|YIegYbg!Tp^W=nmLp2PAwJ|9pmUOr>n<
QxfnA2@+wE8dQm~X}{>*|44Fja7maQXuX@Y!S^zl6feUuOPJ^dVt)v#^8v2U<Er*B4pbkxu8_G&uoB^3Jn{n@AabR=T1uvV#I7ae;%Y_L16=YV0_
0)GIU9YfdxmU;Lhac!wfphNbsobuHPS6nB=0aOU2FO3d<yuOkjM~V8-CuC@zatNolh?{!jjfqqTvPVSsbQ(E4gg8%tK-_Naad&1W2RK?6~F+W?u7
Tg~edxG)sByhzhP;M`5F=MWz@=XNU!&mt)G@H)XF&U@{&s*HAKPN(Pp&Wq%24uh9DmTw4!4FBt3{MQ}C%Yc=e-3;c_4YV)q#>bH70vKMbGl9x<Vv
#$hY7L|@2Vz4Qulw5=9I3ar&fU7+Wn3nliMiDnI6QS-PJf?D>JP#OGD(C$cGpZDTASZ+<BPjV2Y$!0@iU&oi7F0$84s?UC#7VINo>u}6{V6OB!!;
h_YKc%;A8HsF-U7j!;PD#lp2Oc9!d94aWsC>I(5!9yj>fm_rVcIjt_5Hng8Z{$V%+9U%$iQ}#fEAvMq=+RP`%Z#wjTI8C)`)PlfO=k`!<_d`!YIx
l_0+O5U^TTH*JNwZ7G=fGdfwb#7``Z9(b_3o77|uCi3=wx#-2ryKm*8p>VSI5|zLbWw;Ys`0DcQ2j|rN4I@=RZa7kQZ3fw^a9}&uPz{!7O?}TrR0
a8lI3%Clu}eAWEJS=C&f=XnFolMEfIWzBPH<}OYJ3MB`TE_;fI2C4<)`f4*PF%Ti4>aWYxgcwIyb_$z`r!#MFZUYNjAPyuUN?AYAAz)E@xy<4>3*
$*;^kd-T&U3pkXj|7ueP%@_U|G3o*mU*J$fRG8mvMa^5Df%Yf6H6^-k54=g8RN3>Hc#RDiFn<ojGrh-X*tCElPdZJ<9#S)l#afMFx&c{$dCnIP&T
%?*bRv+SbLepFrssVD#m^}KJZ^)&ypqi(AAjWdg@;`a7>l=Blf^V7vjA!LeJ+!mEAFE&_9uB4(PH*u5d8G{;ym`*3%wFJyS}L?RK0UG-BRr_i$fO
F3qEq>7-o^{8a+i_J4<Kn5o9@XdpGVO<y$`^#9l~*_D^4XWR6a?DVbMD!*S#1!&+^RzX)L8<_vpx}yw91mc3=W1BEM^(pS;Hj`S#}>EHQjGKORD1
fbtQF>78)q-F|dRLK4ym(hT7t?^d1n^(2zO-72`5h3Bl-tECF4oA?v`CuFR=rouUCI%NUj|62}}62E>bqw`19^Y!0sBF`7_PWFI~1gn3Nr{x046m
eZfnDn!}<D|m=5^LI+58Ae=u%Xo*Ol~3;ToH>NEnuq}h_HQIv!S0bL2KC8+p+o&alI3&J^dE*G|@Q=*zh)xyxe0F@tN4`Yx2sUvaBGG*YL7{FUZ4
j<l9fm9xEYbIVS(CNE7yJCyj$i9#3Kyi#-o$mtKOE@fs>reW8L;%@i0fqyZrsw8QgIEiM6<O`M~&<@hz2SR=8eyzv6H-OPXB<t8@k5}DTaG2GP@m
;WSj6oTy=YgldLfoSsrp~i^{bwmEHE;^`y6!!!4>qsYe;4MnhpIS1xfdnRIz%XS&6|o49KsY8wRPda}9~*>rYl2zon5YZ!|3hw=z?HR<-U%=-u_f
9QtRiEP?41@2nc)z@(s}GnPI6I5jxWuCLU?Ov(64Kh?TGvCELe7>6wY4#U7osp&D2Us=2}U-g1G#v$RygYjY<1V{$3jF^O`R1Tdd_53?$>Q;@(yj
v_;_Vdxc<-I74SLk9_>@-_`ah#3D@(-FS9nGxtVQBlazzEA5@bB2nLLbQD1cp#Nw1atqV{7>R!g@YHH7DtRXOFx)(jBgeT2E2vy2x;q=JG)MEO8c
#+tMTfD!ADH+MBu~`&fwd~UT0)I4YSACzKk$!^Sa`I6c329d^WZ;>do@7HITFK2i`~e9NDD~(Ow_sweeVL^$puZXqtbzc?@QxYI+p<%Kc(e)fq^k
w4x7xdevLd*se%DF*nR1bmBFcS8_HA2+<<XVsFv;am(8wPuN<XJ+C|99v;A?OXAU<rKwroCqaJYGHM^!=$Qbxf8$6mdEfN$d59u%udkeYg>Xf}5{
LRA#q!mlwXC<F-3J1(P&nB;ApR*F%bG;Do8B}Kzj5?=YZO*i;kv2@g5$o^KaTz>IM(HhUfM<aqz8}s?9Nqqx3{dt;jjdvbP^nIZaaQLu&q*$AKcR
8~QKt{e$H>{prScG={@(L-r_*QR!;SJhS9r-?SWMg=faI-8D2r!tx?CI0nUb$bWexE6KRA=JPUGfPB2=mTBhnxE2vZeAZ}_c~mo`!LmLMF?a8dBp
LPt0s;02QB?>9eQhW9mXg=5lGd_xCb(=Ul7aPu%G4iZt$X4&&P;O{KZ%0DVAr=w^6x9R9b7Gl>ib)R9<PjGVvlc>Qpte01ZgD7-8$vG_=Jfe|v5f
n)QxWwxS)^XyIU5wi*^k=!7$C(xif1gVO|Ir*JeArra_>s-nAPFyK*0$@c?3|$}i(*ahSfj4*GJK+AR=LphO*bd2ogps&k7?mdh0}9LhooiN10wY
ihH;dbG!)auKe-8OoHj_@jW#5xpT6*?;#~p}5;eBn8wU)S#&(v`|0JTQv!wYUOs`oX9K*+F`l4A-1~PRY&J12St$v@P_W^5W+s;7RN)p;l#lbyby
SGwK0vCAj89-TEIl}7?Fv6PZ$qI(?-i4EX!l9$kRe%uZfG}l_ZpSe61KutIK$XElxNxpWIE$$XEIhAA@N8qz&jt9f5q7oe2}{~aSg5rH=4A_j4~w
^cC;8Td&;9~>uM*-tL-uF_$ygr&A3IPNw!2hN0iQ;JuM)sz6ULSx|K^TRpD~h{`7nA3S`t?sjb<aZ{%59a9^YC41@LOMxSx?Y+S2x@gZ~m@yAr!+
V2nFRAKfK}H9zioti^|JB139M!<J@o-zwd8F~u1~mETFKQb05KFtc46;R9x25@uqR)(9gMfnc2e0*Bc;)_ce`cOZSOAocystnVTy6S$SnaPOq)@^
0BSo8Q=CUVUIMU$9P8;|qMvLPcgUu?X~I$WR$0F8UJ7YysWZq2ur3z6ij#6!Qz;0knPv<J3IHVklYaVlZI|SGFD8CICtfL;qujsgDA@Yrzkzn2#n
yLF4Lo)BP<(6Yqd`S!f}w+N5n`pGJVp?sIA6Ch}yVJaV;qXdS77-cZ1{RpR28sQJ6%nw*cEcd+D3BMQeB!Dor<VUgz&aat4-&##Sq63On%yJYuS=
rb2R_>v6jG8xOn)`=h-tfijl54$~#WLM{c;|AS`Y4VX}2j5h{v?d0fSIE0=!|{5KAK~#*B*+~+;b1jmG<qE@qe@^#RUBZ6jJ5x-q#%XHrT!HwhXd
fC=V_xD$~eMLA52~^sy@lLG1D8T^?<*yk7<ECKLSX|hw7ula4<g>j0*0<(d<nc?rxw+&{tt>8ae1aV@A?a^_%~w;Hg3d{=Xi)wRhUs4+`I5IQ^ua
Qn{V*pc2T#S9GFsINnvz25%Ax4OfSB-`zysUmy`_LL!|<I`tTTA*)I#z1jc!YvD|_B6q^8LYY5Gy^w$LIfeNc_@&Pi)ZH5Cb;6kk`0%6<9{&j4%T
LhwVz=^i>ug0Mj<Q96@ZJJTsA=GS%j#gHcLh~f==Z-b@Ko@AOSy0$y>$!xUx9CzB+4GH+}F9LFL+h_QsO*|yJU_jTHtjVxRgr(Ve24TBz|PX*nEj
sf9I;q;kpATZEKjFsSEI_3bd|mQA_s)WzPs>GNO*PCh+uE(l(RtrtUJeT+3sl=#CtVe=%-s!X?kG2^+YP>uBb{$&AaiVjaviE-sVi>gha*M@grMP
RZ^iPo5Hk?!~&@7J8k2VD{n?*%5AsTfC01e|Vr3?tY*)x=b&9y$a%8X&;h>lQeRbyQlt!+8L5O5V>(!BVxR*6fuzui9gOyNzLyb(w{Iiep5)y+7?
62ENP+_XpaACY*&otssJ%ly%nyX1z*bV)AvEI2aqfN1SqOqUyfaY$VNu0;gA}P#{k?f2e|u%tS^Kix8}l&aKc15F^mW0j&1e`-Z2cDxCF-5!R`A5
hI0WMqJVEM6`4hL!H%m!ZPe&IFe_Rulqp!yaTN`3xv~ZD_LMkcHS=^KcQqL>ViUYQN}etxZ%-lpSuJ7{AF&z&H-eA4X3;xx;M!c{R9`T=_$OTYhp
+xZGIa^?o(C{Py5#YCxN8m-M%wwlpjGmXnY&D{eYMoZ(9mOo><;=x>!Je~R_Lf8?;{K67DO+(a8w=Zv6l3wiiFiO@JIj*-Go(|(!#5Np4JSspCR%
8WojaTDXyUGV5aC!Al0q=vAY5Ire4mX{4NmHJ_uQjK{Mcz3~UKD&PQ8qD4k34G~m`GK)VjPe+*llLE3bOA#QaHJMPHvZ)q%#zlu<{1V=+TeyWtU7
}VqK4y(C&fN_K$>`B<iJl0xz_kV7K_ZD%}N%f>pp~Z-4_*wn>Je)isXedj2iZQv-pf*+rdKVO1Txo<F`d;*OGxnE*sB8;9R*Kpv%S;|ZQl!n?Z3X
t)T&-AJW?zH_=b<ZoAQf%nq7|Z+xw6tbXc<cR)hi8Acs6j)?jcFpz+U)RYgCxCv?Sc^`|C=_G_ueAC;bFRlsKN2G<`&IZdVO-NX0#d#<7yUp7S7h
)w0BKw3>PXq(nYFe%1iE{HWOzh>{MWtixsF17YcCd}r2gm3M#)Z056sgu!7;`hZVW;E)Zc+`K_qY+==ri%iNK-QYyA3T`+GHDvNcDt!MssVhc!yO
;g{s|=T(psa$51I!fO96mdyf^1EyqEfkYZL`VS3q;~uNFR~9Tm@sH0@JV|?+cQta6+irSpB}BuTVx^sBz9V2`S1~@qEZ$$vxqXWU^2J>#-0aF8!_
IYwD$!^c}y37n<Pk9T)hgtY#b2IforI!vZ~M2T_GBktXgVj-|kK4TC)F&^C7)5IOE!>9cSz)fJL}5>N~Kfqkm36L?@rjXBf3M>JImkf1B=;^DzYd
G>s~t^;|5z4p7P%LloEejusOC|}P4;imH5PTHEcb4;QdQPjVB#>3f|d00|l4bubvl;5QhxWJMA-R+oZ&`OA~nC5vDx^sccG$U=BxHn>xTehHL>Zk
3_+J+IpIiv##{TW8hIqK4v^FbQ*rO<v+o&o>*KPpHyF$*tbp|=G^Zilr(-T>a{Vfd&o`8dj=T_5m-wv9>L2NM*MpQ@uv1@O`TnyZ2cN81C=hD`Gs
h(0HNK-HxEA{;Ix(ou6J?rUb?F>-l?X$O`LhQx7-nAw;x8GgX1R&8`FgY#iONJ90@+YYVnoFlLNYMqk_)4y8H$pjr+6$agVly#YO;<|#t?2TBbZ4
;sWLqF<%nP#-Z^8ZKEcgIz6ZQp<PJ~MOYb}mg(RP2hqBq}CGF~&p@V-l1Ul_ccF5DkeY>U()Fxqu)=I?|L5(v+r%f+EsEic$nonjk1jv4H~O?;P^
|{S!mEmpkX|v-esvd#~lamxQbo(+yShO3lKP$7O7!w?5X5<@mFQz^f9t;!~hLvsw!wb+9XIrWga$uMx{MQ^Q^&&`Ts4v$@_iaPA%mC4$)b5Y6NMO
-dKQU;_w=`Luw#0X#_|(D*gdZ=v@RLca_2nicdX^cM+TEsXm&-A~TtduC=ToN55E#2pUgAJKE(Kp95_v2t9Xdc0-|y;LnWMBuK6(?z<QoYQnj`$i
SDU)8R$2>A_D3EX;LDEtBgdGXcv;>-E6HbcH?vg|mUB}!m8`Yt^#^!3(sJ$31p7(Oci%X5=u&ZhG+SwWyn)WT)Wgwwz9uFC|vb%X|%#}q>2^konT
&v>!ahy3$_dI`ENGo<0B7rM-v?$;#dy_$MR)G|AlvacHHHY(0dmUe%jN8kCE(B)k7G}Q?k>)ckNd+iqzu|zLRWt(Oy&}bnvm^pej+GYs#;lLJ<9<
6iS-t<l6_;#q7t*Y82c@RGSr@#04oJNRHWu`|%K#S~ZMrP~{<fbPug(&9@za8JLzD8^#K>v+5uz*CmWk1r>WaKyZw=)aWse|NTu>r>pRp>H$WQ}{
_p2+9!7Ebzr_>9pCdKT=078+hmg`>5OEI74D7w+JYp^BcO-)>A&$5G&cXDMz7`}%Ns705bgXt|(W;|?~Ic@3ae^gfz3B}*4OD0T93Lef-C__tqjr
$p&B9kI<9reEkKzun{2xsw*0b_NVT0o-64N`0$P7@DiTu}8dA1<?7C!Q0=tvp%SH%H-BOw2_3YoRz-c_`=sr*ML1#TDsje4kp)J07KWWwBXSJ>to
+r-~9}<B)Ay!;nr7Vh(gUwsr)KECqXC;oDY?RE8Ildw#YLdv5B%z*S!1=PR9|fUpDz>AVR=DmQlRtPEz@mB610CCoWM0UYf|;EY??TRE=yT-u6?&
MB=twa3SJlX00%|%FO?}6%pwO#d8JbDOk3OI3EM?@?UG*=dBJ>s>9g4x08ig$RyoXlW}dk!sUu4xpAzl9`3DC$Dbv9?3WW#-_ydw5U^-mZ=7*t;@
yvI9R4&J2nO?eUn}Abp;M~k;tbq<P7!N|7md00L*$jUc(Iu?PYtCXc`cUhmr-0T<SbU6{fjTu<IYJrw{7DynmK(S@0hwJ$_$SYeUH~bJWXXjy5d=
iQ(l{jVHDhVDD}dkK<0H1A;Q=s)rY5mFo68lwMG4AN)b2?qU=d9NQ*Z~V$*>0zk-mc!@FBS-Bdneo6zwF<RMqUrqCZv>cm}L4PZECpck>527>=Tl
3-TPCd<krQJzwRBxsdh6I-;Aar$~5s`11GgHub5gPNcpT=X?=bQO-9?Ru@nNf%>LoqZ0hwO>p~`j@7&kiOvjQ?Lsb4Pz$svk5Ux@LZ;kMzQKIS~#
_HZ`BIjS0>!(SMo|<CR)tY&T_4^Si`h48kkf@<(FD$nQrSaMN?BuNWG5e(uD`_?pJ9)>x9gAjWd`WuU9G94_ISMCKA8p5N}6LUI%f6rH%Bh|J;AT
B)bC{U+TrnwBVUI{xt6;)SUu(;1l-6_M@p=#PDBVf~T3h+mXIuA{%Y?G}1yLYDwTet$3-2WKTIV$7!-jP%K?(k8KN{T!(i(InwJxjB`rim#kKRW0
N)4I_RsrXoWr|TX1DI`U(ay8olT01%9^lN|*v=Q3ff3q4(F`*`>wiAT+<=22)<W2L2Wy84|IE2<Z}e-v=}$MB~~R9ZXn1Ie3%$rh>#B1H*_Quyp!
<s!unN^J)@X4XUe-6sjaySVaH2GTaN+Mt*@KKTLQ&%5m|tCk)Cov4vn3Sq}zIHd7Yq4{Wq(Uy84mEl+vh($8>t>y`?p47TzOv-TNOYau=pY|iSFs
&}QQc#<`Nlq7=6?>cAhKgBeJ*N+?KZHAVagy+J+#j092G{3%LYMM8|g#efqk|tP1{mPySNP2@{dj3hU&Ddh>JGUBIRMJ2{5QAHZ%t>x|?hRUBUZI
YBhYzsRcVL@)iQSK_r-}K(e7ZD^@MHH;qk%+H1#Po6Srexx?CHZ}I-J)^)#(oQfYbx68Yi3NEs;06f^~o^PB==6R;lusuGPK&jo+8B?VT#WsILh+
k6LuD!XHnH(g%xmoZOh;)ue;NQ&p!^$oGXy<<5I_PqM8Ve`@$>s}|dsChF)68gy~+<I`D2jnjU-w#3Mv5h-7RMw-67Z>lCd3x0iLpwq){UDXXh4-
`x_jG~c>xlDH3k-@F|^C(u+rN?5ih8fmm{HleTd}f9a!;LrOXfgg8ua$?KhT18;-%Kh>BzohrK}`*i47U~L$DV^8(-UHXMCTT0kqH+u^`({|`cfw
KbWw`A3nbM#q#zf?>~N5@Zs7|ykt9mHstBB%uRc-CXTzyfgwRPO;5)oHcf!?BTD5=T$0#dj;!s!m0PbfXo5AqTN1;GZ8RtmMf+upBiJ)<I2GY(c1
9rjl9oSe27-L879}<cearZyuhpc4{VQA_2=ge~x)lHZ1z=JJ%V^h|=^5W(U|E62VsW0CKi*O3bBaOlH9!@=@qj#qtEKj@!&dZckBm<^~5}jl(koA
1a51YzdFQa9FKQ6Bow>Kvs3Alo!YQ8#h8|i!lV*f{+o0W3-7_AHe4{^7Ty(C-|-IqgiEJ&Q>=uBjpSHa=|1twlQndlU$`il3D1gH+ASzs8X5lhIR
2{=a)-u)Ns@gUf82h>c8s?7uomdoyUf$EN2!{nY)s?o-6o-$ae_wWH&bSkBH9w5HF1#o+r<jF#@d=<3z0-iV^6wL+qcHmu(foxoFtUCmDm3}N~*{
KNkN8axVaxq^jb7ej9H~-<A)f%QQb)y#c-`lVMc8B%d2cW)HOvJ#0=oA2~>E~VrVQO3Bl4Ue6m4cOn)q<jlo#3o5JYNbO;gp<Q=F#yoXxuygk*#t
!gJ#Nr;$-U9gKAgKrgM>G<SXH=t=_nVSNtV1E}mr*t}q$h+5<u2xZu|7Z*3F*CB0!LDOsWj2!R6`$;d_gq|RhFg$EAU#)N=z%$$Dcx0a-Bk%j&Gj
|!OEWjNqvh6#39OF?7-+WRiocp1HbbKykcdy75N{ufO>m0<7pxh5qE2O;n}$nqH$^W1(Y{Y#~r4Fw={aj&k`;>mqlS=m!k@$Q`x9s@px#$X`+#RQ
wCfPVzy=#TJ}u1H%X2YJ^CB%TJ=i+}qtJp2o)oDe$KVdN6HMrnBe63A7<oh=x(6uPG2z*z#%90_D!qQSovn@!>Ie#qycbsi)pgQzV4t6YDSzExrR
X^=I|!Ki-F_YT)H&#6~pa4mtfFZt0$@SvE|>3NXz7~t_U4nlv0$}RA0fr3q$-MKCsZ|r^Z5gGa(lU71&I+7dL<#72|y8S#{6)<Ws9Nz%PhsUjuA^
cwuwhQ841GL+qtFCx!mHEvi4qCeroxM3|Ukfe0Jh*LxU_&@dX+~N)hhwKXNcb90nq!|4B*-x%0U`aQ0L7&f6!D$ock?0I2%P%?6J0nAi2w*0Lh#w
h#%;0xDU3UjCy40ai%`>uc-{lW+-~0dxji;jgXG~+$gBr)`3VS3=>(nC(o|~*e+Kd(CGW4qt8>XIjchOtHZ^@AiKQs0MvyyA9`6fpGBSw%0V`uct
h|rrBg-UZ(@4on9>?ZNGLC^f_NXE+hJ)no63-QilOJq4cL$i<sSrVN${AkhT!VEp*`ri!Sd5W>ll=E_>^nTMd&=2PFn_p*)TR?jU;*W2Lm<YL1B`
<1?P6Z6`7eo{Ncz-b&<`JZY!mWjBqo&z!yZ7IcS^eY3Hba@9{we*vm`B>H7PU9yH=BeK!83^fVZE+`6b{<qbZ-#ymSgki}qmUN#JfT$Hz}OIK7Jb
W^i3}$vTd3Df38o62SEt{IS{Cxe~4&f;3$+uoGXlgY3pvR^1PHXs25dtbyu83Es~laMKpMXw+#pLYW1ycG-b%(5DEYwnYgyz6Ue#byUEc)!;>;<?
V+6Vb1`b`qDV67NBrCu)#4$ErHCl0Hrwy6^kK%8aVkNqzx1BodeA+6whBIHoo(5q>CO6ig{j-0Y7w?=qF6K@Xiw_c~*i@sg}lmE+2bJEH3ovl1N=
B97Xh_i+-<`!_;lyGr~jR2nV$baI_iFcNyGGq~Uo;<`g7AE5eO*4z3R(mlKOP{02x{1do}&iB4L<;;Ah@T!=$6gy;GgxlQyr4eEyjpot757WL0~O
kGGqzflGh@tAACb$=ix$o20gfyFBmhQ5%-(?w(DJsv3z6t*iU4UkbhWjS<>gJyefGz73Qg$C>&;Qy7xOA9Jj2M}ZS$+Krz27V^V`dS`2gFBH<NJI
^&3YW_h?JSd~$f_0MakU~)Byk>~8S~?Ir-vh)N&#s8ob|(V7ZEGXpyY-C{m%t(ngusK3A~O($krk>P;y@XIh(|U+Z5&3mW}(3!=rG3*3H-!ir~Ho
?zw~b{E}c>y9%l{^XZ$RoEUTtgVnV>0iEvf;Cfq%o%10yi()kT-u_zF)=heSK{Aj_FpjS5a0;TwT4>imWh`O#-|)~3Bffy7yCAFk%&OoRkY^_*z_
E$YsNt{P5+FDP3A4K$rV-TeiKM!mo>{HH)t>+;2_fu}fml06tSYMr=d>A)*>E>jvY{Y_<4k<CRP=EHS$(Nsb@dxk><H}sH(#|vys9AK9e{2tz-6C
2C6_63<F4+nAnOH+6`f!*5H48vjS@xE3R3VCj6BnM>#X$#H*%QlxF*XTY#X0S@cBk)UP;0u$#{ca`(YUE<1i-|kma{TBVYr)!3(i1ir}5UM91^6r
^pmiCqVZ?b?iP;_!YTpOd74l<5j}$<7=`15ds@U=~*L;W${qs3UKKH2rp_R$hP9GDY_qk(s!Y>pU1AdAoivi?QyzGu+&vRn#Y-?@=G7Y+*y?5QE;
<lyrI$i-!Swa@RjmCD@f0CN^JfM8I*qC@;BI@B-Ou@AhAi>&V@@<scERX-9&7nmn$CAydM-U*p8K;bhw;wCsR-z=7Dw{GqA6jh6TO8^TtS1VdtOt
lf0WrqdFuAw*D7H(kAdNml4WJK;p6xd^HeXf%s&e__$1Ao0p0tUj%O*h?oIAdPvD$lnWUjp*&uI+>KIz5xQ*d(J0nk;A}m&2`9dm&|<|soglwj2=
-M{uF4azSWjNtD(o-&f%wmt3{01G&9-N=;Born(e$=hAm?d0tRzrQ%aS*WzRaEQdMnx`OvGEOWp3#-$QIbSTt<?dIew-gM?u~kr`aHmF6nu}zPK0
2AFAvGJWx^w(xQBnr4`_zbB9QgBSPs+DC-3A_!)+Tv|wLx2w8SIlaHh(ffB%GV&7m)uIm#QBl+<Xun(Q0c_bW;a2N2Qsd&wq{E<6ZK6niemHr1qr
=nLgNW0I-ey0hAmnGO84Xr@Y(+7{xh?9;P9!~p9R>p{4`yc-pbi&oYwPJDG)|v%=b0n?HRZk5hy&GX{m$Yi5nA1u&otP%PbqCp-Q-HlQrBCWXQfV
QEe8AOgz>1}q`-wDlo_UahBzz#W&gO=kVDf+xhZUq^4V#3g5fn(dQtLu_-!aLLmCICdqX>7V%Uathe7V7-XYOs*!Vq(l&d{~IwqH6hb-p_#A_JGu
I%ut!sc$&=qwG=@)XOh^jAOq+!CRCDUjQ=n0U1#W9{IqgnR!1>@xYJly|7a!GKxrZO~u@W7QvzX%;GDcc{zp_H`FBlJPJhuUY!W#8W`Cw$<dd&&&
G#RHWbaVPUc3MliI>T8bZnOP%Kzzoyo*(3*%#}EHmF-K2C8PSUdKRp3Plea%rNG$IRUWZiqK4*{Bd{e@@}S?{L<TBz_4Y??41#1Kn{pk$(Cck~tG
x*WuM=VyhRi9=w5*&n&<bQ|0NG!7A)u_^<&WM<%*Vls%b``P0b55a3<u_Me{smuVP3qvi4Br(#w)vA(iZTK1`Md8wHFrzB^Z%#l4_N{ryFhLb^3H
Bsrgf<2WL&(8SgdDWF@X0^##zdZrsU_Y1)I)H8UN)k1Pl+WQSZ26?ESU*>G#-Hh3-XpsQ_i!f;t1i|8|8TaVJcl0ImEcDgPN{qP9?BeCSx4vAz0H
SoX;D<4`%VjIne1`eD!ajLhR=6UBwhrzEt|QQMBe@loG^v6xd2&rka-M4W-*8^dw(1~k21f-;Oqh16E(Eb)$S;Q-yZ%Y>H0*BJaEW!2ab87e8}do
JH?7w`u24*$b$*oOKaK9Nm}sw+U^k;K7H>%>>a>+lY~1Hh&v^=HOxb@XOsQ$X_D)2K<2#i@JWAQ-o(;-%u6@n5*)0Xg2$~DiLAZS%aHzZDIAXAWU
lOST?l{Zky=TQz7~Sw;b_}D@#T6gq?;bDi$+-wvjBYB$Xc1$YaKE{D|+|JDomf>p{YR+#&*E-QouX|Xb$EuRs+Y1IDB=LKteC_Lptz^BIcg)0V#-
U8($23<Aj)Y2wblqK3oIkGq9!}z@-?`Aq^mPCd+J4a0(!Up0-m9pl1t&x*#Mupm_hL>M~T*Qds(mhi6d$+3tugR%D~T!zcj}9`?&1J3&AficI?_V
cRpBt2jt?MK*18-5ThsV01mf6WsuXO#<8x1MvC;UQ~;4ZWdhekirumS`wx}b{PUoN{?r-E`7YQ5w3s6ynf+Zu_s7o<}oJfU$_k57q8Med1HKr4Px
#h&>+E~I1V1N$93U6#8=ZRpl_2G1L#Td&YMx-SgCOH703x=7>=a`u2-?<VI&yb-iz6)34Us!eWxUG6Lwo-gfoc4PExaznUwUk38e6`h!1z@_bwx~
1T$9i&MIJ|TaotCWDD$khlE&(H(K!hwCQT6c>0PgQ4CrnO;YKM>LM-F>bsq2R-gsRt=aOTE$FmN>at4Ww`j)mFfc1vEO~K6ITB1Htvj$a2-)L9^>
KUQ@fp-h@&vPH2Ouxj!0TD$nW6G=KJrde@pcl*pG{CV&eas3K(kWHdxyga*JP>me?W1_mtv+&Y<~yrBmv39==?X9Oai=mrx^3O#%C+fgyyyKR=Ad
c6Wm<@Pc9XsdZpX$EQh)hfQUv^*K-iiz-AXAc>~nXMVE7cPkCrOL?Yg2UG7X)<YqhISwl$I1BwD5W(GXiN5)10A1x4v&nhiwTF30q;5sk*EQC9|6
izunqOK6qa)Za9WsvTR_!&}?0<N~;I~(F?qJDG=A*h>@n+c+}O0>uvK>1mHvFkm&DwjKd%Q?P>4RawF;mJHQJWJ|cMJyXPEKjWl%lxl&I#wf_yuL
G?zp{(ZEJg@^Lo1M_tiTy9n-@x|+<^3~mN+Q6dmnOcn`C4ERzD91%hnyz{&<i^O*F|iwyY`!jrV34R6)vI%v#I!mZCgn2}G<!Pfnitw`JHKN&aMX
n?!MrBxC_RTml(eh2~%Q2b9L<r2;-)!3_THu5OXlP_|HZ6dI4hGZS*mONShPN-)?OZf9_K&krE(IbiFLNZ}47z6Q=?iR@go<cG+uis&EIx69D#!a
?lTg_=qc2hSonvYXqRFy?Q#Oy74pWbKES))4cKBrR8l_s&V6GhBixX2_tyFwNObpMaw-WUPYH2OOmPBNY0e81PDF^|X#7^+70c{APUEHfI{2OSx`
s06?-o2uvG>f=*I&1cRTTEbauiuf9qGr`Jq4ULdu)6$Qk7z1sPI#JiCvsq6F{Zi7vuK3DlaWB&)Zw`Q~W;7i^U^~X+uRoXhz{h>N$mn`l_bzTeFU
jB;=h9Yyv>i!Oj^k9e{!KXEZYqtTv9Z(>FzIpKWf53w0_{U;r4{zV2ARa4Kr_PbxZA);d3BeEwXu5G-2eBV<u{4Y1^l^fp35-P}F!X+L5<F26k0n
q%2yjJT^lTt|vQ}e)ni~zLFj9aQH19pLAw|<+@FJ1YgAb7s>6t$9$LyKpTmu+h-f8okm}F|f#$Av&&NFgL;cbhj3%%cA&;hvi71!1d>ai3&kVZMp
Ts)=0+d4{*V)*@-IkFQ}V<?tgL0gAj#G;?Trx^J2?g-8Q6;7K$Fy$Tr+gKXCM(KtRr8*@p#5V3L5)nus;CCok&QuM2m5^o0UHTd>dLnoKGl<<MEl
dU5pp`;=9PqJA7!LNCgO}EV7f1Sy#QsUPv@kQoAeKA^q2nDnEfPN#sASh|NbFj?^j}%!GW%Q(DfNI`3vfgOX&;OSL~jFuL1VEenLAW7o4Xqa(yNu
cUEW#+Yw>iu26jIEK+X<u93_L$^)Gawl^|*YDU1ZMaYXv-*lKj051FSxdEpkZt3M1Ozrs^{D0mE{oMPO^6hfc=A7Qp+F^}L-*mQ`KBF)_~Cer#~f
z6Nn#u%>SS`7J>YuG7PHiLcYC*yej`eZDeAunRB<I#(cCQcWh$bWysb8({}<`lu9%mBdG>rqRj?SK64x(ov{P?p3WO>m*W;@2Y~|B{9tKAg~k?l5
p#qJ?XFv@raH*2)*&^9oE0--SmDpzJrS?*dZ2SYGf(jtw8e8&?jyfYUC7r~zc-#M~RYSMl@FcMc{TM~L_vU(xE(8iL^Iix6lJZ9g*xfPFvV`Ga(O
AwUmKQy%6hzTczIO0nNo!+Up;Bp!h#LW0(Cy+4s+B}sk{E?MB!egdy#T!jv}&w}Bl*i#7P_%h<`2BLcj$%4?G<o2I%a~j;I)wYn<x)g5?JwJl1W!
&TC@c1DI?d>8)`vTne1-<j%V1FXQ+4bD<Ryp<u0XTX9oa#V$IUnk}Ijr^~5Mc%(-u$?dP$?xLlrFJnTy-0;=Pj^<0L7Gi$;6gkeoa%8$ltP1M(Rv
I>4g~Fg-kOIYAMG}-i|kI2u-K5*w?UXpapgB2#R}ofT8mZUe1tY%~d9Ag-y>cfhkjta`=Emui>xMf_ODhVivw!9`mm5OJA6uf7B{@GHG;1S&BcX3
td2x4Psszu4z4vd?#YHA%BMB6RhPy>)8ZA(LRXUA?cpOJ1oNT_c?#1p=%Yt%b#9+&Mb5t1RbBx`JoA1%>qnaB-aXSqFV&j(?xJo4>JrWr6nS{e3B
Wapyy%92_u<b8d$yBAV#jhE31HwclUfsUcLdbG#5y>id;(tdFy2?gog{^RWRT&W6s}B_s%86VJRE$C%%W^ge6>2V_-Ug@HG(e5d^&9(7lT?cp5p0
v>-AWDaw(-a|uZ~!m=BdP8JigxlQNufSi-6{qqO}^$;#kDW2>=GD-uj=qR)vfEPDq7%T(tW<(~T=ke|MJ-rJvAzi?(KwyOu?k<L2h1ldQ+c+3Obh
|we&)SJ`UxC(&_!vrFeT+3PDByVy$2K74uq0zH#8L!Ab5*NMy!ICM#?V^axk8AUA`V1@sJ#!;{v_O#X{F=(tGa56cuym1-zjt1`(fKMxcCL{I!*q
v95B-z_>%zynzllMj6^RKB021tz@{$n#!|jq3da_yQloI!E6V1pr-(H%pw3+_z4c!)^M_4kS)lXK7Gw4*&+3zwDByjgklfeh&RHn)e&1AYqvz~JB
-b>|-<TPoc8mDt7buyk_aqTIA)=g!qucZ;+_Qf0nd0il*!?r6ED_(#6uT%St8oCUVm49onu5k25xk_>ISmSRux>iM?IA!9j@NrY@i{yfBv}-rI9~
!7yF}o^cX-}K0LqOaat#FaA-wn<Ud;rW>tK*V-dC|GHdk?0{+*~-{sq$|<DSe?4&N25;>rblypOo6WUZfz36D7afLd<1k1htz7b4OTgI4il2C}!m
%L1RERks39)1zj<J1@YX#eA+m5wsggU4sOZx&U42wx2o&s;DBcstE#lgoF!qBjlnXo|D3;yNJ#Cp#OH`?lFzztpRD-4C!jlb0rLZ#Cd+G&N~5}(n
l|Nq{%XchErQI;7|oOK2dqcXgm`0R*kDb)|CNV6~JK?IDf<hfGJdiuo+O_0Ag;jj?M4{@>ZCV)WPj8{20BxfeD64e7Y#~TgjaHgvh@kyNY8s&9G$
?B)U+dv4de22sHwqW)!ti!XCe^`1~or%m0vS3Tpb+z@t5U@^J}GIih1cVMrVL^`(9@c6+arjh;lKSDl>QwRa6$zOxBiP9jXW<2w9{E>3c123FI{X
uX8e^WWRndZJj8Ps>9bkvLQK5pzK1=z?}01{iaU1vtdgI!Z{)k8ElhnhtQ+bi|Bbe!4$Hc&On{EQdysyAcFpe+k;AaoDa4XSTsm01vHSW8`Z3naF
r9?@{qD&7jf%9#oF=9=M`}^D^;*H~vt&1H0Z~+Dq70&EefI;mRhiL4=_TpmI>#h1GzhYZ`Gpq&V~G&rKfzrT#+84waXo?bS&{`x#vQkdKjJl#YgS
cl%-`JTH;5TY^v%OE`+rWEJf3V5-uN%^tjVqM^84`s6!ICSvJzV&_^a5EiD@rf~IFygrD~F$=3H)yf9)rx@H$?9SciFmM~Q+~}|2$jL==Uqd_QSe
g7Ce>(%P{UAie(d2c3$gVizA<vt%l>H8Ug&ZSQ@V1tNGY&+2aLo8fIVHXMr_rA2Lb4muO=sx!egRIYKweWed%9O?UoIv67squDnkqT07z3%(DX@1
)C0ynz(iVua{I3q@{)|y_vA&$6r2H8iN;JpPdc?v%rN>L)Q0HerUx8zbWXUCP^yN7aqaMSN^7T?5*6p-M*7ds<#%ulce`z6dj8^I^u76gUUS6Yl=
EI5ZbB*fD3_g8rpcl?dZb`WTb9|-7#y$|v9})+ysLf(#n`SL19u2?`F4GTd!2$5o*Lj{z$#&pzVT+rBi%N%CL4zQ;ZxoYbcr9qpO8&2VuI}IVKI=
5e>0lnWfIl`}`ecp%t=ZBuyY((rp-u3ICLtebq1|Ij5mbFJGgB_VutVvQN0G}J=15cah_&uEi);wU{GQ>|V_v}BSZ<u&1P22@Q#p--`Qus2*E2Nz
N=3zNKF~mYY>92mEUxWS+<-4v0gZULt_Mtr?{Pm(?ZccZDS+2vXe(@wY#_P;hZV<l@Iok(Cp1x%&`_HP^<Dtpr$KyPC0L$bjD3=6^=CLu=754;&L
hswcNh$7&Y|toKa8uES&pq+{&)<w7c5<t=7d^&>`V3*o4~1A3imzaqJ<{XS==3_ne6_vSQ$;%q^?`?f9=QaPv|9i-a-3H2hf!2_K0PA=mGkn%#CX
Bwd_ZS50v+H6=!PDcH}Rhn;i6s(Un5M_Jz{epLHdk4MY3eMw-}MV(-LmB<Zu8<Zz|{IL2MhnMfb8Ta^{Jn4!t$1D(_O-q}LmO0n$s{bz}g|EX&5x
5MS8vQs|faQ`G(f*UtJ4*lCrTS&9Rt188VRNmfe3c3F?yiqC7e{b*Bikcef;gORRWWJ(XUUx-$<iR3oP`L2>gPn>f_DI%M_ekGHY26CCQA@Qz(Yz
LF*!PRpYsKbjX}+n$XE1P^!%MrcjONYQG=SVTiqj`!%qtQ9gs^#%p!cA~04}(IqKL<a_2B&h^v)nxY#?X`VXCgTDLkf-ZYT`F?RRKg2*+CKPHl#p
E2S;7b~q%!^io?@>X)mu3QgTqb@qBllPL<nHZFTfR(V@-Z%YX&{fT?!Pe|SpJbM6&H(_`<aycUuiRKgR;`MSiV8ZA8B?sVA-ofUb=<*&V+lsnJ*Z
|pE=J$QEs>$$^%uBegNnho0onWTf^5{`q-Ixtfuu&|cTsnUyX>R~YkDgeU$EMU-n=^VufvlqlNZ${v1G`{_D%Ocxo9GC7CFj7<S;shd`Ny&E=?n$
Kyy#Qp<6~*C`t=VMDbu*tDPk8*gZ{LXI2w_s)5MEEk>H;xRhGTTfX$wsuqNNo{J6kJ|4cgUIIj-C7ne}qw;ssF5#XO9P(0A)%E7S_0QL;;><mSM4
^+UVT`SpL;J^_uSIMqMlZl~H;|Etci?L|H;VrVbG*k!usrFbQyW$GF9KM;@x=2W!AiuHjVA2u@o2h)b<Kt7d^N0UMvXqMRVPKtbk|@I0Nm5pT>tv
v)1N+{A;gwKl36VU8<%1&R3bE8qHB1(bug|Lh9}S5-#$oC*a#us*j0`DO!IT|bw<V$MUlw9x;W|fA84eS?^fZPRwPk?kY@kkUP~VKwYD1aV3hC_`
mWevRdaSB8svQSW2w5o|nkx&r0u~Mb!?cf$uULzZCa78uSm=<*b})Do4kUb)(N#Ok)3ChqSKGJ@f|2I%_Cq+?NGSb<#4n&?5yb2r*ARA|j?e7DcQ
ZWrMA3MkZhX#sD5aR(W42!JS~#nZOjkH?I+PiL-wH*`zpbP9PGC4ACY4~I0Iw+<_Rru*tDabVAOG;n19^&K*R`$S$Ll_S0EP)C!Me=M$YY!OJk7$
-jO`;QXmU9%)?S1kZn&Z%U#5-;LEHX`<oYDR^CP{Y7c>#}yU-(dhK(iCe5ZvWPwba4`QsO}gsNhYC2!M0w!RiRtq)KXC^kBRJZLxl-SB_RhJSB91
hJVYALxRESxQydhX;o!`0ocr$>xLMM3qO&LRKamj^B?xBPe?I(^uW<hC|vXfP)?M<Inj0{vt(R3UeXau7%i74tpER;+yH0sefysgGpgL5VYd8<6^
$)2o0c(;!qcoz9?Eak_hqmTEgxKCr}bJ5<$TWktH*q)&O4Yn@Ljb#anCbU6%<lYk{&{KZO_@rnBbq5T|K&L3wH&qEm_h{wO&&4=$yHEHe?9_$tt{
%nz!`s~jLPDzV&O->mg>E^#YqpQ?IcuAyY-I7Q4SmvE=QA%Wc}Mh($5^bF^-VQ7q#RHOV=8c`J(3aR$$VpB<dl?1znQFN&=G%LCQ9|cyEHOVuKt0
I6zxN`HJIuf&Mxgh#)P*&fQ%+J3{#GU{&b3Q6M{vk{Dr)=giNMm9^Kkys<Al%<RUEf1zZ~Gi&Dp6FO2hky)*hB^qMXQ0nZ?n?8D;B17KOxH0`3y_
)MVWxiMR^^``BBU}#hdreQF^QwM|7c~0Z67?Q*?-O7VMWI>p(d7JzSUpwR1_#7>J&uwAy&6DRZ~j?`kdha;gV{)!0nDIupu`L`P#~$`Zb8yUME*c
F`~wduL3i@nAjtf%s^L;@DdL-eUEQMOLARuaW`oz2d<`#Ir<wBZ5Y<DNxMwaIbW%1;m~h&Hl_S`mF=BLcD!Wv{)KyK!e}`ew%S*T9V!N^P4sKfuJ
t?NXVT|+IEVacgglsIlR>2EvNr5pOB{YnwCWR+SE9(xwuj0p&}70IrcQtc^kS;QG~L-`ov(a9<FaDk5`K~zt%K-0?+6Pt)Ggu0f5PUAYMGBXA`e9
dCOW{j;*wDo1!fLLVUE0RP><e7A>>x{bb&yMBe&s3NMyPlxJR0s;=eiJc1CT+>nvS8>_i^LAb6bo*5C^A?v@8_@(lO8vCCM9F3^BEz(4dP4jH%SI
SRiA!GDn{#FuXEiyZwapi&$C(b7DT}9ic`fMDy?ION_l6T<7r{wKw@$PXv)M^4vJK)VkQa3@o>qG2bGy^IB9HPvzWCJ>011@I?wwa6Fdw=U+qV~5
q_>89Yo=x;XMN-Pt`6shHxgQ4jGMk9UBKU)^WU7j7_BEUE&1&+D7MH9qN$p7#PxMI+cCR3#8uUsAsjuPhVZ7pzCpp^my?Aq)7KW$(F>n(xY^gLm0
e>%2DsHhcs4O-&9{TNJS8tGwvK73*T8Mnv7*Cv@Rt$c$IN$VDHIU*XoYTAT^Z=ft?|qLlq&P}slM${@GN{=s3uq$;T~2|j^*&kka3}T~h&PR-nfH
mRI~6Cy93qKZgql<kTTj8-oDm?Uhah~TdZ-xGaRWfwBRH}56Da#zNDJbzk8*;sX~fG7NPG|xgIalu^!HcZJ|UQ8tQ1f0mGur0Y4S6ebmt>YZxLSs
gVtE{2Wg(fIV_o(p(noVBxX0>z~pjW(p3cWTryxyt_W|Rak}xeBD;E^>{<Xwx;IZxcY-f+Ocp-(`TzEwNo+Da{Sj=+d4KX%Ur>iSf+kuE*8Q$9!B
dWXM(Y04Xi>Lq<-Oye#fnSB`o<YxgX>m_Zm=LFldybk<MWP5JhwaC6qEmi$aRubBef^W;-$Oaw!zHiPqpCZ2v+A~K$0+*i<YWu-@^jR*|I+59(;*
@w&MMN4}#NFS-^ZP1kbgsjs{6q6w0cCDS0&2jD~>P@wCh`ITU1ti>HMCDo@mCA^#EB<Xr*X*XvccLuewqwduE}73#3tq84Lacs2~Dg|Piv7+@Pc?
p2&VO#k!Z6h*m1%$GQg#>N;Mf2U|u3qHeOe|@87MDr4y%;gm?BnKV7QMoab;kygjb3-kJx6;dxuVGHnOSEu}HDc1^rG;uvD|DAK_cwZ(p6UGW!D}
#QwJes6_<CN!ao-dzl)Oj(+9}qI_L#kA2&Ea9&gvDK4rKzoIKnq<;`}B-qe^fA`Grk}?eEBLB*GW<GiL?v5EG)wnyO^bjLwt4-H5I48v1;$*Zd4t
rI?b^9^f(`GD~!zI0+mKA=HE8%4hL86sxs$E70{%@OLD5A^{YACk4*;OT51jX<FuPg(Kw5f}z!XEyvgN^I}Pguw(R{*~4K(b~TP(WCQ)=qv3EFdf
sP4URnNZx=SdYC(Zm18}NF236u}KK&;%UNLwae{njGD8CKr@V%@+TQpUrLD<I1mMZEEyl>Vc<@tsJ&BWanUOwQ%j#Qqn0=6rPjG+4UIjBb8w6i(~
(lV@OFy^UNlAotb?&QhV;SQ+)xv>~!7_rDUSU=DBSPjWsg?{%axvjj`40Aq`ZIO0M-Co?<r{iOgZCo1ljf#BfJEpW;Oi<pJv!Ng^$lvYsiXmQz$^
tph>!xu~{*H~4X;obSlbH@M!LIDH6;ks&x;vpx7w{izu2SM+e4{veTeC5+Jw73PNWG|m{K>1LR_v%WtUyy)g0vV|^Fbzbf<M?IB64g~vQ-WfSVHL
!mCCgLa+a4c>%j(=X%Ug4$4ILosiA1qB4`f;kWk(qNSpB_`%Lv#ob=%QwB<Typ=-uG&3(`!Ptg0Dp-@Y%pq@#ZJB&#MV)^O5mRbY~v0#+_7L~nsR
nGd{=5e%FoKr5_j_)Dm70=O_!tj-kbAxvg;#Xu~bB=i5=s%`0l`~5UN=}F%oss;V93iz?(eWS=^8mf0wxqY-qPmJ$owpmORsHv3hH>ILl$oSwNB^
kF8`ZHHHW<DSpZ$Y5z?8+bZe*hRQ74P50SCIJ#M5ZI)KM4CB|DbhV3paLY(LIhk>N^PHh%bdp8<bjlI>)xW;`}#>$LSFX>?eowjb$FMSu6fGS}0`
?&XXcgE7qmTi%g%+;<6^nTfUILdJWSXr>%Lg*x-$U={b#9laCwHKjaFg&StIWj;CS6i4Rl(t_bn7Ck1c9%PSO@^~94Mu<Akp7>)ceDPcWcUm;|uR
Uv7@cy~1G$!6W>;v%J!&9Z@wMbLe8?LZ<K?}0b-o<22fzGOsqdg6IF?8(V|h4I$wO((@^jgz_O>WNNn#5{!8efGsf|0(<t$+KBv+%W%7i*^Ka$xO
1)BI_JKCi~Hglhv<K_eX=(DW3RrgMNUWeuXaU>$c3;GRu9V%6IPG3<;N_k=#^Z<U7I{58&_d;Hnm*&Y@-R)a60v(bmt<xOGb>w9Ph7*z@Di`$num
|1=xZt#!k_x5$KEA0q3y14n!oN%PLZ?#M4@#um~YD{6%C&VK6-M>Obtj(S&L&=2Q#onsB>KScjJ`E&=db^2bf@>eNq*2nRVcQzo<xzsL3M|>+$g|
p6%_)OS$Wj1%g4P;NQ1J?SY*!O`JSzo>fJ+J<Lcrfx;{(-Kvk>%HLFJ{?3-_BRS7>y92qw=#o{OWyKxeFXU5lO@dX0|roUq3#MkP$(@bdJU&S`Uz
pk1sshrsZ-<*&PiErBfVfEQFkfeABc>j<~ykByt|!(;t6wR=J<cm8jb`89$ANqo?PHiNpMw=eyuVFv7KMBy)u%+k@z)g^8krF&{l21E)wv-9^zc4
hYSUVvM(Fmbyw_F<a_#ksg`^fV5@-lHSL{#mazF6qUZ^Bo`7;8vhu@uEU?!ZeWAsQ=1P;!)2nce3j!QdFTKr9s49ghA6MxZ1UzS^BaArc)Me6&L`
xwshGqPeC;L9%!$aas-<rqgT!ksVbi<EzTwZ#nR;eg7SL>9K(m5g!zS?fnY%St7@fz59wvoBprYBqb|49rVf)mshFUm5%S>E4m?wS3_t_d2&cmK|
;L@EzRucr6V1ij+a|vIN)DaNJJ~xkDL?YcmcKJ3)pVy($*&*P39gy5wAikcr{ay?Ry=#b@sTd?DSN7=oP9S#|iP3*);qe{Vo~xR3D;wmE`<UL1aL
1YiEabCHlvgK^2n`qH3F^u%MG(G9N(m!S;wW_3p$>$Hqa<K56s=Xi*+BM^f;Ny-Ch7bWIBn2z`DuEz@vbC_W{b@vzHY#u_#a0>FT7N6&G~?J?~{^
T5Gv9^EM&TJA+u>Q{@UVt7Eh5fHgW<bMLlxKKp_X$Y1+JUi(|K?V^?ED4KNEdi1~yJ-UhKemx<vx^V=`pL4*5|C{3`|yL$yJPc4NL6I4-V`ftBf2
Q@)8lw@!wt;WPXm_n;IlwYyf7p0mQ&=0nW8^KMFzd})`laYA;Jlb9S*)V$Nt`2=DF_FZopvPPp>PA=xC^TDR{w}yU2J-qiVqM$9Nm~DglcL~#UO)
=$C6)6?-cvw_41k;ANSf)zIX=a&-4xQ)S;omj{GKbK`U^ca-2e0dPmzp3QKDg@#`@_)qD!HDTL$YV)4S~j_VIIYbdkCcj*gg$!6v^)aWEQ5|LQrk
d9aqtGmzf*rCc@{<oRD7y_$exhiNB_t<xlofc)_ov#Q>4^yD`2_P(Q+FQJ&V@j&%rv2qT1GE2Ph1`h=M#wXT+%6Do%M4SSle!qN3@3$x>L;I)w3v
&$oO!8PqY+FG=^8&jLL)E}u(e2|Npsdr7vK9NpWtyg5I2!PXVs8I`WC#19V->kFojjXGu?aodkKky}FunAtFX8oCc_K|K50coRC7YXdUaTdq%rBy
{n=dl;-Z<&iNtphc{;@$PvNe6nwEl}=_|kMk$4*sRJg2!m%cOu|tm7p#bGh8XPtyWm+LI|7*EraobJJj1awYk{v3svl$cGY7G^qJ_etRLY2vn?mW
6T_oiTS-in0kJVx?uvzo345_u3E@u3|_oX%NuL<8-Me>LbP?=Vtnt@YG^-1t}GS$7fSMeQI@aKzwQn;51fH(TqkNL3fJcFclSx_y6Ee!KcV1d%kq
1lZqJ@G@1njm_$Wn?bH+c)!D>BKa4~L=ZI;h0x&o>vswx=Oo$j_#(-lSzp05H`BfG6g|NQ>Ob<zR{kjJ0mtmzf2v*#!}R^tf~pJb!7I-CBIE7M6B
izhZ`_0^e+G(K~lK+{k9{?7b<dSOCGJp6M_sg>|;phERjS3}?WNRg>@eBs7b2k8gZVs|M1bIo)~e)Qg`NM48RyuMyxTQNhdSuG5&SH%qw`?B{nbl
oszx&7JYBx?<S;}a?UXyc2|RFNn&Kl%jv-_cK`i~G`)iGd#U9|ILz5N!YRNcUW+_m1(+)Zz$R+>irWbo8S?OfE#N)L))&8oY`)&@;FeuX`YOt_I=
lAJUjb%z+rrF4I&@B~3q|-&)zwdlscj(CI(Y>LcQ5Ehm3wr?~TjESRi1y;Su!k8rNWij4hOHs8=c05}&*b<YbhuZcwFwoAq?gW$FbUWB2}X%WiQ+
+YX@BgW+PKD?ZRY)-}RL-Xr;e26LEP>6Wz0xW-81iL!JL3)=riDz<|$zy2ocp-WmkTyL)C37{tm<W14^H!a<CH_lgPHA8i^Bz`!ZlNt75f8F618A
0e38plx7dyZp{fOe(mR;2;piB!T#)02fz<G1M`~v1?t**7y1i#Omf6YDrR#eK!-8Cw2S5V#knoG0ebN`ZctTgXAj?DZReewZLbOOGbixqpY)t9p1
HWUYDD>^<>rZxdzx=2=_+0n9RcKLqUxSKGO(9HgyWzzbYDU<l;3Rz?JKUT<=ouIj-D_*?>M*csv!u_rMF%xl6l+;<06sfHLCU1L2W}I}8St(nzqy
j1Ui;L6Yt|bEuXM*k-W0G#h4Vdz-fhc>pb=>;cGRz;v=AH89J*4Dg-ORbN`aH0Ga~ViZ0IC~*{?^e-Ok6L|Sjy~{EibN>M470IHW_<v?F2V3;9mc
x=-ta)v1L)S$8DWoES-|@onr7U?#<KD3G$+Qv<>U`kqD)Xc`jd6?F%*KTufzeXyLmV!ZA~4is@a2et4pz31wi`L-||xU+QreXJ$-Y%M?+^jiAp^V
2k7K(HGodf0c|0wn>iJD%=j)MY)5*!2@KqKmMN+b#W>TLM~;PZtSpROMeUdmA?}Rva&_vUeb2){mAF*X<BzYhlB;nP_uCZa(kbjG|YDT`5`UVv1-
)HKrOQZM`lqTMcE}LB%oI2C#m1iTno^*46Yr3q*#DbR}h-E0aK3;lwhnWT#gY)-3i3YUqOH$V7!~a9us1~Y-HWutx>dY&W38r+RnQpo{r$e#wzLV
nt$`nhwzf2*f3G(wN$0uCl+@qcnnyIPkEsx9t<+3afK2{&|u<EB&-pLJFQEDjc9S|2)XkB_*@0tT8n9)Kt=-+hYz?r{sfq?y|WWYBYwgmQ}*2Qxg
S8u3BWc1PMU#sE*4v`#v-Vg2jOo~Oh01rb~+bl$`?2zxip=*A50AXM11YUS#%W;bh0Dm$$;IP(f8j_K2?&pl+bhe7kOqN26|HxGe^(+SBt6@z~+V
>rU>3N?p>Tgw>%PMZN31H{6O$rz-DYM^5$X6DroqSs|p5ueigC&Q)!M1$nG=&30ll~X@R+cHBBI?{vh^G+TQv%AO8S>q9%2$icmO#y+441F;YZA+
71xye@KHPVDO((S{cXv?RVc=0(EqS1DmA~<pYEn{Cc0|p(+!w{S=bIRuS?Jz^U6(V9%<PDT8BnTlb~_8!JfP2_<I0EKl3Y0a&Y8#DAdPoro8G_+4
)E@XT9L5&9lp-AV@Df%v(Qp${>hK$d{hWO(Qfm;(yeShPya5HaYX2+s76r*d$kg5%Ez(j9q%*s>WKbR?%O@$ykf<KXprINw2_cpvy*5Wy{mgO{5j
at`zvgF`RPtrXq{d?#w#d8_Jb9pX43m0a>t0yDqx-G^R-$er&3d^AC*tpj8uAo<x+l6eim@f&<wgW}c8VD;>%^kg~;oqPFv$APa}Cnl+6$8YmiBd
-uo#(^?pJ$M*$A;$pT1c0J<5B7QilMJ%DKTG{s!^cff+>8Qw`FY%*{3nSqCFv=ks(2x>x-k=*eSmxT6X$0MVGaTWEF;mIF`lAw7b$t$3X)Vkby5!
6-o1#>TaOSs0&vcShRYLLD&hd{#0cZc&M60ASc=S&vSrKoXq?MbxE4iI=LUF2<CwLMCLDl{Vi1SDm3yBj2<W;5^E8rMuThdZfosY^`CYBJyF)~_>
E)lm<&zY^RU+rH6^48{ar8A{^XJg~7wNhItdnwdKa{-XMBfsb4Kwwr=kPdP>qJjN-k9<JSpfZsDCS<{;p7d#id+;U9&>x2dm;bGkX$vwC}VXZC$=
QucNcczBWE;@serxDd^o<?L^EO{KU0HyFJ^Jzy%>iVPR+{(JKyt2;=bZXUI7{Ylr<il{SFdliYHpp{(cM*k~r2oi$w-v@3*!zP6#`}?8!pxT_iNW
L=B+OGGW}RI^{WxH(+PcXgYoj#mFe$_VGDFZcfD;>)=hlfVci+##I-?ko4KYwL0Y7eu76|!s}3Aeir-M=iuYT5E2h~Wfij>Wn+<}d4M(Vfkz6+V+
Y_5T0rD3du<z+km5x~+7z^BR)gAI;}c3J9|JsJ2N6c_CKp))DMmd4G4m80c2>#S)6s5plHsL~?3$_wVcj#i^T0EnAR7~-Yk<r~x#AGH{)HG^1a{}
<8M6DyUhkm)2I$K{k~stJ&f_CLk-h4JLoFXL<Lm_M@qX{)od7j=iTL1xih|=hurCUiV3`F})g#GHqP);j^fk3FOGEOq0pQ*|tTT~c@TLi&F%k|lB
i<Sd$h$5uYq>vaCGv|7cqqdH-4g}$@d4@MGR0vBN>bwDBu8()C+0f9k*4X=daJ`HXuT}$q}8c}J*0ZMhf<t8(2B=OcC@YXK8uRnS<;8Ahzp2a`z#
Y~bKKdF<b}?3g9eaAatdWSPqTsRQsB*g8dEDU&w-3L)8wkg{Q-07$qlA^x&>>>fE2F~v!C!g^9p#3X#oR|Z!vTwshvfJDcf5jCV5FMZoekdq>C`c
;gHZZO?==7dzV1qFDAupoaME3+!YzA)4>}CoS!}!U8KsfXYF?K(hXv5wA^w`Pf~Im@yr&;7bR_<%FpW<mZqactXk^6QkI~Rr$0sVW+s+zmpT}W1&
Lt!VwU9C2%z(H@iwm<UP-(Sxtu-9TiviLnuDvAAUUru`s>NsO!$=VW#w0~S=Qvp!PD93;*G?4CWOxBTMmIUWl^m6=kAB&)`jPIe9;5sjFffSVtzb
|p#wU0H7gCXJ;ADO2=Kwbxg32`@E!{{=5um!JEmDm9#X0tIAgs3rCpbK_(d#WV@xOBAXDkb%6k;>ED$R?WY%S>2`<~DnH$BMZrlNf59A3-G2^CSb
z&3@w5hzRTq0K02uFQ8QGAmuWjA}RM;%bNIf$Oi_w<}cg&)%@kfgScOUV!V5W;+K={Y>Uflt>%2aTAz%qAv`s3T3trCD$j(aD@NJ?F$n&&9p>reN
MZR59bvbNu*NU`8e(uRoOE_fYT2B$%`mBY_XgMI0UkQg>&(hf*v)LRw-e_pg*4s8}tJHWy>Qu#I#C{g?@&i;0bP4Jmy`p_RZZHDB?myzYwBuHz$q
NQSMikiTOmb2$cfZ(e|S=Ky#dC64dOs`QQ~>=Tn#+7|EQeOGX8KMQvk<J0>HsWb6ZFo-npZBKS1$y1V>Nr=oHD_@Ue27S$892YwV*lI5JE&uJABj
Fy;lY39Ke|irzA-vu3DR>ijH+lu<XUIanwP((vbQjt+5ZcPY{i*2Y4CMJHF>VUQPkWeN<$?1qf_x;Ch}R17kEBiV;i+~mH5>{18N>5IlK8bOalxV
2AK>+^Y&rwA{UEkG3*(yc_OECyW8<uDYErq5)TDtpaG$sDGGT45IWeFrU}*65H-~GFV08nC4_OyY!#(&T+LDco9S+?hYZ->4rT-PjZ5Qfj3J88zR
&ta6e-7(TIl+`20{iGePA`|#zgzA{AeiEop<^7RxFbLGJ<E`Ba^krWd_E&tNOGb$^!O0MY5+$!;fb%g2kRi7)~_BlIIR;eHZ$#wL7tfkzMgB?>I2
{r|4(sawob*(2<3AiZX@&-NuaBc1J`hhNYW74Lp;wo6*^1?)^|ri2s098(Z>cQuhnueAcvbA6yM=lr+fb_2(2e#u(M=ST|96}*4XDm6qlYDK~5_u
&MtyD`o6Dd@ojQMOr%lk?}t$L8i3&^))qSAz_CGZNGzfdGFk#HH+V?7Oew-B5erLH8&hoskHv}sT`ZuG<w+KScw_oI2xWR4P2Mo7gtWsjxD6tC$x
U56Z3rF)I7qLSMj&*|fX)qAOmp@i;5iFu$VV~cUz@y^a=wOe@n-{ymORdJP#*ypJqBFw0<p>tYF0w}W(fSARDnFO5I)RYpm9D4nErtzdyP=Hfs`w
8=s$|0-$^P>v11RVyDrn*Ij~64{r_ls@3<<i?tA#N_nDbHcW$GJz4w}Ej7ikQ5>ss{5=c=<LSjNR#1b^$<au)Gy%zxmks>Hfy3!S-3(^rmRH_I97
DPaK&*AyK{}7{anK@<ewa(dlEjfQ_H6+z?<hB_XB;zN3!M5+16tZz!3<nWglo88#k9Xz%CZt6}F1#&vdEqD7CThoz<(&&*Xf9@cB-E*d;2+8P739
f2Ry*)P_eSjg4X*x*WrnJjDgbL5TM{|UECMdv2%;Cl`2r;MhB!o#ZSZ4+95ve869}J+53V3_TLiZ>{GGcXh3mFLl^~0-5~~(N-Ufbro%;IjKWKD?
h9aITv<5|Y8X85V@tFBk34T2ShW^9TYzfSm=}aKV0x2wRQGrv50Htn794KuF^hR(_q${e4&ZQH87fmMKYiJ@t@%anRB<b%NX}g36GsUh*(fCw882
YNDaBGm;H^Gku_c<<s?(UjYknZhNyI(+Kj}JwPwK>N)fFgxl`#ywmoZUP!yor>2B-$=9&Q1lL>}pOiro+GZRPN@B7Jj;h*;lYbesMb9pAYA*(O^6
q=)z?l91t=BtaurM=z3x1;R9~~(=oUaM^o`b8YAAtdM{2KDdkNmTEpgV<&iQm%mYZZD=1z%@}>-q--;pNQ$@cSAjux^^3Pb&A%LqIZhkB{1dA+-O
txR!?}4npF*KKBoi8wG4bWM_iPs<Lo87kMaZm*j^sk!TfH;H-==%|lgbVOA0$BYzjN7BE=*DF47BnA%>{bxVy|`a<mcZ#k&M?$oZr<>XI&ZGp)en
BHRFQ35wHz;6l1iB(#+fsBG?GpHj^%qeZ#U57EwZ?&M@BvtM%AjC(`e~nh|No6DYM19V=D7Ad&t>ec}o7^?7xukCeIv>Ms=WU0W>Xv`xJyx2xI<4
O_)dEbNVbLzJNoi0*nq5&S4*np8+m-Jw`<$Gt&AwW(K*oA87pH9!`PsFYwl<;AJA*vjfp}qj}$Q;<9*piybkKtp#!#AZR8wyn*cj0QEcZOfcPQ<|
N>IZ0i82@DXR(9>W7or7)OF;9(b%#shFESAtLu91n@U{^Fk(^dZbr8qru>83M6+H=jb8)Ddw^3l?-$5?1`&WreKQzu^wSo<mTujodI53tsXTtazp
TEC_urggo^}Oj{+lJIh;Kd=ruY?sU_9>H{QO1@v?H-ks8YJXW_EoGHW~zK4_jdO@uO%A7^9`{mLj_V0l8r+oQ5@Jb}&t%sZ?^BrfZ2iHx=Er}HS6
Vb7RSYE%x8X&OKUV=0=HkTpRTn2fk-7GD*F0r~<#i30B&#ZR;^oXVb?+2D&jxj^8Xf21&Hp(5(OUGW$f?zrUVRc0EtdN~tB4)pRBIW|6&DYSX*&C
!{XPS~GJ54g~uyg7wGOg&7<_DD<Mpi?GM1tiwu~q)~9jxb=L!OU@8@Pzz5r;6K;s#~#?Em1En#;KW!sQvFeGG5r@`YgilW>l5OP`$>(!xO+0o&Vz
i!y?Yx1}5RrE5^-NXWoeuJ*t1grfI5wUivvcc&-;uKtJvPN3`WBS7Q{FbDtjtds`EoC!+-%-IG84zacX$X^5bH`PFKBvbo<!pjn~l7ej31IdImji
G!gRNqB0KS|u4KO3L;!>ngFdE(y$@-fk%Iu^D+nJo)i%a3d!8IeFJ7E`{6<l%fe55wg+B}PYH{u1}J9RM$Z^iNaYxhs-083@b7>b0WH7Ui7*<&M<
FaOrhOn8$bNk<_)&^1Ti-Yj9YpaQTBzC<Q)jy)<+VcQ}3uH)>I8$fH1x(=@G-yHCTq+1U97J~#)YasmX;55$l|A6%UQr5nY8X%KEoZiIp=)qyU@R
KTd)gw?PKmn5*81u_1Fv{{n4OOyrpg6jHHVSC40<jL3gC2>&lDHELfRUBX;ouDvRfT7t?_b(qtS;>p_*nS9WzabCR(6SWnWpE_=O>}$$Qp^o7Wt4
EFfpFI0`p9I!pEPoCI)maTx`9LYLrO3Yv5qo)z5^Jp^ZW~f<>a0WuFps7H^k5msS=tlF=67VWz#WY3zqq@76+_cjN>3HUm!knfZZhmUOp}8yxchH
t(f~J7H^laFg8$6;K2c8M&1-VP6`%`$5R@;44)POyG?`ByCJ>}#OwraPxQO<`zkric#1NcJ>tj{y)X0Vugc3NI%Q6TJS+yR>;dlF=Zbob_~-(+SG
#XU_CBU`r|kGpDj$TsFG{#MQ!s87`hEkkzo<*1xjp$)p!N=@c3vSXo=18W*f@(6ZIrtNqT<@uhZ<*+vw!F|r;q_?SwymIfHc(ux$Om_vo~i-3H79
5WVA}8Q5mBuR8U0&x8o<1_T<mJ5XK4#X3!83{T{H+y1s?t)l%G_`T^Pu%Ax!*C8;|hjRqTs9q?c-I1bXl^)}SKAu!YWQZ+F3i;CTFLl<6^%OQadN
c|~<<lo_CHHyAjdOx>M69WEG7OxRI@2U=T?1B0oP@J_!d|m|D_X`Fug`t}O#a3L3B~Dl}DP_~k^CfRRNcx-ad4d?WTUP#_*x@2Gjgp{iz0{qEe2+
CpvR=v{6!ET=;&}>Z78rtj#FxCs5~!LB<MW_B5YfMf;Lt_jOBPCf9oQ>UJcWV(%8FL=r_xcp?n5k3)dJrn!HaDQhaR=LeI}6PMhXhQ<=DyMOD9ek
d<#xH&<%W1#k#NYlCPYdLzp{0Lz3_nGkAtpp7|fM9zlPK9JQM<*?7{MJNT56ORz=E8Wxxlr@5aO@crft-NMC<-2HPj<@ixvDiMD@vG@PXvm{cc%Q
GE<v2_Y-Cp1r`F|kewxtD3ku$0x&|I5ik(!CUYr%B=UVA&BZp;Ln#Vr~$U{Oe?Asf|A`R%I)WwZFmonPXOo)z-qH(ZkR)iqO-@tRo;c2n6@9MMpO
ZDS8AF-z#Ejv;vu`%;hAGjARhv{I}RME?W2^wv6z?mGgw$|4QKr7DF_rX?-aa>Z2QO958Jw4q0eY{PCEhF{DsDRCY_jTE$^x3tUW=vDAJveYQ~S0
b-1&%(CeiR$Y)mnh)UF*CG1@;-1cl{*?;L`y&!uIDrjagyd*x!tV#U&jQP{IXos&@KvaT<6|H-y%em9$`H0fdcQ)<JIDX&TL8rSBx7yIM(-ewxQl
oz3gp$kQ;t_%<S;UTlP1n^Cxh3CO)+pHmzM|m%dH#-QM$TH3+Eq+^h*e*g$i#$E84UMLf;1WP4e{9pcwqaBJ&*z-U&Cp8gFia8^J)@-^RQT#ln2D
y-3Y<N_?a)@!bK{TQU0yLdfQ63^Esb5ODef>%uA6(Sc+;z?(BveW%3=7@xboDh7_am!Z&SB8Gmweei3p7v)d)kY1cI__Z=lAzpIT+ul5aQpvc0?k
X;Go>1T=C<E*%=Jo~%IXG!L<nRonfSZcF6t%h?ls&cs{j`;aH=1xyuw0%KPNt|y<3Zid9Qsxdc9~SK1<%b2FUnTZL}<~)!5R*-EGhQlNbU{@SPf}
Kh&CUJwkgECoy=-kQ4J@im#O$lcOW@5E}!3mZn}_dj9xn8ovYlQf@xC!G?mLzDMuf&C7oNtu<P1yE1te14SV6FK;_<N+u+>H`K5C;d8xQJSG~6Bm
pxgFB_F}ysm8$D+#+cUbWVegQ#@Bb1^te|`L(J(e{~Zq(_`I>6uMT<#$hKQ-EWd%H&8@4f{B-)+en1EG+u7KP^<~iF&^AE>yjRp{sx!k<HJQ_W`x
|h=}mp+GT`<mxw!#-%IJ#yNDNzK{z~MN)(D=-D6f7;bYwOL6_<%|`tQqqXKJw~2#yp#<2B=9qIuf^d0_%58k8bUm|D2us-W0~xm8T|gcO{@L0R5=
@M<Y|pGEH4H#pc#!y3CI%IXK^ym2_q2(LDPypdA-%x7>k2h`!a4!ueOK5`15<U^#8Bsf;N1H7gvDSgty#3`^Wv?e&V7P^NJBYlAzPXIBuP_VpB8E
~%wc76=y@2DJ1DeB3Dllk9^m%C(Is0~;AY1>bk*($mJmSeFRc)n5T;mn_m`&7K111Fjk@~o#|b?!H*nib*{FzMH}5$60gfLd|*24Arust4pjuBf;
<gi}2}hbQ~Q$GKqSp*MAyqK<*Lb-N?U_O>WgRc<0(b)1Tw7JJzcWtKn^zTi%!g6i=(@_y|poDzA0yK_uUsV>_7E3Z?Ks7+#d5xE9ucT4HTpdY+hC
!A*1kNB{iQeLC*h0D@4bgWED!(dsiVpsDtdG6d9NhnW!O^n^TtK13KXBupGxC^SYGQmFzSH3uMs38}Gt9Be}mqE!xAkAyV&T{%baV4zEQeTTVw`!
qe9n%2a>$GugWH}f+>n|T&sRi$3u%Oh%i)K2C0qylk$bRACOflplTE3jCJ7fz@K+{+YPj2h#cWH>d8WKN7PcI-*X&@GK)16c61r}~*hCPSAZslY)
dYU#Z=;lt*LUavha%r8O|C?|r4bUY3^i%g*bQN+WTZ3Na^3W0xJ;XM4!$IN<b#734@410oj{q_JKALs^q@O+&^L8^83yh+hng(Wzt4hQAXJ{Ev54
!fJ1v7_lN%+j!71j8g(^H%>T*ql~I7)Undbt?;gW_Hi9?EY5q1RZ5zXIaRH53d7GY7hF4;NYJ#|@)aHlmp{4?I%-qbB_k|L2|cibRzb+%h<;#so?
{na)bvfn%cwu&J3St}-K~i8oHVSAjU`sM+!itp-~`y2HA9a&FLZKJ&8{1}|_FYbPrnZ)jeieilqj{gY59a3hwlmj&$<hqvsmSVd|n?aSDP7gs4Bp
TyGj>f#)NHz=7NJ||P(J}ujId$E$@W_9Ui<(LSApW`@<+Y`<pdS~<7(?8R%*`O$RAHt95rVHxuF)XB!jXyUNYPaFwzS)_xRGDgYNCvjkP0lS_cK4
HA)+_agc&U1>#(t(4I0i;fFQc+;_S^*Ju2W}GzxE*=@mW$rENHxAz$D<GsrLKOW}z(D2gI@Z8GDAgg?46|v*UE^0-tcZuDz~~G!+8$Nlqwes%rsU
T7hf$9;#jw%QLwO@Y%8IjH&3)4#iT2SXEUazbA2#bg5OCdT#+~mejG&*-+gAvwAN=dgdu#3B)=W)s0MY>B3FUw8M11`+1#uprgb^^D_H7`IMwtiY
70aQGqSYj?_~}#*=R!$+)N$Qamp-&cWvkG<J6KKTj2cBGQ33Nq8ii8j#9kpdD(QQ@MjQ4hE;HG58NnK@gqr?pwNdp&^o!+x({VHYZNj5<^)>1`cR
i!ss(6RKp)Hrs&jl%Z{9}(wt7CVdVKIUGQY9s*$E?1Gx67!m)urnDsfjE)pxdc<?9&b<mJt8E`;eP2<_KtN7;xueflQ`z1?~E#_O-C?8j_W)d&33
VK@_^hQg+0-E{8Y1}dt?o1OKud0ro`%FFI3P-XGc&8YUu7;CgKFJtQd!qO-k1np{o5G*@G+`&0$?Hpm<CPy{{uHU$nw&h}17c4uoVdfu8_p}NMz=
~q59m8M7SNzMz%+M!dnxlP?3OAv#2d{UQ5iIUW97423NzV$As;lXAKLmg=(R^>f09i9;YyWl8SL@$B|^3*>d^mk*HeKHT_=og$BS1G3Mk<i??QRR
b$<6X{*9hi_*|=2UgJsE%z5V>=+qBn6JmWDr?f25yO9AHe+tAV=H=P^0QNO-#PupsrES#QU4!+<F)<C~;p4dd;Y`)_MAR*=B1+pS2Fab|`w`XL=j
^ESC6l6}Kf3qK*0u3J@A5WU)qrAn0Ix;cU0OJOmrRzs?Rs<yNT%-E20Jtxu}3a?qs)62KJ%u##S_5cElk!CFR>j;pU^mZ<DB?oiu1Mjb<~6?X{VD
rOW@2_%=}4eQ(*5+#LkZ(_l8XLOpxl~>09V%3o8FLVml|@{1Ub6#mZldy^WUBXD}W%QPupZ+i9S9)<KLPhJniEGrgjfQmHQ<qC+cBqeQG~jY!9n#
)*gUeZ0|>>z_*OIk2Hj{D1E@*^GIK`Gobb)}1gDEk0*DQqAA|KOHW&Syr}dCHlBp%+H0x5gYX5X@m)=qHo?>1X}b=r9V44R@Y8yVOSdB@=V1M11*
HRG3w9i%b$d>-o-wib^p=8H1c3}-G+&saO;oR7uTu>%#1Rxg5)NsLX*KDtpj%0kAl>kibCz4X=j=N($;d!{Uqgg?v6$Zj*)L4b(}P?fOH*lS;<^2
>h4h1w~)Dc;OVz8<`Yu87?`2Rv(vn2JB4WXVweDxbMg8;0H=2#ixQZ7-wG4!;F>OYCIYj)*f(`muEp-?y<&TuOsbkOKX18FSPQJYTF2Fcmj->0&n
#J|c8n)`TDQwvSHZ(Rvh21WY<F9t)D{EW&=I03e+v|3k5dFOe(7}o6g0{%0^;ETnrKJl13%%*Ho{q6J!$sP5&^qX!vSApf>d~9S)lHr*!P4mnfk>
UFd2=2W$|C^y0&mti>?^w3sn&O<`mCGvtmYZ(rM+$Y0%u+w%^SIFdaC@w;&_|h0){qREMMNDO?8O#lU4Bl?KvfCu@zxdw&_7{|~zS!c0<R-sY--P
ULOAhK>{vQnrh}nZ$@4@Pvh_I7b&yxc`cyJ4EI;bN4uO&SlmZMp<voZ<;BUyYfv?_s(?ZxtfHX-*_Ed(qnAo?TzRsfnO`H^uGXHqMDCr;J8MOCZi
wCgI^#?r0n$ZWr9ts(76GDnay+!$T<5;a;~+MCga1*yyQs8W=*jpF`f7agN{O<7Gwb-AYR@G*A0Y@)nfAi9?bWrtmrO~yB+{T)&!EDgV=W*^KVYN
x(vbj*EI1L@W-c1H20%H9lFcZs~bs^KPbYZfV=V-G&kGeQ2#6;*dNtr+2T(B*y@>Dnowww8L_l6i|6nvJQ8cbdu&0!KosxHo%D$5g&2x495yN{kB
Q7_B-9Qq>PJ!8eGR1Q)mBw2(e*45?Xq!*UH@xF>bRr+@u<EnJ92%!rqq;fCDsOQTS-6v(HLmCT4wGM%v=pF^>CAB9+ewjsv%2|d0T<=DzWsx^Pi-
m@vxtuDz)aArl+Ph3O;cEuT)sY>v;dg_Z*iq1%$`JAdhuJvH#%q+STMCU1+6;guZNmhmu%V4w{mKe5e<2rSp&}+YT%xi3=398L&O@OI7F=p^sqiX
(Hyo4x^i=)w|N@{mu3>)0D$M>pfJ@tG^G%*M3`0$-$mjBY1H@>{vIW)=YDHY9-XSBGhT{p&=Lk+oV`z++o4p9e{Q1zTC;hoAI`f=*npZ-G&7p)H;
LQW{J#xF}8dncD}E;H;wPG!2C@bZ4VeX=Wvs?FLx!9v=o9h@|Xu4csT-zQE(}xKx&qVadogayBy}YsP(P;z_{@&ERVhndxwiS(f4h5SPWu>9jMc+
K{hIp^4G+8Cg1j$)vS-qn3Tk?g!^F#>9<gLWNt9b$>X%3zRkSS5)POb6rpe`AK>Dr`0y9Ssr6!<H5`4eQjf-i(b;ctpa!ALiO3#LfvQ88xl7UZC5
C^E-CMY%ZKPFCd=<c1R&OCm%Y~dE6dTQqeReFTSi`ve4KZM<<hlx)RO<fE#K8a<fFx1qT&(b0ZtSfTT~?^$#(}H-MN^kVEM6>yTN6y-L~(VeSdj^
)Wpm~SxN)Xk1$1BxQEN{)e<g891VOtU>mTz_7D!0*N2GXz*xgQk^RJ;%?4Brk_JZOO>!f4G!C3KtGjIP}{_wE=nVl!^Z4|qh!u@D3nA=*&>$^bT^
N+(1ztWGnMZeYVt>cd$f%43eBZ;eIDRG?W#(Mb}JRhMeH?osi*>EQ_WTJf&9Qi+)YcCygYkbVQ+Z_E+;a5w)yCn}#4yA(V?*-2wFdG!NFT!z0N%`
z;Exux<gfD;8lF(726)(Twsy6sv1L54SIG%|*J%XZorFu|idFumR=VJJv{av{GI^Qvyb9e(CCA9;9TPAYNa$(|qs9y+G8_B&4LOi<wJpWXM#S&xN
Kn_^<j}MCF1|;_%^}Qfaj5%<7J%zP?^R_!Ap>pEgb(wTA<V10M^WKp+?!+WP75l?<56SrUc9HcRmCcwpREiZ)zK%SwCc^C+Ano&IHTE3zdLZ|Na)
Rt^nBKY4ID9`;hoYumkMF7_B=Vr{7?aFwF2TK>)5M5XkR~oml<ggiCnQJI-27ghufqlGR{0KtiLVWr8nIjV{s3?6XAjF8_EGTn82<kbnVWESpBSm
57r23cDc2qTk9iFzv~9rK%gHUC*tHSxF;uY@74ZJuIB6w#e=WwDD&y^dMC%GSJ3(>(Hk#b+R&seV(xeuPO)>0O;buN?cSQ`i1emc!UX><HwlSGpS
c@I9Y5jWYnrtvBTQv2-0unYyon_bv0Y~A<D+<2=bGHfOx+JpzbTfj`++NPwkt$;WPH%y#-Q-FLkXSkC_)zhjn0Xp%Qs$H3eolQmku$rkE2{>~??S
<6F0oaSu~1Z0wxU`8T1Z%dr_{pu?<CljlVv&srUn4UW`evpfj(K#X0vXE=E?;^nv6)#eNg0i@ps|&=L!d!Q9ON7_xx1W;bciaxoCl+?=hJB%pgxs
V49gSr&~~zUx0&tv+-&c!q6g&oNo|6-`q)>6}r0vI;N9bYGv?hRj?~qc5dd{1<YBi$Yt%ytg~xG&oXZ_shg*^b)<X2_U&VrmY~0=Xl2*qrO!Car~
i=7&()!A+yL~96Wv(mL-~T0$;E^dEsirxMRSf8V?NVj&_`N%U8165gI9{6EZHj#n5qK4)X(|VH2-~g@jllxW0v*1+ed8$)rcREj2~5Q2|PFkgYuO
f;m77^`fFs{a|NL}0Av)xz#}^li*=MOrzq>MC+HZ(L&Q>{VWafY3-_LVTX3P9FJ+6AMhrbda93FbtnW)e^DJRj8f!#xY3KIVOY)M#O8ZrES5ZGBh
})C3N;>}t<=SsaO9Rddw`hXVAtJ^R<=MBT=)KY{Ca!z7k(qrQJe2Y~I5>cQ7z1>7f?-$1O_X)KrAmJQ%A%=|X$|@*0bm;X$Ncsz+?&w_Yki-AdD2
E<L~i&ziL^m3&EYk`r4|w4fg^xj94KOBQb7{Mo6p+8*u@PXX%%VM#9dep7q=*VR`ESvfWdE)W>;RiXA4I0k%Yu`p?K|mjaw1uJ_!P|>S&l(7s8u#
mq?nJIg)z>Xo7=<Z;Mr2{Oj|p{?S5yJJ$twRN%S^?iL|eO^5ly511TAA=zQPUC&EhSu|MLG@)hmAi<$dqH!r#nLWysaj9D5%3BDjqg0`!LLsZI1-
x?!q?fFNvi>fbYj-II&9Gp*#+&(4+^VODckFj9`1|0Y2b3nAIfv4zC^XOgj^yT}Ciz3j_FcNb=*lk0A_H(b6PW;@%~C$_8A#og^g~}Ifkns-Fw};
kh1*WU+xNjDLSs1Y!aaqE>DYHvO0i)*YuCt;;eDDg`l}}DDck5^V7fn&d5hEu^bw|M;b|EC`?8<3(z7(Uv$La)OqT8iyC9?;1ve{bu|;tG7;hvKI
9E(qcXQ<vV0Xpn+5jYeG32vjt9PJfgig~ow5Fkz3Hznz0K7^7F=4aG`E*`6Hiew|k+9l>v6lcHZ*a}ip>L*oFbj<HR)e1x4GtP`SPD;7d=Ld7twx
IG`MmpX7~V*dXyiDx9^579pi8>n2fix%MCSDsdjEpmP6(x+@g9GRnO>lKe}+-%dNKUSLdsi>8owbvcEGhIgSzDk8fGw2lR^h#dUeM9+pE6K61kq=
_zUln^S1!n&cHO+PtENo9eRnqlGTf#mi}=<2VZ{34J~4lnPIwccB**8o0vMi2E(G%{H-GU6UFsTvj6lCB;j*9Si;4B)U9;r9?z3H7nphJ%W~h;MB
GNH_x}z$t(b1zPUroRFPJqillfUqpA=cS76}%YtgxgDNrV$(=wpC0dgyi%5=|jTfsHz1vgyIxCF<xgP_%x0(B5`Z<bVs1$xo{$wO<3>K^{2>=8<%
@S}%p3J#gwR^l?E9%mflK9ZEKGnTddD2Ss-Sb2_GG*kA>(wvo(YAWeNBmRRGju}er`DhTnjN$^2M*kLO_eW_@P<%Ah4{HonW3T2RS2$R1Q8<tHTI
$0D&qT%U_aM)wB{)9h$3Ey27vFSk4zLyVgl1kj+&qg|5S53fo6~y?mOL8q(C&H1z?;v^}iHrwD%bQ29zpFm~nHFyR=VYn_ikbWVtjPq0=bS&UY+&
lyRz=&SWY*AhZWe`EN3C+}K=PF+jG#$4)RYce4Qj>Ca((Ul<xSk7?nV&OS3}n8e5`?3^w;;fOLW~0q0%4tiLGJ^t80&|mQ8{eW;b-w?=3O#OZq17
GutZckY~R~YBe~pc(Pz9d>LdvB1B6AD=Q#;)c|}wCuMtxN3O5Xc--grKXn1D3q_>cL^HIQiPdwhJD}zsN)GIDn%yEb%oV+=ID>~3bdx=~@;|j5Eu
3+~KV9UCHZ59S*@+Ws%=?f}nl5_gXbx*vfz4w6<_xIjplKzHye9R3Z(jWxxzz>uQjb)<0bSpc7ybmI&j3_aa$E-ui1`cU4|DJcbJfT&A-y_ueONy
ET)1`<6y4Y1@b#M@@7pJhrE!)OZ$iOlVDk2vzmoQY5b>`RKAk>Ql*}Ua6p^(o(?ppcuA2{ey2N`eR7_EqzHzi+p8B>U9*R+OwMxi-Q&VG$$9nq-g
uRJn9G=_2$}F_tC%5!CjN11(uM|*Z_!7&iO{C&JUCX7Q7$|0<k1=TV^c-Ms8j3!F+@I+R#l`i<hA5S*cnS*Z7~%Mf*Oh6v@#HC$_%M+5zh{9}Wdc
g0%#OE|^?av%O_@#u1%6rivs$;M(d|Vih*c|F=OWNOij+1twj-un!DD+Gp_~yKPvK-qOfwBrjx_+crenZOWVM7$^?r1e#--mOX)eT6!=!F$#p{sz
hgcV?sf2zti9d&U!5MT*_CW4j@@k>%<wxMMo|L|$s<6eqc25XcFT?=@ba_Ln)l8OBXT65!mcaElWUMU5t5}#+a=Rdh_zZwc6$q{CA;JaVo*Me!gZ
cpgrkv^k;^Q{ep6CObKsDZ91cM7??uN?p#VWf({Jiu>Wgj8qH-J0)EuSuNr?$!)E}}%i{qB%+AhTbgNRx|?XHKvDeb3nEe8xFcKFL9T{0n)v5^HB
OCk9P)A?yp>CGUR+b7c_s9-l0#nogm*5capvCPm)BWxhfDX2Z2N<SEXev8jO$xVl4KL7y{dD>UgVtApV{_Itp}#=XM`*wdA_9%>fKE>1^3`c6!<Z
m@{MrXd+TISY`d#A`IJU->Wk3u1mUx4-!{tg6z1q$r*|yhON^bOKjDlJ$847T5vUjv<Dxf>;TL>NvD>;>7e!vcG1-!h#^pe!G2m?uZa=fah`mFE5
9t>qt)hm$#!x?##QAYX<C((8B_IgbVMhd^-?rINecw(-vnU#6AX0iJ&7pMK@`bm?p1+qGQ7C2IR(Sfn3_I|6l@p#X&vny#vtgiqO^o5Ox?YvVy%N
0u^h){Wu0JC)y9hh->hZhn_Om7fBqY05k-cvxb7C%LJ-7LCQq}H9PR`RA9|01uqrQN#o7kHQ;?1nkqP^*bT9JprK^4T;BXeD}jL7=#huuM(JYVBC
st+yh)Q@ItL>~1nUk%Q9Q!sz1+_@kx#_Za{MXC75OqBLPoYhy$1(zGtl=e!o!6av5oWS29}D<Lw+XL1q`9Q`7}W1Oi2G2N91tB2FPF|s?YnPdEQG
Pb*TWouYl{eC6IQO!%7Z&Jmi@7BlJ25c;zE0AYE=b=EFhVb2^jx0=)bh<Im7|GX+wQ!o>sNHNuJG_430l`5>oIJbahjL$rAL5jqzD1bhXKh9o`}_
~8#B8KLTX(e{`{R2om1q~qOhu%(uR+t-0y9w#KxLM%BYSuo|DU?gQ1fShXw@YsYsGZp8@1Pi*ao~#3x7l1F;LDZYz^(~)IQB=Z;<MlBBsWu!~j}v
VAoE5VjX;{V=?ty+8<d33Q)d`j<w>f0SF4moZj`JaW5J?v0qxoT?W#a&WmfMJDtz}U7FWQfD*wF;?+#;PL9iyO$oo|(K0dV3pFP?uWKc2HlnYi|t
ml@h5gTf{Sjt5T=ykjp&J=bU`w_kQ5YL~n)7_2-xiS#gqhN_NUinSb>-&%O3Oe;PL^@GN3H5?2a;vVf0PbJV5|1aFWNMiwwOV^LV#9yo;6mPrJ6f
WU|-zSZK?w$v7{{_W5YcXJ>SUJF1X1}dl<3lQ-J`71pIf$i=9Qd!-W5uQHgT}1^GwFPWPlwPnR>uXP-3mp9a4wrL7X<Ll192o+Jm$CpuPh`_eL%d
NLUz@a19>QM6OTD4o}ts14eaCx@|cQJCz9IL^02+oY7J6t2JFgOgK_^AUfF}L?+@s`3GZ&6^k+;A2Fbe;;i(er+(2xfvo|hEkk|fK{p=uj(S-Na$
3R2kOw(0+J0Tfwi%+UyFYBmId`lDN0_15RV&rP!ei7Z3pQGCw@)ygFJiH2;oG;C9pW^V|d|+=nriZMu_8di`bSQoE30^HH$lQ~hT$JE60}^RaN!$
-!tFW4e)4Vu&BhVkGm|EZxW~$>>BO7>snjAvX5TiTjp05O^w*!gyk-}91wpnzcZ4@uN6O*DI;OgFz&YA-qXmH&M0dXkURtOmLEjW5`#KTtxS9!eq
6vRSb-uU)n&DcDA{)!_By&Q2q1$-9Ix26(yt!2`b!|OWJL=?Z?&}He*!QYXae)O}x!h4%!ae0Kz!B5HSXAYb}lcEF}BrQ-}n}%s3*Y_1EPa^WNb<
(}dFaY+SL4E-b$uUSq{RwBYMRYwS9;8b_ba^T<b14WdB;YZMIGD;a%MEbXfol_!17UurmS7Iu?gLw)?MqU630O%RH2e)Y>v)$<@Nynh(Lm(-O2l9
-&nnP<e;Go!s2oXXep__5mH$+G3Z?#wfNkB#T@6A7U55uNw~&a%+zl-U*A|g9I<qg6IE8DzaM+^}Ft8l3cmnuaYoyzGI3T<4Crr9uJ*NS(jB<h4u
c0EJgUl~rbT*`%1~%$e{&d-D_d)zjc7beBNz-|$2seX(8(PAj^#?ph#EwlCb<sdl@&R26xJjq2vVKHQMiRn-*xOGo@k9MfNU|M}>V@EAu5uqoi-u
l=@ZX_9f}$LnZhwKNKSF>OG0GcAcQTP)y!U5Ok}zp|aQQrfSErm6U?06%i-N}<vBHm7y3zE*48Cf!1uUVTG&q^cCO77zDxNrg1lQlkN)JxaY%f_x
?LZeNz=yob+8eC0O~L&L#1s?J!;UFhc*u`6EyC1mGIU-n&+X=qjZmncM+rymD#>mLP8MI`MXyRck-k^%`3S8-F9}jfJPkG4O3HUf7-KAKrkM9qv#
Nd@O<p+qE(HFI&YyuR@F^xh3523(3q(-9^QaXx33+(PS1^dNA-igd<chivmPZdlJw)iO?0ZKGlSg?szTOqNowUC%KK)qU{IAM>C4X*}I@XC86)s!
Z@C!xWu6TfAU1%4fkfxT?Kfv$-Dd+`4;m4S*LdQ*bWfK;!g}ble;6bq=5{(PKn$q~4ylb(->5qD7evPDl0PzMGqRS6|29&JDsFcn!QvNl*SVbz0<
lS9@*$vga=bsqeKMUl+IC7q|)ZRM{+fNu#JT!O_<lg4<5<WJG8l+MAF6f1>Fc{M{OPeD3Re|A)2WZho**-&qw=UDU)2A^L3h8imTR`UuIJFPX>?7
_9mc-kj`Zc)s0C13Q$f`BUdu6ORp95w!Rj>rBwFErP@YG6}h$dooE}A{JgvakFQ@)e@-jQGTA%{aZL)A1rhi^=4{(=YJOI3n8L?I6S@#Fb<vx9@d
EcFfaJgDfo4Dtd`BKcf^r;z`llEVCB5~S_L=Q?0LOYYW&hmyCz%kBKt`CRoBNL&pUb3u$<VDbD%67~kxu0v*#_uy~5q=xoYq$CI^^P}|P^TRH4u~
-MaJ|hwP@bXoV>h+!o(R0Y%#{_%d6l+e?rEzw?W!bDr@3ILS5K2_yOCLDe69V9{Sd~nPf6RwgS7Q-hzAlC{iIPhFKV5!cPDoZ~XG-nic=GBxv6eM
vw0eM*yF!{^N;R%U^b1`q-Ys<5UGdRt-PZUWCL1vFE)-GXn3;#VO+Qc;af+h$n?1O@eZDLs3=}y#p)!)P*dNuA2EtRCs@K4Uz2cc<)Z!>R3Ub`I+
p~v<VB>Xpr|?&|b1*ghE7ndA`wPB8=VkEnCrx7&N8Eo`*RMa=K40Nf0z#NZbZb)>UEQG^o1(7Wj<s)TiXyNcDpsw$aFa7h{%YA3CM6KPn`u{>+*8
OZPw4q+L37^@Ez>^0&Sm_qbr5I(gYF<!Gx^i%v*a##d@L&wraOC6mUjMcE!>LWemt8BdV@NOhwPd+Ka@L>EXbYy=z>6JAkH64y&FlCzT^~%2Tw1-
o*<lB@U9jH*(FR8V|m5r={pWF*O;>3v``c9KixSkgzSCJN6<`oUsrtjvlcQbLGHg!*RGkI0*_-wUqBhbiyNdt1*NETD4u_(1<#9gRvVaU`}2DGCE
5kFVx%{z-&W{Bu;UajyO2wW`zF$xF<IQ@?|}*rLsmgFS-G_9F^z*ym1}P_q1mg`fH&5H-7KB_W5h=TzHdRp{mD9|J+DMr$mW%-G75*^+WTzV+B|j
v>rEe{D3TebhSA6q`t>*MM7W|*deswowUNU23>sB$U0D;LqeYuAV$>;V3Z~7vH4Mf{@6MUnrf6WNOGU}V+;@jqq=x2ZQOv!^K~ES+eW&T?)da!*@
wqduDdm0sYAsr~>1d&41zqQv#H{I~c|-B^$E#x4K}|mCh8h~&0z^1tL*zN<L2@0|rQ`jF7TWF+^QJkRw*f!0K$a}S^FBl>_9Vw{F9pvk4jW9R2qv
(Wn+Sh;mJ-Dsrr6^iN&#9bvkP{2!;{aau(G#fo!ha#pJ2)_@<`Th9&i;$xN4>ND3_e@ULv>k7p=w|IO!IXG#<5;Yaz&33t4YXR#Vk)yZH|WO^2aU
8lUa~mWEQSOG8n?-<(!}>mW4CNt24pQo)5T;9Ay5*0;elb>95QX4o|v1Jj1Lse6{Hooiuls;<1F6=WT2@YcVWI#nI;8Gl28<D($HszDQ*evoyoo?
mJMy9x=p@#)(8+bSXF6Up@|ENcq~Bd<kznb|P?+JRl3tLIeyVd!IES}5__MKIw?asCv%{u$Vp0vVXf4b1@O$G~;GC)qH?y2n0(Nt^+fVnAN5=I*^
hdEd9tbso8iFW_tg2!V^l`YJF9azahSAWETg`OfnwIkllt(}(lzzm;mo_#wD%p{d<$5^K2ZGV_Is2_V0Q$>7-@^qt1nJx3_n!IkaC0!mfNTx1kBF
W>)2gYJ|R)T!{r>*_W;;N2vQ(}Gx&iu)TDa~^Xbgp$J&e;%~4K(13-7IqrA-T;8dXF)!G7ck;SvE&i9!N?3gT1Rd(n`@o{k!L{N>4~Pfo49f1?59
?TJU7F0M_%9If?!d+!tkXtoxe~gG*4O0`K;tF$))VI(&JFB7sh7EnwCTLKk74Q;LxkN1{5xv-!|mDSMlTeT-seu<G0DG6ea&dTIdhKez-Y+{MaJl
Q6z|ViA*l!*CXlqpz&w|s~1L4MgjNBPsE-89D;NK;=fS4|8ul^ruyPXT6j7^SDq`YB1%E4#>*&0XAv#e(#?w6R9YB%S1V>bQ#Wq&ZlYkx4+M6m6|
#rFyIQ=Vft<I6YD#L$Tv@5aR1?QfmyMxu+=udh&Aj~APTG2a*kG`$@hq&5zWhIj?`Lpns^ZeOG=`A<bsvzRG%#qMrtD=kUo=!3mF&ToI>5-KGUqv
}oR1;+Z5ULMoFy2o3qdzg;cykq&VDZsvO^(fzu>lsxPBx?50hWrKbac%gxeqg!NL)ykLAPcw8J&#{c3a*`5-IoSp^-(LA!0ze>KD()D^a9S`$t4&
`iC;S?YjI`zad1TNOOyQGym2%)=`sxqOm@ULc}pz6c&)ldGSSPA3q1`}qA&{3$OP;kl+u$Or#->N5v88pW%_{opRd9n<TWrVefc^DarAwoyOgt0T
=-z-a?PL4nTk5*24p2c_sQbHCTQ(f6VA8gLI*>JK;JFG1gd*Ah-kaZK4}?vbfbVJ!A`!9#FdIprCvU1>gS>7Yj*{vb525gV7VVnd62(_|DmJFHR%
$5BvTt0dhs)Dut0VNVSfuft-Q#+Kr=?le3)u~Y40`WUWh)HT*j>+L$6jF>Ch{P!6|%9x?&@xkdzYZ~>+SgeV(MlEq>;)TvX)^8g^tXM6cTEO>j5}
jtsvOZE3e>5q`yUY5!_2sLK(#L3&*&%vvfk->1)r_5Uby`+)FMp6T9p03m_t@)bF4%yqI38vNuG50c>&A`$5t;gR=O^5ykJas{Zab{Sf&?(VGX>o
L<+7GT=BF4non&t19ptRQLLCu=lakFw-t~Y{$po^t!T3su75VGDqVQV`eUH??MjSUlmlY<@QN->x@xMl7A<MY?TI9m)I5FrSa&{V|o8gr>P!!$A@
0$(hrd`H^zH7115bju`Vd+w1rzO+s-qST~1p82s^&V3?grH$f8k&2w1AlHdW_|^Z0$z^=cv^_W%LkxKql)nY(^H$FCJ;!~22IO+b!|HAziiB8y`k
V1Lc&~ZEk=@i8Nf>yFIfs@^*}o90WN%muN)C47Ra0K<9;U3UF8ViX@sK_0%VO*4!R2RU&GQ1h!H9n@g>;o2z<nDER!kf9-yiB4(^pLK<a$4;D9i&
RDC}dOa~h{xW1Cp&QXMJ5!?(FSC_Ryy9{q-@cg6gBsqiQFE2N^vgLn1h}R6w|HgC?E*taKU&yjD5vy+S7(PROXOVgCLK3`;czlA1{|c{$QGF|v{O
oB=F4|B=q~t?HQp%B6uPL4;LkILOApTLv*M}l`?hU#F!En@P6GT4;)t$ez@Mz!BN=|)V$I|I5AzY>iGV6tY;Gb{Sz5fJ`z4%*I`ivZ{T%%5W&GOz
5kW?Q~2W8W&|2PUx)chm2qe(6C>nGrE1FBFrnksEmI4$<kMT!qfK`YO56dSgkdk0!S!1TA!bscwcJJ_v&gk2<f0ZE}V<)O#lqExNQ8f3|W<V_>}=
}*o5zf=Xx*W3@qy)hpN88gV0H)QeuLd{$VRKQcU_}~o;`5BUcYo}P{MhalGD4knmmGZfCF#z_r&L;O4aCMwsfT7fr1iKo3(GB0YFlNrK+^JZ-jgM
L>U7javHc_1q2F>|ZyZi+bGDCjj3GlYxaiI%I>l6~WX?oE9R_KWYtWQU{lS9yLCD%m*!RQ@A9)xoE<PX021LaTy1H>g@^x!^V_z`^aBR0<DZ#ICk
uLsC2OFX-QRQaJY)CNs*-ht9N_~3QEgd#B4d2mGwGM8Gwn0u6<PsNb8B%i%zUe<#6O09HXhS|JS;7&}cTS3pu3zgN|q#^oy8m7*8nFJX2E=gXa>`
kW-N@q$(Dq`?fgU%8<)5(9qg-@Yp3pR0>$w6=^K*kjC7fJdL;Qk4Tr-9RTf->_L#H_##bRH1cuL+sG|2j>L33DO96w3B8?h{Z$soVd-@Y{0h-yp{
iG$G?;f4GJ??t-eB(Bg?W@Edvl7xeAsBeFndbDmTBb))&<8j`*M>XcmOW<Kf=f8Icfd($#>xo(N6X`;6PK@#{_@gASRZAX~?0D9rkYOL5LyGs9MH
THZiCGR~lY)z-+2lHW#SndPjgM%1hB|RuZ^X?#kd{ewL1A29F{2P3+30k(2oCyHGfBE7pPU`dn^9f3|^!P{1;ei1@GQj{F3X_j$MqJ=f?>$1aEkw
5@0|y|D&Z^x45|RuU90*d>1Rm;J34h7&9Fr)=uyDKu=rN6>Yi&ToQ_yl|+u_j1l>g~t`yz6Fs&Yuj^1*!F2aBJ8eIn(8h#8+rchA9*-aj=_e^|Cx
6TJHfiOpZi+ty%Nze=~U0fylf1)#-yjwkTS%Byh9XNJnzf}(vUmhS6IcZ$PLS}8tC?AXW7#<K))lmWX4NL&sLUxD>ZNG<-~RRpsaO4|uh6C5xd3T
89z^$T>AAY3{Ck8>wY_?kX|TN@@1El1xKGGagx7b@FNsW&pYoVu^UwE>{9AK*a-OcuJ^xg+Mx6TI}1*&<&|0`lr2K#LDx#Z<AUP~1Nz!nrcQbQ(<
uWiYB_O<?%S00!y_UjG17f1GTdtMVX1_(sA!6(hfa-ithI&M_a&0WoPd)SiHs#^iw-E+r#Zy%eX2o`3K66|iv{-?yDh`xL7dlkweHc>tf^CgAaZ#
7VC3yn$xD$w*4qgUbP7cr8AAOa4d?JJ-rP6M56Ib$rE_D%*3&dl*Us7dVSEhOBkH<|%NeXe{0gUTJ`d--G@45~Z_0u@;54DKf_k2)T>k+yJ1@3hW
96@@%G<;Y-Y~oW!P2;Q0!OZ3m7?K8@I*5U~u{ajP7d8|L{H5P2Fz?-k}Z9|5`N1Q2o+z&aa9hJp_|h0s5n>v{lE=}j<ip3fx`h-Iq$J7nixhn&CF
EpM7L4^=tF`+_hqlh}r$`a(FE-!vr`w(=KS!Qh&{<@GFpfCa#Oqq`piYeQ?x1h}FGX6ZMo4~YRpylAUp{SEMJf#fq&p8klpNVP%q4CJ6!pKtzC-S
xUfi;CD^298;IcfaCD_TQv)n1~KZyhZMLCZCQrhTJoM0;d{*tJx)YdnB_MK0=<`AzoO6_tm`JU(%Bn?$}eB2AKh;tsg>R8L)=kBboE~JQX;r<nh&
D`D6-C8knCG(LJ6%5lxVH1o6`4DVE(Fx$eh9&{=|aHlYp3nSo3P-7cjDkb-FQBRS1U16EdJy#y}If}uDR(~>E}8obXR%h`oF%dlsvJfW2w&ro1`E
J(GnvXgd8M7NJlyfl{goTQj#oMxIEtWtP@-OGlarATP7*cr6DDG@h)V2_H1Z?JDWDOw9*G$V$};Gz<$rt<~7=(yux{=azrN8zC{HtBL#=3v@;kTz
31uRa)Q3I&GK5~`UaD-(E4Ve);iBJq&dmvGA$^lL)6Uhz&jqVs3+o7JEg`eX8n*1WuelXroBL<N}l|0Y%}2V0_lsT|E6md<+Q%PMq!Fduk-R_ni(
ald27a;`xJ!*Ph0Dad?eVwL<h-c1J4{<L7xXJmN!m__J6eB@!QT`AKO&#@+rF<b7C`(i%q6TVm}6(xfe^HOctBX?ybq!D|MF!TB9bwbNNk!~3+-1
$KZw`}2Loq^c=vlblYQ5@e)ta^A!+e%J)z9~9cX<_0T{n<XIOqa%vYtAy^^|s|&G5fuaoebQE#Bvb#A>=H?wipf>tr&3v?AOXLsth2i7NFLerlDS
d0SeH2K~5p}Z75%-iCBgqdxZ8ugzgVijY~`#@?dI*KfyE4K{oIS;{nFjE0+h3fwAWrc+vnG*YEh?BjC^TZH8RUyOK`~ed7iLlhF5<C8QCPD~1Nwr
$Xr-ed{cE3=d~h7VuN^G)1Ha0t$d@pc`15NAZ3e9=uVD>Q|ni2svco`K95&w~Xr?YB3a?_N$Yc;jq(QeVZ)<vTP4ZQNJZ^pJRxHNQsISvv9q$Ta4
X$$b-_>-d0d&yAjLSudz0XX!2h>+OmLI6daEFf(u@+NpFD@m%BjT#ah;`e|n_n03;v6NAGc?-!XdihtEz7|3aPi6J=3GC+^IJtQBGut3xQb0DpE*
Q=Izg_{dkvJXRj%5sxQ=*2(YxLa~1()47{PKk%p)YBn)M-?sC)HwPCpXgK~y&U6%#(*S6k2CpvQm|c2NI}Ja2=zSi5Szmg~#QreeqJJe8^#Mf8R@
{-qngCJ{Dd~hb4icmbKJ@@e=>mB46?ps&S6+vp9#kg$iOgm`br}S2g|fe(b2l*i&tw6r{v(F;iDnbq^otIt8n3F1Tw6H4THq>uDb8LhJM%gjAuv`
VaQU0m<13Ba4Hpib<3;Z~vkxUsH^}Qk<0@|nauZR{+ZC{82gKY(uKgR{IufMEZJdSYB}8`J&dl?A46sWHZAl2tdr8W6XgY@8pRsGcHn?{h!A{P~h
VY@8GB*dXxSTTMCjjxE<24;%9;!iaiG?wuS^sp_vX9=jM6_Ku+1zd83WD8q%%$lrx(dME5NxVpvNbh!rt-;r>GXe(ym$q&i<7&|)MY6=`<`5|<7B
QhDwY}W<1{}QDoT%=W&bVpejr?W4P3VHd0LPzEgFE1ZKQJs41EqRiG<7N#nLx^t2_fx=Z4_D1je`V4g?D6<|v>n!YLc!hAE6pkV(a?Pw~oiI!EvE
%`U+CT_IRJR~!&5GLYF1Ldy)WU4nV^I}!^3Z^skPWv@8l4;D9e;h2haQyeff1uKeBU1JM}8oz><?_fSn;-vwIuK$^oB#dzdDJKA)2+7wFmVkR0H)
*UK>H=`e6`9n-(bUg{2Ws(*KUhYdCg^RWgllhN`%bugi6>9WCR2swjU2)(Dr=)TNLi~2yhn~un3?i7G%rw=pjG-g4lf-P{bnC`r?4c<fuiswOeN@
;eE?w43qU8eygx-acJXVl`vV*1Ns-Usq>~R3Gv=JQ_mRBb1FgJDP^w#?g{CpN7A`T#@`kH2t=Ls+*t&D@A`tJ58sC1v?r(5(fyypXWGA#=m%lGO)
SY_cKT@6xUk@4E7CzAx?d;@6?weQk>C%nnH|6N?RyDI5=-mBNR~?4~2I843$YR;!m6}m~Ei{I6_aIn4wS67y2|rngV%dWK7wKL4#3Nlkpz&wtAPF
Bo0c!)e|1q}G+<KOim!;5eiCB8Xw}^nJBM9l%AQn2%O}|8E($d`5pQ43lTSeCGS736)#{=LDr>0xt=<s&6b2w%Bxfw9b=YNYSKZu>I73F2D{Mb2~
s5^Z?J{T$-AAJ+=&X9_jqObh}aw5<f<mZUhy<JiQ6YKV6mC((sm8>?JX1myd>8(3^PZJpS6EL1a5$9DfIEU4Y6W_OSz??MaP^S5dV6%mb+W}23z^
b*)hkq8&Oq0K|P}JWCqn_hfP=vBlYfc@k0qfQJZiAdrVHMA3mjemi!et4(%fB#O#6eYy4EhzyItmKokAhtS5gX0wA?gQopQeg+2E7ZvN@sokSNLv
}D`NCj!Z-7xlPl`C&5$SAf>FR8O+X0|A8wN#*ip#+@j>_ha#beS=7{?J2hHktfVY*>d5(U78~5{h-5GJ#6cfAA*l69y#Gfcf^=yMffnUnXc<@$}f
h7>QMeO<J=ZW<*YNIIY>3j*?N%gI6kov-j`AhYzC#h(jcW9Q&a;wX)NjIk+yGWzj-F5ho?g$NBpU*1i`{2?h@Y*kbute&Nhr{PN{rDU><h#wF*AE
W`tbvF2l-I-n##MkcI$w(wK5#N~vLE0?j3Xy^Vl|YRi?#eyg%;X3Y2g7o`DR@;ZRhBhVP|f#*1Tiq3oQya>F(@m1U^p(GS_pLD_NBZiZ{H$qJAy5
tAv2h)QMiaY2qnVCmm7@tPsa;qEUxj-zf^<#`~)B1CaDOTy_GnqY#W-mdzi&i&Dr_RszZ#EnM5dG+^s|$7nQ<HWZ%yfGyubj~Rq0N&6{)qzn))G@
zK?${kIZrat}Ee!Ks#rSA@_>dM-G*4pQsd(OGsdqs#bmWd{lXq-tV87GM;rgvkCX--CsUvdqR!MP(B!THU6nL|gZ(tEE`6+uO+G^I#UKtPH}?;TW
-Z*TMa=ZZc)mtEFg>wWiL>s^Gq`4-mO3ANAYvb{L*#OwO|@A4zTp!0b|yqH73c9MY>muAqn)WU|?Z>{edwGj-7Oa_C+LO5WGhBSOHhdWaOu|v!m!
YMevTG##oweWREGtLnm<x5AyM7TK*+C27ZbMe<HXsaWt{tv~r9I(F5Y2Cg*+VnU6S~AEBV_+LeJy^|U5W7E}0xw5|IZ+$6-+J<G?Kv98DN0qa{0j
xnjS*WXe~^7#K;ay7C;;@QN3GSJb?_J_9lK^f!m2O$C=k3pAmLX4dol=490RX)*!7l)|4rN*@`6d|cfzSPYl?#Ko25M%1>Dpzz99kR3N>VJ!a_g7
`>iJJt4Q*5qDLRU_wE&rzw<8Z3mnIhl2_2}Rg(Ros$(s77(j`p)G3m{xky6NUl3bHe=G0YKN<xZ-(DomsQ~*{M;f}o@g+#V3S3<*@cnN|ml{Cp5H
5e`^%PWnXA*4?dY&SghcNXCjQUs?Gz0qkU*g=`tHXDTNo8>G%pX=yskDwi?T>#4i?_nkIx_H-;Qf^pt{1|LBAwKc*i&G3C5fdK$I^AW_JTh54XI(
hS^i#2_vggcUF=cz=Li2?-Sj_V@K^ebmsc&DL8%X@C)VlDJ}Gs10O$KB2uuZS$p>?=?1}1@LNLS;bl;|HtN_E^XK<m21H}ojb3ORX0J-xDTbd)Sf
?0euSmxgWa!rK6kGM0RYaM@?fYwD65|>cj+fFRoR*}lXW<y!*Qs`*~@`rI6(#r{JbxQw*JtJq%(J|*eVYB?DNqi?NI6+-;+xrT+{kkG%*KF+G)os
SzF(+d{vLZx0?FLd}<3kDdhl2UvrMxS4zpsvc20i|lG@S)<ZY>F3t?u5w_gpe?#m}<>H=J!n!C_nl2}uau-(sjnnj00t%?__{xcs=}FopV+FZuf~
lIn4kCfrbcIt&iDy`lBoYM!J$cJ&^pW1RUGIDK5xcoW3HP3CvLIqdN(%zOt`|Ao`vlbcTqF<SM5uM`O0^h5Mkh)N-<lJmSaZ;!es8xK1Do^#0sQu
7oJJHey<6nc01Je1n+g`5wedmSczBBnTi>E$l4EZV&$_SeJCn;%U$1NvL$c#o1l)=J!AH_5umN#}Yg<A?=|wD;8Id$a+sA97f?-s4ZbQ1>`#UF5`
DC4{@6(c~9_;SwwPdm7sQscA|eR-u!izVw!~{Jmv%EMR0VnlBkG^W2FzluXES1E;Pk#9^3FW7)gplnu1x(O~|WW@rG7HJ@PvrO}C5D8+fx06hH%!
<AqllWqc;HmF(8036Grdl7Jvex%&vXJFn$Q_Wr_Iu*K`0|o^zwxS}{4)DFZMjn7BV}mY!kyy58!J2_NG<dzooqbPpFBZPJ`57sF8fstSf?mRSK`e
S40!>tvJ5@o?%g*WeO{O<R6i&D*=`C0~#FcM`<tNO%R=}d;YjW+MDkrtBf<4kr?An|C`qtAQDj2I#;KboyDmF{SPN3_3@t}J&*`%;Mh=D}<5zX3!
B)>KaJ<ppvy`sQ{XZ7cF+?=d#-VUy7O^P?^^UO5kzNm|2)d+<<sS{c^0n0wfxxY!uo|Y3nwjJ0Z=lyCK`3#09pzO0*zF}p#V$O&1xN-_~vp-w<yp
FC;sOp&~n!!<=1(yRDyhe8Vj{;$-<Y<u-ke=U}-1nv@Of)^Cn}?uPa%3Y@nK;QB6+NJ<H|t7&%6&n>p-E8W&~O;uSDMMO)QvPtTvh;`brAAjP&UE
f0>Dx*K$<!9?u1i`$Py6@=`WkQbfP|JP$XF&b3TtU!RwayR4jeocT5e76yLS-(0Cu1hOWNnFA%}w-97@fV-%Nv4~eZN2q3}DIto#52$06=)H0Bpn
nTDpfq)`ebj(%ji=Gu0oH#x@1aQd$9Oxebu>c<FNJc9`?0Z7bgkuWUlCdZ8!BHu4o4V=}(ciO2vG)c*jtX0yKy{%9WZxLkaKBXreg6VSI;?<D0*j
wQ{w)2jAp!%dA^uai(n7&n2pkE0MjZYSb7aWd$>b3%t9`+w_Bc+xB{nXBW!|g_$-XOM?l_N`yD1G2N%8|ADHQusqG0KmA+Vlu<|(F@lRx9i26FyO
3>3+!4@?@-xI%yXYcL(Ffx!tGVnzs@>_etbrvN=xtcCZPU{mOeCD`r?(4Rp_lCO$gk{QmF0jZo4A!Rj|{j64ESbJD6$#y}96n2R*u_iXNTTFV~b;
eA}oBN|w>ancHY~1NC-l-$9cgV)$Uhjx)J;cr(B#$DnT`5GlgCY#i7HShd)BqjpP!T)Fn_%&q)4zxfQRGl=C2&E16k;0y<EfE1{YAg{rZ}^a^@>+
VyMkD~jC!|TFzKZ@HTN^|1bcCOm~L@(2n@4!nD(@;bPgv}?Y|S;x5CZ0<%&48irOuEbPG&&!?JplcJvLgq<~m@JrDKI2yI`hJcICIE(W;kj`pw8w
M2nYS&wNM1oBRz99YJ>sg`nv*#MAy)FR98m|&?0Zq9hT+*Dj@r4y>?=8SU(u<Z+VZ4c}Al}nD_-z9dll!0nbV!QM&xsTO^XV$USaBtA4_SwVSh2g
K6@}_eVVaeLy@fj|ZiMa3++@6=Acr|$Kg7ftPxTFJgc2c{_SFwE4u7{%G<COTge+02Mnurz^ggyni2r;fI%zhi{1}VSvS_N}kpnZ^IwskOP3QX){
&A_!wEfi1+=5Y^TA%TO;_0SX{FnOe(u7`khOD*3oLz$BAA1<r`M;A_xvn5eggj=HQpwnCkTQ839J$Ujl`TU<T?)T<HQ~0C%D#>p<q;CcXU!q!e29
w1_VHVEqB+5IGF^^*GV^$aA1X#8QA^LaV`!<YZt6<rY^16hF>dcloDFnSK;;0>>Vc|23{VS9f6UaPAxOjI8Z}&kgiUsw=(q|7D{sQm*0ejzol2?U
``^Dz1Rts;E<sc&1Kc%i;XLbHbNK}AJUrU@m!ni8R7oEtAFtigwe+T~WKx`9%knPZxgG^G8QYi=OP39!L-l>6h2Nj-u0^AgiB(!PSZKT09k0+^gX
|II=`uYKOodKyP5{(0U!Nt_%Ml^4mmP|RK9_&9C+e=h7wQq32=3>G|W7enG9!aS6qI7Bsjd@J(^b5TIv|KVtjyFY6viPW7a2Z|f%V^tOfpQeH-r-
d0=})pe8Rtn#7iXjC_`bgO8Z4{^rx}7Ne-df~G&sVNQ(ZX7ng`6kKp^TSq8Ag-%_IL)^|7|>12TCENS!H(a|bcoUe^spl&{suu;2)gw2dtBa3M^9
*>|AxGCfXvAa6wtzDZi}9Oqy-$DApXSrnWHY}lYX`+M<LKBaewT8rowf~7(5Xl*QS(Y8}^+Xq8$@zERQx-)3FOhN9&QOb_r*9`Ov{gCx5wDtjv$A
H>lD_(9^!3+hhZj&4ne7Ep+B21R<#2)cVy9n)tDlYdcn5AKH8pWh!Fx>tUZw7;^`Vp~bokdbMYKQxX+QFaV^Dczti$oRp9J+J>33?T;l!ILU)gpL
sOrpm6#)rb#G7(b;(J=WeMz4mOp)%%LLrXCbN9vd(Mn!{jzCg+s2$W`U=)PT@8)jx0wgTrDA=CqTzg6-;p-7o*xC*?l0R(Onucxe6p#B7BOsgUoo
6BSFH`4V7#HN7;kIWU6<Gk^Br7TA05WDFNkV1d4^;|8t>{cLwy%;L>tUCR^MiG7P1cUNTdzi{L=vjH7)zsqh^RSpjG-;oJV-m<MiE=Mox=dCN?vT
5KP(ROYh*~20m@}{;HIBC}dqM6yiB`E^n8)5{9PG^jnD;`AIET6#XHLv%WyODt$K3i*f!+~fEc5{4abA=?6IUsC))kLTUjVb}JkB`tG~Pa<cBxsT
uo=&T{T_Lc-ILyLT4$_(L{ku`qWs8_Q}~O+oZTIJklH%YHhEBx1439+w_f_&?<f-G?Bo1H$&uc#FZ~sKIUFygTzVahi!{h_8062v+%Cv9Vn`;U^D
yC(S3%1jDA*`YDxBr~^J^B8$q((Nu$ua+%yXb!oP_;#j=(7+JZAq0-6e#aw<qZLKB=|?p950->lpBuxX=kxaAlv)#T)jwu6eRFhPvI$D`1t94d&t
X#KPg2x>L|*g%W+BO#1GDX^4%O<%hkn{OpDf6H2=O^GorzwQfti^=v9|wUHnvZ9Gyhn6*^EFm${}u2?`bPm;%o?qVufE_4W3{&#aXCU4_##C9=<r
}RaPnB%9QAfBiiMe$Y*SjR1cHZq^?bu=p*>>i*)D*wSYTOqRl7%E%}>(Q9Z?qKYbDV;0sU(@?_(gEIYGt6w^d(I=NASApA)J|n+xNeR!=G@#f>Xu
mUhn3B$@>D|d5<ut=<8eyQb*xf5Ws3Twozlo4XSO)ATJIM`_@Zs%@D^Q~RX4b_a$NXx>dZvKI;Q_n-wu54JZMrM(>0Z_JMmWzdu@F*twD9H|0DHX
M^5i(&i6dc<(Y6J#i$GQ5ayt0oq8c2Y!-AT10i4tKh5FbAIZ5jkg$v7Dj*h}q?4<E%hE*wRqbJ&^1=i-uOY4)?Um3+48_N>F^tpI=FqA3$BRdATj
@OCoPevJ2zM?K^}Tiq8=Q;y<2j{7jDKzpqO8=>fy8EDqsinTQ80+9az+1DA+`3u-2e@IeQ76|cw|j1GtSvCe*cZ#tUszSwm>xJ`+>|`sGCEC{g>{
8YM}!7u&?EFk7$Crc#DQ{e5~*c94z0i^ZMGf;|m2#Hqvw93dcr3eP#$OD(v{hI*{6*Rr_}n{rHb0{8ha1omBKkZQVzfgWs+>-H4-*9RcQN6|i&tM
v7<_t-^nhM%y^`SUFt)<y(W#`=rSW2nCJmo_~$P;Ck~eH#DC59IMng{=U@3dbBy81w+toa@iiVNs@vYOq?a=G_{ki9@fjZfh}b`OBSLB^xA(E=|Y
-W@7IGbV{0iuf*tRE0B)LL$~h4$%c(n01Cu^#z?B<*xNahpIB@c*YA}7^hX*fsA$P)q!|?AQ@c^HFpT_h9tPxvS3CJBx@Xo;n5B0ycK6gJQ@wpUy
`yZls#DUXKGy!_W0pH+@YL6+9z5G${{5`ZCz`|{$@D^g;Q_#tob+z$FJM2-{MBQM)1DJq@A`S!J<*Nfg?)PW>x0uH7^Ms5aFgx?NBk5gWHc$zc1=
q=%{yZ`ZNtEAsCW1VihPK6x)X~*Z6!js+`nnaB;hrmSeHI$Wi!cuh9=z<uZkgJ;h_U2jO>hG%%B8Cm=*rO_zEtGJj8zjqT^$r4xtW7YBLG8ZB`o_
ED*gmFDgph+k=0jObtND=?2&3el%`{drNcC0`UdPc$`$P9su~H5yaC<^MYj~RT$ty{A|)5y-@wIZFzc@{w-Z;ap(F&z$tl8$&@3-5aM&LY7)oKtU
;>hq?b_ln-ZCUofSSL<(vL9t8D<<(DS|v)fyTl>fXq|@1_LFiqfkFI9U<xxGEsEv+gDH<d>#$i!8*LuqyhJ<fL9YJVHxJg$vnb}><stsnURh#a}r
yN>f}7m;9t#Q=p`UdPhr7jB426&+w>a*hFuU!&kJJWX?9UJ${WMIc#N0?^rq;v;bmh@A%a62VA>6k3#-ZTk|)Hw7Ira4$=bGJoXBNv)REs~$#pfU
bh#Vr_}|KMlmlKpyw&&%qQXR}KO(V_Ahs*wk@Ocy&oE%4$SKPp-+a<C_!eqg{6H-4qhI85i&zyd5|Z@<?}}Ja4{}u;KPyZ>1qo^p<z-ho#vorXB#
x-?HbUhl($|XY;ocDa7a=Jh)Ti%IBMQ95+n%EM>I#ZOlX$Fht$JuiG~Uh^(BTCfdqr}+CfLx840uFN7@+~`K_uFp*dk3wfbD`>&Mcz7B`lo|W^A(
pBUh*cx&Od)VqZZef#$mea+-kD?*P9yAZL;Wqkdpn`TgLSfDmQ}3;n3Bxk<6-xB!LU!b~fHyZ;ZSwzHl(7ImNFy~o7-JRa^x@mz0$1Xpe#xCayQd
WU={VGy7%4@hYW2uYrZt(81Pg(KQ8A=k2A%y`|RTK8C&7dg~p1)+5E@e~w|e5&gG0Q-iKTq`EH62!@2LHq*DtcL3^GBrNi#ydp5)(VE=Kj69X)lk
p_#Kjp&%MD;JVb&>+X+v|#(Y`pqnjcBZX(FF^a-L7F<{{>1nEtn@%n8S?it5nGRmNs5Rs;byJtECq5R6WbLqr8)A7!Ms=J?}<r$G#f;_ODkI4S6y
+IIL3FQ3{%eMBr>-y1B?yL=gb<7K1!iZ??2<M7~de(W`@Z3Z&%irA3KY9)FoYB@ClBx?_N_HxvONLmI$y#ob*T_DcH@GwD7&aw-LSI?N}7oU|vzg
1V1027<GNPd$Q2nU&9?q(_VX=&U^rC*8x>7RmEIDik}VgM)Kb22kJeT>Or$WoMHY%eqy0#o5tFvkUtjQm-Q_2Ed=S;7Q{?J_9<i&+qkJor>f`?DO
DNWF?99ZJWKu;fp%<v)&1rtsuq8plMBjd8oM?Su*5Zv?4xj2dZXCoXbl`am3D*LNvZylr1J$^}_;C49%I>vf=1wG@6+L{;`*cLdwg_t857#ED+P>
fUxZu}La3z!~b6ifO2f8sWwuWiKC7hC+QBwKx_QZ`Ja8w=ocM0yyIL5;tqD8!R!i4haV?k$I`(V%!iDAB=`ESR9u4VNS^2B34}_*1nCPz1~GE`(I
VLuH)~%DJRWRBK;CJ><}Z<xhbejL&#8Rv;D!ke>Fe)fmB^jkHl1%s9>}QyLxe@n>xBj;nJMwVe@ficyFU3)&;E|-j}H-^HBsBY{_YzHras~{QqlO
eUm#<_L7*oNuAY04qeRyF6MEr<^|q&2((U1G<+5Q(NL>3t&0MKcRL89<%C={imvbde<8|V4;m-Ds?hXd@A{DEjt}3V-eULBTfU&X(!@`IeH2IX|D
ercQXw%OaJ*eB4xWHH814pjGCRXDbc53ySdnu!D5Nw&VDI<S`}$CuSPRBwN6_4M->AR%imq@c-sRLyS0AwmS7G@RWZ_3)`~!XzB)1GWJY;+{<bz(
g8Aj0E0%kYz9+f~UD~Rdk1>QQ}2YA<gQna(kLX5y}`M_}RZBq9;?aVcb<iej-Ac9q{2YO1@4TPNfSbf@`hNJ|A8H*$9SDdd?FrU3?jlQp-YbhObU
YtsiI_jj6eI5Iu`ALYgHk)BN7rtejRc`|a(W8QDVUI~iu&7V`oZJ?n+ZLOt<Eveyo?(e_{lF)0mnYAI-gBFDVYAt-xAa5LY&el2PJ!d=e4`7>UY>
X)<e*tHyYrYib|lZtEb1Q=jej!_X9PK`f<Nje=+fUaIIP9`w@L0NCe3CBdj~L$-#ZV(6ChVGCC`R0jGZ$?(~?C4YvZ?cHq&YaBSTS<Pp9!ShufzJ
B$Xmg#{f)RKq#4{uHt9wNeve#<2_M~+-8VN2AnZK`kOe=08sWWnKTnKiqO#bHYt#ya|Ja;D`03^0d90XoHW7A4ndCDX4_f?c=KhkCIXMSyrS;&1!
K_9=;8?K`7AIx7$CL^O&qS^@klRTTx4bPD+d&qu%)c{8nxoPOcLgDG(0T3Q4S5n6YGMHg$Rx4oJy?AH(~TET;dL<YhXQjKzph~W9;6jIiZ>7y)y~
)uLXw!6g%?4W=v($|BKQ4D0-YCn6XOojx@8mbi^b(lp)k^v>Pk{DTx|I`Ww_Z$0*flX16~<8Thc$e&(lMPYz-pAk0J{Jopl(0YWB3)&p%6mUckYS
5Ww|cm<*0ac~0BwF{11J*uiXi;zUf<pCm|v9qF>HNl<7hBfMj*Q`c&fty|kFaaMA#O%-IyYJ6~j{xCgAYF?mHtn$h^E=64|HE#4#zbl?_B53Cvx_
JP(df4kF5lx#3RB4<x9E&wYctqorxU4gnb-z6P*k@>XVO!zrSy;``@7}-)*x!?r=(f}*C%-{`ahUR!H$zFZ{_O^(4dyQlK|W=f;6>h7%uC{%odn>
m4wD4P<|_Tye$rw5KGTJV&M*L`4-Ds5u?|_wL3r>>;cZX0AGC>WX~Y9rQi$vE^v@nsuov1nt~7~4#E^cxVS}}?^pdZ^%Jah2fm|(NXfUvqbu8W*Q
2Oo$*w^=*C(av?`_KlL2h!D6)ww@)e6<okC;m;>VGft6F=R!jp+Xoctz0F@ZzAY8pur}6F@mK*@<S;g<$F6g=97WxP`Y=izy&3=aOl-X`!{hOf2t
JA#1AEa*xAHkD}k3x~Lqq$!O=GWR9qFJIK-Ng`Do(t_fflDJOSmyVx7RU><)wvPux6d&wO51c6#91)IA=U^4xzf)Ug>px2&LNSr-+D8MoCQ(!TY!
Jnbi4K(MgsP$GygXQ(}fR1S(T#W;5izirmJPuh};&>2JRuPw1$bDWNvSk=zvjF`RAjLnK+H=NxAskk|iy_ZRnOm)sTZq>0Me8Y^1h@h{Ky<~1Sr?
)B&lR}TMgPV`S5Nn{hOAZ89gSQEMe-h#Cw@xtAzZ?{(ETrr=pyortU!^1mT@nT+b0M&Tt;*uHE<+IkMSR&Pb?vmsbJFeH$(gqnzrd@p}(D=XE(|%
XDHy3<mw)Z;jPgBWpblaH0e(uhRzSTq8*yH02*<_(?M=rK$}T3liRVP@v2Uvq|>2XWqz_Il6sspI%+wz;*t4(gxEk}oC;hUK#c$5SkyMMgSE*rmT
bl8b(l=Cz>Ph|s81nx6FRPNvRi_9Jl;Z_X$8BnTcUKLPi5;?&B>K3bpHN}bVi;B6}Z~Q{dRMv{QXh@9?#Y?ePrY9O5oc6S4w4V;%D@WTyHIitxRU
7qLbL3btQ5v%ZsRH-k#OUg?#c*+jsu(#bOCN?0K<!38ui!8B{J5`9+&qXTQU@u9ebRT|`kmo!kN|YjD0m*FL|1DBKMFjxm;o*2|7tV;jyM9=S^3K
_ExwFA&xi$2zJ4gn0^Es(Q!-M06n;-%Px(gSz7ycXZ^iF7El`*PMyiHAP8z{wZGVs0cPgf=Qnj4M0g*tdgz|6;d<7J<KYZIlOWoF`<md(HxMf{LH
PxY_%DMvf*qYkZMm(I~-?9jWma|8*3&~5X;Jnk61MWIpv_K{k;O$%IO>m<LTaX(M6Ghhn|}`JlG5n5Gml?IypRyI~w>We(Xv4_Hzd35=0*bbPk=w
F#mgqx&<UAfVq2a9u{}YC)h$3ZZPH_)<hLjGaO|%9~rMIxOj{1y2HO0tw%k0(I-l@^LtGyd$7j#b~};hBI)i82hoql6VzR$wweCc$3*$(sd^e`?J
t?yUakiDMvF?}Quorm&1dJymSTblVeucX!GhR!MLh@onM6IEOKcXr1(V=ADoPrgsMA>dRUw(%e#@a;_(yCCk(yab;K@od165<789hO_t!0dkHFS=
yZu2=&k@DUCtr+52*ZB5(s}zV{#NY5h;3+d|$*E?Fd^<?1*tYzy0^Zc%;HraK5rYRlR&118tS#~&uaJ=p(}yj*6k}Kt9m{+hjj`8G6Gf`%-lZ6e7
#>VZqBz6JUsmL-nD><9WiixuoDUWiyMQqI|CanVD7I-gG>Y7PVy&XUtoK&>nKExqKN}sT{{x<u_1F
"""


if __name__ == "__main__":
    payload = base64.b85decode("".join(OPERATOR_BASE85.split()))
    exact_core = {'coefficient_denominator': 8388608, 'terms': unpack_matching_terms(zlib.decompress(payload))}
    certificate(exact_core, None, Fraction('-476001/1000000'), Fraction('987181/10000000'), Fraction('-287371/500000'), Fraction('-119/250'), splitter=dihedral_gram_sectors)
