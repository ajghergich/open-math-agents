"""Certified supersolution for fixed polyhex growth on the triangular lattice."""

# Recurrence and checker source SHA-256: c1a66c9f4eff365af53886847684eb1c5655496b0f54fa0ac470bbf7ee20b762

from array import array
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from math import ceil
from time import monotonic
import numpy as np


LOWER = '4.80'
RADIUS = 4
SHELL2 = 16
SCORE_RADIUS = 2
ORDER = (1, 2, 5, 4, 3, 0)
SCALE = 1000000000
ROUNDS = 1700
MARGIN = 1e-07
BATCH_ROWS = 65536
MAX_STATES = 3650000
MAX_TERMS = 19500000
REPORT_EVERY = 500000
REPORT_ROUNDS = 100
BOUND = Fraction(111, 20)


ORIGIN = (0, 0)
DIRECTIONS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
DEGREE = 5
CHUNK_BITS = 8


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sites(radius):
    return [
        (x, y)
        for x in range(-radius, radius + 1)
        for y in range(-radius, radius + 1)
        if -radius <= x + y <= radius
    ]


class MaskMap:
    """Apply all twelve translated and truncated symmetries in parallel."""

    def __init__(self, images):
        tables = []
        for start in range(0, len(images), CHUNK_BITS):
            entries = [0]
            for bit_image in images[start : start + CHUNK_BITS]:
                entries += [value | bit_image for value in entries]
            if entries[-1]:
                tables.append((start, len(entries) - 1, entries))
        self.tables = tables

    def __call__(self, mask):
        result = 0
        for shift, chunk_mask, table in self.tables:
            result |= table[(mask >> shift) & chunk_mask]
        return result


@dataclass
class Graph:
    domain: list
    states: list
    children: tuple
    extra_t: np.ndarray
    offsets: np.ndarray


class Recurrence:
    def __init__(self, radius, order, score_radius=1, shell2=None):
        self.domain = [
            (x, y) for x, y in sites(radius)
            if shell2 is None or x * x + x * y + y * y <= shell2
        ]
        self.width = len(self.domain)
        self.mask = (1 << self.width) - 1
        # Keep the parent domain at the low bits. Fixed exclusions can
        # extend to shell three before the final translation.
        frame = self.domain + [site for site in sites(3) if site not in self.domain]
        self.bits = {site: 1 << bit for bit, site in enumerate(frame)}
        self.local_mask = sum(self.bits[site] for site in sites(2))
        self.center = self.bits[ORIGIN]
        roots = sites(2)
        self.neighbor_sites = {
            site: tuple(add(site, step) for step in DIRECTIONS) for site in roots
        }
        self.neighbor_bits = {
            site: tuple(self.bits[neighbor] for neighbor in neighbors)
            for site, neighbors in self.neighbor_sites.items()
        }
        self.closed = {site: self.bits[site] | sum(self.neighbor_bits[site]) for site in roots}
        self.distance_two = {
            root: sum(self.bits[add(root, step)] for step in sites(2)
                      if step != ORIGIN and step not in DIRECTIONS)
            for root in DIRECTIONS
        } if score_radius == 2 else dict.fromkeys(DIRECTIONS, 0)
        self.orders = {None: order}
        for direction in range(6):
            self.orders[direction] = (direction,) + tuple(k for k in order if k != direction)
        self.options = {first: self.representative_sets(ordered, first)
                        for first, ordered in self.orders.items()}
        self.earlier = {}
        for first, ordered in self.orders.items():
            for site in (ORIGIN,) if first is None else DIRECTIONS:
                earlier = self.bits[site]
                for direction in ordered:
                    self.earlier[first, site, direction] = earlier
                    earlier |= self.neighbor_bits[site][direction]

        self.maps = {
            root: MaskMap([self.images(site, root) for site in frame])
            for root in roots
        }
        initial = sum(self.bits[site] for site in DIRECTIONS if site < ORIGIN)
        self.root = self.canonical(self.maps[ORIGIN](initial))
        self.templates = {}
        self.fixed_images = {}
        self.branch_sets = [self.branch_set(chosen) for chosen in self.options[None]]
        # The local state need only contain sites read by the two expansions
        # and by the collision score. The final child still uses all of S.
        for _, _, candidates in self.branch_sets:
            for _, _, _, _, first_shell, second_shell in candidates:
                for relevant in first_shell + second_shell:
                    self.local_mask |= relevant

    @staticmethod
    def representative_sets(order, first):
        return tuple(
            selected
            for size in range(4)
            for selected in combinations(order, size)
            if (first is None or first in selected)
            and all((a - b) % 6 not in (1, 5) for a, b in combinations(selected, 2))
        )

    def images(self, site, root):
        x, y = site[0] - root[0], site[1] - root[1]
        bit = self.bits.get((x, y), 0)
        if bit > self.mask or not bit:
            return 0
        packed = 0
        offset = 0
        for u, v in ((x, y), (x + y, -y)):
            for _ in range(6):
                packed |= self.bits[u, v] << offset
                offset += self.width
                u, v = -v, u + v
        return packed

    def canonical(self, packed):
        answer = packed & self.mask
        for _ in range(11):
            packed >>= self.width
            candidate = packed & self.mask
            if candidate < answer:
                answer = candidate
        return answer

    def exclusions(self, root, first, representatives):
        for direction in representatives:
            fixed = self.earlier[first, root, direction]
            for other in representatives:
                if other != direction:
                    fixed |= self.closed[self.neighbor_sites[root][other]]
            yield fixed

    def branch_set(self, chosen):
        branches = [
            (k, DIRECTIONS[k], fixed)
            for k, fixed in zip(chosen, self.exclusions(ORIGIN, None, chosen))
        ]
        required = sum(self.neighbor_bits[ORIGIN][k] for k in chosen)
        # Use ascending absolute direction indices for both tie breakers.
        candidates = []
        if len(branches) > 1:
            for direction, root, fixed in sorted(branches):
                for k, (site, bit) in enumerate(zip(self.neighbor_sites[root], self.neighbor_bits[root])):
                    if bit & fixed:
                        continue
                    first_shell = []
                    second_shell = []
                    for other, target, target_fixed in branches:
                        if other == direction:
                            continue
                        near = self.closed[site] & ~target_fixed
                        immediate = near & sum(self.neighbor_bits[target])
                        distance_two = near & self.distance_two[target]
                        if immediate:
                            first_shell.append(immediate)
                        if distance_two:
                            second_shell.append(distance_two)
                    if first_shell or second_shell:
                        candidates.append((direction, k, site, bit, first_shell, second_shell))
        return required, branches, candidates

    @staticmethod
    def choose_collision(candidates, local):
        score = (0, 0)
        selected = None
        free = ~local
        for direction, k, site, bit, first_shell, second_shell in candidates:
            if bit & local:
                continue
            collisions = (sum((sites & free).bit_count() for sites in first_shell),
                          sum((sites & free).bit_count() for sites in second_shell))
            if collisions > score:
                score = collisions
                selected = direction, k, site
        return selected

    def term_specs(self, local):
        """Generate the root shifts and complete fixed exclusions for one row."""
        for required, branches, candidates in self.branch_sets:
            if local & required:
                continue
            collision = self.choose_collision(candidates, local)
            if collision is None:
                yield 1, tuple((root, fixed) for _, root, fixed in branches)
                continue

            direction, first, site = collision
            absent = []
            remaining = []
            for k, root, fixed in branches:
                if k == direction:
                    expanded = root, fixed
                    absent.append((root, fixed | self.bits[site]))
                else:
                    absent.append((root, fixed))
                    remaining.append((root, fixed | self.closed[site]))
            yield 1, tuple(absent)

            root, fixed = expanded
            blocked = fixed | local
            for subreps in self.options[first]:
                if any(blocked & self.neighbor_bits[root][k] for k in subreps):
                    continue
                subchildren = [
                    (self.neighbor_sites[root][k], fixed | excluded)
                    for k, excluded in zip(subreps, self.exclusions(root, first, subreps))
                ]
                yield 2, tuple(subchildren + remaining)

    def template(self, local):
        variants = {}
        terms = []
        for power, children in self.term_specs(local):
            factors = tuple(variants.setdefault(child, len(variants) + 1) for child in children)
            terms.append((power, factors + (0,) * (DEGREE - len(factors))))
        roots = tuple(sorted({root for root, fixed in variants}))
        root_ids = {root: index for index, root in enumerate(roots)}
        sources = []
        for root, fixed in variants:
            if (local | fixed) & self.bits[root]:
                raise ArithmeticError("a final child excludes its root")
            key = root, fixed
            if key not in self.fixed_images:
                self.fixed_images[key] = self.maps[root](fixed)
            sources.append((root_ids[root], self.fixed_images[key]))
        return tuple(self.maps[root] for root in roots), sources, terms

    def row(self, state):
        local = state & self.local_mask
        if local not in self.templates:
            self.templates[local] = self.template(local)
        maps, sources, terms = self.templates[local]
        moved = [transform(state) for transform in maps]
        variants = [self.canonical(moved[index] | fixed) for index, fixed in sources]
        return variants, terms


def build_graph(radius, order, max_states, max_terms, report_every, score_radius=1,
                shell2=None, build_seconds=0):
    started = monotonic()
    recurrence = Recurrence(radius, order, score_radius, shell2)
    states = [recurrence.root]
    index_of = {recurrence.root: 1}
    children = tuple(array("I") for _ in range(DEGREE))
    first, second, third, fourth, fifth = (slot.append for slot in children)
    extra_t = bytearray()
    offsets = array("I", [0])
    for row_index, state in enumerate(states, 1):
        if build_seconds and row_index % 1024 == 0 and monotonic() - started > build_seconds:
            raise RuntimeError(f"build time limit reached at row {row_index} ({build_seconds:g} seconds)")
        if state & recurrence.center:
            raise ArithmeticError("a state excludes its root")
        variants, terms = recurrence.row(state)
        ids = [0]
        for mask in variants:
            index = index_of.get(mask)
            if index is None:
                index = len(states) + 1
                if index > max_states:
                    raise RuntimeError(f"state limit reached ({max_states})")
                index_of[mask] = index
                states.append(mask)
            ids.append(index)
        for power, (a, b, c, d, e) in terms:
            first(ids[a])
            second(ids[b])
            third(ids[c])
            fourth(ids[d])
            fifth(ids[e])
            extra_t.append(power == 2)
        term_count = len(extra_t)
        if term_count > max_terms:
            raise RuntimeError(f"term limit reached ({max_terms})")
        offsets.append(term_count)
        if report_every and row_index % report_every == 0:
            print(f"built_rows={row_index} discovered_states={len(states)} terms={term_count}", flush=True)
    return Graph(
        recurrence.domain,
        states,
        tuple(np.frombuffer(part, dtype=np.uint32) for part in children),
        np.frombuffer(extra_t, dtype=np.bool_),
        np.frombuffer(offsets, dtype=np.uint32),
    )


def exact_check(graph, weights, bound, scale):
    """Return the least integer slack after clearing denominators."""
    if len(weights) != len(graph.states) + 1 or weights[0] != scale:
        raise ValueError("expected one positive integer weight per state")
    if any(type(weight) is not int or weight <= 0 for weight in weights):
        raise ValueError("expected one positive integer weight per state")
    p, q = bound.numerator, bound.denominator
    # Multiply both sides by p^2 * scale^5. Padding factors each equal 1.
    left_factor = p**2 * scale**(DEGREE - 1)
    first_factor = p * q
    second_factor = q**2
    a, b, c, d, e = (memoryview(slot) for slot in graph.children)
    extra_t = memoryview(graph.extra_t)
    offsets = memoryview(graph.offsets)
    least = None
    for row in range(len(graph.states)):
        total = 0
        for term in range(offsets[row], offsets[row + 1]):
            product = weights[a[term]] * weights[b[term]] * weights[c[term]]
            product *= weights[d[term]] * weights[e[term]]
            total += product * (second_factor if extra_t[term] else first_factor)
        slack = left_factor * weights[row + 1] - total
        if least is None or slack < least[0]:
            least = slack, graph.states[row]
    return least


def solve(graph, bound, scale, rounds, margin, batch_rows, report_rounds):
    """Propose integers with floating point, then check them in Python integers."""
    t = float(1 / bound)
    proposal = t * (1 + margin)
    proposal_squared = proposal * proposal
    coefficients = np.where(graph.extra_t, proposal_squared, proposal)
    weights = np.zeros(len(graph.states) + 1, dtype=np.float64)
    weights[0] = 1.0
    new = weights.copy()
    blocks = []
    for start in range(0, len(graph.states), batch_rows):
        end = min(start + batch_rows, len(graph.states))
        first = int(graph.offsets[start])
        last = int(graph.offsets[end])
        blocks.append((start + 1, end + 1, graph.offsets[start:end] - first,
                       tuple(slot[first:last] for slot in graph.children), coefficients[first:last]))
    check_delta = .25 * t * margin
    for iteration in range(1, rounds + 1):
        for start, end, offsets, (a, b, c, d, e), coefs in blocks:
            products = weights[a]
            products *= weights[b]
            products *= weights[c]
            products *= weights[d]
            products *= weights[e]
            products *= coefs
            new[start:end] = np.add.reduceat(products, offsets)
        largest = float(np.max(new))
        change = float(np.max(new - weights))
        if report_rounds and iteration % report_rounds == 0:
            print(f"iteration={iteration} largest={largest:.10g} change={change:.10g}", flush=True)
        if not np.isfinite(largest) or largest > 16:
            raise RuntimeError(f"approximate iteration exceeded 16 at round {iteration}")
        if change <= check_delta or iteration == rounds:
            exact = [scale] + [ceil(value * scale) for value in new[1:].tolist()]
            slack, mask = exact_check(graph, exact, bound, scale)
            if slack >= 0:
                return iteration, exact, slack, mask
            if iteration == rounds:
                raise RuntimeError(f"no certificate in {rounds} rounds (mask {mask}, slack {slack})")
        weights, new = new, weights
    raise RuntimeError("approximate iteration did not run")


def main():
    if array("I").itemsize != 4:
        raise RuntimeError("a four-byte unsigned integer is required")

    started = monotonic()
    graph = build_graph(
        RADIUS, ORDER, MAX_STATES, MAX_TERMS, REPORT_EVERY, SCORE_RADIUS, SHELL2,
    )
    built = monotonic()
    print(
        f"root_mask={graph.states[0]} states={len(graph.states)} terms={len(graph.extra_t)} "
        f"compile_seconds={built - started:.3f}",
        flush=True,
    )
    iteration, weights, slack, mask = solve(
        graph, BOUND, SCALE, ROUNDS, MARGIN, BATCH_ROWS, REPORT_ROUNDS,
    )
    if slack < 0:
        raise ArithmeticError(f"exact inequality failed at mask {mask} with slack {slack}")
    print(
        f"rounds={iteration} root_weight={weights[1]} exact_min_slack={slack} "
        f"minimum_mask={mask} solve_seconds={monotonic() - built:.3f}",
        flush=True,
    )
    print(json.dumps({"interval": [LOWER, str(BOUND)]}))


if __name__ == "__main__":
    main()
