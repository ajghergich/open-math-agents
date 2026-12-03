"""Draw the two attaining resistor networks at their checked print size."""

from itertools import combinations
from math import asin, degrees, dist, hypot

from reportlab.lib import colors


_WIDTH = 470.0
_HEIGHT = 218.0
_RADIUS = 10.0
_OUTLINE = 1.0
_WIRE = 1.25
_HALF_GAP = 4.25
_STROKE = colors.HexColor("#304e54")
_INK = colors.HexColor("#152d35")
_TERMINAL = colors.HexColor("#006655")

# Junction centers, in order of their labels, on a 470 × 218 pt artboard.
_CENTERS = {
    19: (
        (255.1, 65.5), (194.4, 92.4), (233.9, 124.3), (179.7, 144.9),
        (136.9, 113.7), (154.9, 14.1), (52.2, 170.2), (267.8, 203.9),
        (151.5, 65.1), (417.8, 58.7),
    ),
    20: (
        (187.3, 127.9), (229.3, 15.2), (161.5, 202.8), (162.2, 81.5),
        (333.5, 199.2), (321.9, 82.4), (295.0, 128.3), (242.3, 120.1),
        (233.7, 69.8), (43.1, 74.1), (426.9, 47.7),
    ),
}

# The layouts are valid for these exact undirected edge lists.
_EDGES = {
    19: (
        (0, 1), (0, 2), (0, 7), (0, 8),
        (1, 3), (1, 4), (1, 5),
        (2, 3), (2, 4), (2, 9),
        (3, 6), (3, 7),
        (4, 6), (4, 8),
        (5, 6), (5, 8), (5, 9),
        (6, 7),
        (7, 9),
    ),
    20: (
        (0, 4), (0, 7), (0, 8), (0, 9),
        (1, 3), (1, 5), (1, 9), (1, 10),
        (2, 3), (2, 4), (2, 6), (2, 9),
        (3, 7), (3, 8),
        (4, 5), (4, 10),
        (5, 6), (5, 8),
        (6, 7), (6, 10),
    ),
}


def _along(start, end, fraction):
    return (
        start[0] + fraction * (end[0] - start[0]),
        start[1] + fraction * (end[1] - start[1]),
    )


def _distance_to_segment(point, start, end):
    dx, dy = end[0] - start[0], end[1] - start[1]
    offset_x, offset_y = point[0] - start[0], point[1] - start[1]
    fraction = (offset_x * dx + offset_y * dy) / (dx * dx + dy * dy)
    closest = _along(start, end, min(1.0, max(0.0, fraction)))
    return dist(point, closest)


def _intersection(start, end, other_start, other_end):
    """Return the fraction along the first wire and the acute crossing angle."""
    dx, dy = end[0] - start[0], end[1] - start[1]
    ex, ey = other_end[0] - other_start[0], other_end[1] - other_start[1]
    determinant = dx * ey - dy * ex
    if abs(determinant) < 1e-8:
        return None
    offset_x = other_start[0] - start[0]
    offset_y = other_start[1] - start[1]
    first = (offset_x * ey - offset_y * ex) / determinant
    second = (offset_x * dy - offset_y * dx) / determinant
    if 0 < first < 1 and 0 < second < 1:
        sine = abs(determinant) / (hypot(dx, dy) * hypot(ex, ey))
        return first, degrees(asin(min(1.0, sine)))
    return None


def _checked_gaps(centers, edges, wires, width, height):
    """Check print clearance in points and locate the breaks in underpasses."""
    rim = _RADIUS + _OUTLINE / 2
    for cx, cy in centers:
        if min(cx, cy, width - cx, height - cy) < rim:
            raise ValueError("Junction extends beyond the circuit drawing area")
    if any(dist(a, b) < 2 * rim + 5 for a, b in combinations(centers, 2)):
        raise ValueError("Two junctions are too close")
    for (u, v), (start, end) in zip(edges, wires):
        for junction, point in enumerate(centers):
            if junction in (u, v):
                continue
            if _distance_to_segment(point, start, end) < rim + _WIRE / 2 + 5:
                raise ValueError(f"Wire {u}-{v} is too close to junction {junction}")

    gaps = [[] for _ in wires]
    crossings = []
    for i, j in combinations(range(len(wires)), 2):
        if set(edges[i]) & set(edges[j]):
            continue
        crossing = _intersection(*wires[i], *wires[j])
        if crossing is None:
            continue
        fraction, angle = crossing
        point = _along(*wires[i], fraction)
        if angle < 30:
            raise ValueError(f"Shallow crossing between wires {edges[i]} and {edges[j]}")
        if any(dist(point, center) < rim + 8 for center in centers):
            raise ValueError(f"Crossing near a junction on wire {edges[i]}")
        if any(dist(point, other) < 2 * _HALF_GAP + 2 for other in crossings):
            raise ValueError(f"Crossings too close on wire {edges[i]}")
        for k, segment in enumerate(wires):
            if k not in (i, j) and _distance_to_segment(point, *segment) < 6:
                raise ValueError(f"Crossing too close to a third wire {edges[k]}")
        crossings.append(point)
        # Split one wire at the crossing. The other wire stays continuous.
        half_gap = _HALF_GAP / dist(*wires[i])
        gaps[i].append((fraction - half_gap, fraction + half_gap))
    return gaps


def draw_circuit(canvas, n, edges, x, y, width, height):
    """Draw an attaining circuit with n resistors inside the given rectangle.

    The lower left corner is (x, y). The recommended size is 470 by 218 pt.
    The vertex labels and line weights stay at print size.
    """
    edges = tuple(sorted(tuple(sorted(edge)) for edge in edges))
    if n not in _EDGES or edges != _EDGES[n]:
        raise ValueError(f"Unexpected edge list for the {n}-resistor figure")
    scale = min(width / _WIDTH, height / _HEIGHT)
    inset_x = (width - scale * _WIDTH) / 2
    inset_y = (height - scale * _HEIGHT) / 2
    centers = tuple(
        (inset_x + cx * scale, inset_y + cy * scale) for cx, cy in _CENTERS[n]
    )
    wires = [(centers[a], centers[b]) for a, b in edges]
    gaps = _checked_gaps(centers, edges, wires, width, height)

    canvas.saveState()
    canvas.translate(x, y)
    canvas.setStrokeColor(_STROKE)
    canvas.setLineWidth(_WIRE)
    canvas.setLineCap(0)
    for (start, end), cuts in zip(wires, gaps):
        previous = 0.0
        for left, right in sorted(cuts):
            canvas.line(*_along(start, end, previous), *_along(start, end, left))
            previous = right
        canvas.line(*_along(start, end, previous), *end)

    canvas.setLineWidth(_OUTLINE)
    canvas.setFont("Helvetica-Bold", 10.5)
    for label, (cx, cy) in enumerate(centers):
        terminal = label in (0, 1)
        canvas.setStrokeColor(_TERMINAL if terminal else _STROKE)
        canvas.setFillColor(_TERMINAL if terminal else colors.white)
        canvas.circle(cx, cy, _RADIUS, stroke=1, fill=1)
        canvas.setFillColor(colors.white if terminal else _INK)
        canvas.drawCentredString(cx, cy - 3.65, str(label))
    canvas.restoreState()
