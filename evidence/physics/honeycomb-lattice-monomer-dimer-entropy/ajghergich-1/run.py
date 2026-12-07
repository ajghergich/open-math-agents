"""Certify honeycomb entropy from the spectra of 24- and 26-row cylinders."""

from fractions import Fraction
import json
import math
import time

import numpy as np


LOW_BITS = 32
LOW_MASK = (1 << LOW_BITS) - 1
RATIO_BITS = 96
HIGH_BITS = 60
TILE = 1 << 17


def parts(vector, bit, width):
    if bit == width - 1:
        # The inputs for the last pair in the odd column use bits 0 and width-1.
        shaped = vector.reshape(2, -1, 2)
        return tuple(shaped[i, :, j].reshape(-1, 1) for i in range(2) for j in range(2))
    shaped = vector.reshape(-1, 4, 1 << bit)
    return tuple(shaped[:, index, :] for index in range(4))


def tiles(shape):
    rows, cols = shape
    row_step = max(1, TILE // cols)
    for row in range(0, rows, row_step):
        for col in range(0, cols, TILE):
            yield np.s_[row:row + row_step, col:col + TILE]


def exchange_halves(vector, n):
    """Rotate the ring by n sites by transposing its packed-mask array."""
    size = 1 << n
    matrix = vector.reshape(size, size)
    step = 128
    for row in range(0, size, step):
        diagonal = np.s_[row:row + step, row:row + step]
        matrix[diagonal] = matrix[diagonal].T.copy()
        for col in range(0, row, step):
            first = np.s_[row:row + step, col:col + step]
            second = np.s_[col:col + step, row:row + step]
            save = matrix[first].T.copy()
            matrix[first] = matrix[second].T
            matrix[second] = save


def float_column(vector, n, parity):
    for bit in range(parity, 2 * n, 2):
        blocks = parts(vector, bit, 2 * n)
        for region in tiles(blocks[0].shape):
            a, b, c, d = (block[region] for block in blocks)
            new_a = .5 * a + .125 * (b + c) + .0625 * d
            new_b = .5 * a + .25 * c
            new_c = .5 * a + .25 * b
            d[:] = a
            a[:], b[:], c[:] = new_a, new_b, new_c
    if n % 2:
        exchange_halves(vector, n)


def store_quotient(high, low, numerator_high, numerator_low, bits):
    numerator_high += numerator_low >> LOW_BITS
    low[:] = (numerator_high << (LOW_BITS - bits)) | ((numerator_low & LOW_MASK) >> bits)
    high[:] = numerator_high >> bits


def exact_column(high, low, n, parity):
    """Apply one scaled column, rounding each of its n small gates down."""
    for bit in range(parity, 2 * n, 2):
        hh, ll = parts(high, bit, 2 * n), parts(low, bit, 2 * n)
        for region in tiles(hh[0].shape):
            a, b, c, d = (block[region] for block in hh)
            al, bl, cl, dl = (block[region] for block in ll)
            alo, blo, clo = [x.astype(np.uint64) for x in (al, bl, cl)]
            sum_ah = (a << 3) + ((b + c) << 1) + d
            sum_al = (alo << 3) + ((blo + clo) << 1) + dl
            twice_a, twice_al = a << 1, alo << 1
            sum_bh, sum_bl = twice_a + c, twice_al + clo
            sum_ch, sum_cl = twice_a + b, twice_al + blo
            d[:], dl[:] = a, al
            store_quotient(a, al, sum_ah, sum_al, 4)
            store_quotient(b, bl, sum_bh, sum_bl, 2)
            store_quotient(c, cl, sum_ch, sum_cl, 2)
    if n % 2:
        exchange_halves(high, n)
        exchange_halves(low, n)


def normalize(high, low):
    shift = HIGH_BITS - int(high.max()).bit_length()
    if not 0 <= shift < LOW_BITS:
        raise ArithmeticError("unsupported normalization shift")
    if shift:
        for start in range(0, len(high), TILE):
            hh, ll = high[start:start + TILE], low[start:start + TILE]
            hh <<= shift
            hh |= ll >> (LOW_BITS - shift)
            ll <<= shift


def warm_start(n, warm_steps):
    size = 4 ** n
    vector = np.ones(size, dtype=np.float64)
    order = (0,) if n % 2 else (0, 1)
    for p in range(warm_steps):
        float_column(vector, n, order[p % len(order)])
        vector /= vector.max()
    high = np.empty(size, dtype=np.uint64)
    low = np.empty(size, dtype=np.uint32)
    for start in range(0, size, TILE):
        chunk = vector[start:start + TILE] * (1 << (HIGH_BITS - 1))
        floor = chunk.astype(np.uint64)
        high[start:start + TILE] = floor
        low[start:start + TILE] = (chunk - floor) * (1 << LOW_BITS)
    return high, low


def word(high, low):
    return (int(high) << LOW_BITS) + int(low)


def digits(high, low):
    mask = (1 << 24) - 1
    return (
        (low & mask).astype(np.int64),
        ((low >> 24) | ((high & 0xFFFF) << 8)).astype(np.int64),
        ((high >> 16) & mask).astype(np.int64),
        (high >> 40).astype(np.int64),
    )


def ratio_holds(f_high, f_low, g_high, g_low, ratio, upper):
    """Compare ratio*f with 2^96*g (lower) or 2^96*(g+5) (upper)."""
    if not 0 < ratio < 1 << RATIO_BITS:
        raise ArithmeticError("scaled spectral endpoint outside (0,1)")
    base_bits = 24
    factor = [(ratio >> i) & ((1 << base_bits) - 1) for i in range(0, RATIO_BITS, base_bits)]
    for start in range(0, len(f_high), TILE):
        region = slice(start, start + TILE)
        ff, gg = digits(f_high[region], f_low[region]), digits(g_high[region], g_low[region])
        carry = np.full(len(ff[0]), 0 if upper else -1, dtype=np.int64)
        for digit in range(8):
            for i in range(max(0, digit - 3), min(3, digit) + 1):
                carry += factor[i] * ff[digit - i]
            if digit >= 4:
                carry -= gg[digit - 4]
            if digit == 4 and upper:
                carry -= 5
            carry >>= base_bits
        if (upper and carry.min() < 0) or (not upper and carry.max() >= 0):
            return False
    return True


def spectral(n, warm_steps, exact_steps, margin):
    start = time.monotonic()
    order = (0,) if n % 2 else (0, 1)
    if warm_steps % len(order) or exact_steps % len(order):
        raise ValueError("start and end at the same column parity")
    f_high, f_low = warm_start(n, warm_steps)
    print(f"n={n} warm {time.monotonic() - start:.1f}s", flush=True)
    for k in range(exact_steps):
        exact_column(f_high, f_low, n, order[k % len(order)])
        normalize(f_high, f_low)
        if k % 4 == 3:
            print(f"n={n} exact {k+1} {time.monotonic() - start:.1f}s", flush=True)
    if f_high.max() >= 1 << HIGH_BITS or f_high.min() == 0:
        raise ArithmeticError("spectral witness outside positive range")
    g_high, g_low = f_high.copy(), f_low.copy()
    for parity in order:
        exact_column(g_high, g_low, n, parity)
    center = (word(g_high[0], g_low[0]) << RATIO_BITS) // word(f_high[0], f_low[0])
    bounds = []
    for upper in (False, True):
        step = margin
        while step <= (1 << 19):
            bound = center + step if upper else center - step
            if ratio_holds(f_high, f_low, g_high, g_low, bound, upper):
                print(f"n={n} upper={upper} accepted margin {step}", flush=True)
                scale = 1 << (2 * n * len(order))
                bounds.append(Fraction(bound * scale, 1 << RATIO_BITS))
                break
            step *= 2
        else:
            raise ArithmeticError(f"n={n} upper={upper} has no ratio within the precision range")
    result = tuple(bounds)
    print(f"n={n} spectrum after {time.monotonic() - start:.1f}s {result}", flush=True)
    return result


def log_unit(x):
    if not 1 <= x <= 2:
        raise ValueError("log reduction outside [1,2]")
    ratio = (x - 1) / (x + 1)
    square = ratio * ratio
    term = ratio
    total = Fraction(0)
    for i in range(40):
        total += 2 * term / (2 * i + 1)
        term *= square
    return total, total + 2 * term / (81 * (1 - square))


def log_bound(x, upper):
    power = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << power:
        power -= 1
    return log_unit(x / (1 << power))[upper] + power * log_unit(Fraction(2))[upper]


def enclosure(current, previous, n):
    # Odd n uses the square root of the paired-column spectral radius.
    current_scale = 2 if n % 2 else 1
    previous_scale = 2 if (n - 1) % 2 else 1
    lower = (current_scale * log_bound(current[0], False) -
             previous_scale * log_bound(previous[1], True)) / 4
    upper = current_scale * log_bound(current[1], True) / (4 * n)
    return lower, upper


def outward_decimal(x, upper, places=29):
    scaled = x * 10 ** places
    integer = math.ceil(scaled) if upper else math.floor(scaled)
    left, right = divmod(integer, 10 ** places)
    return f"{left}.{right:0{places}d}"


def main():
    previous = spectral(12, 32, 18, 4096)
    current = spectral(13, 32, 18, 4096)
    lower, upper = enclosure(current, previous, 13)
    print(json.dumps({"interval": [outward_decimal(lower, False), outward_decimal(upper, True)]}))


if __name__ == "__main__":
    main()
