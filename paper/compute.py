#!/usr/bin/env python3
"""Hermetic exact-arithmetic verification for Exact Rank-k Antipodal Numbers in Dimension 2k."""

from __future__ import annotations

# Standard Library
from fractions import Fraction
from itertools import combinations
import math
from pathlib import Path

# First Party
from ouropen_emit import Emitter


def centered_simplex_vertices(k: int) -> list[tuple[Fraction, ...]]:
    """Return the k+1 centered vertices of a k-simplex in R^k: e_1,...,e_k and (-1,...,-1)."""
    verts: list[tuple[Fraction, ...]] = []
    for i in range(k):
        verts.append(
            tuple(Fraction(1 if j == i else 0) for j in range(k))
        )
    verts.append(tuple(Fraction(-1) for _ in range(k)))
    return verts


def free_sum_points(k: int) -> list[tuple[Fraction, ...]]:
    """Return the 2k+2 points of Delta_k oplus Delta_k in R^{2k}."""
    u = centered_simplex_vertices(k)
    zeros = (Fraction(0),) * k
    left = [v + zeros for v in u]
    right = [zeros + w for w in u]
    return left + right


def verify_free_sum_rank_k_antipodal(k: int) -> dict[str, int]:
    """Exhaustively construct and verify exact affine maps f_Q: R^{2k} -> Delta_k for every (k+1)-subset Q."""
    pts = free_sum_points(k)
    n_pts = len(pts)
    assert n_pts == 2 * k + 2
    assert len(set(pts)) == n_pts

    # Verify the single canonical affine dependence: sum_{v in V} v - sum_{w in W} w = 0
    for coord in range(2 * k):
        s_left = sum(pts[i][coord] for i in range(k + 1))
        s_right = sum(pts[k + 1 + j][coord] for j in range(k + 1))
        assert s_left == 0 and s_right == 0

    subset_count = 0
    non_strict_witnesses = 0
    inv_k1 = Fraction(1, k + 1)

    for q_idx in combinations(range(n_pts), k + 1):
        subset_count += 1
        q_set = set(q_idx)
        v_in = [i for i in range(k + 1) if i in q_set]
        v_out = [i for i in range(k + 1) if i not in q_set]
        w_in = [j for j in range(k + 1) if (k + 1 + j) in q_set]
        w_out = [j for j in range(k + 1) if (k + 1 + j) not in q_set]
        a = len(v_in)
        assert a + len(w_in) == k + 1
        assert len(v_out) == len(w_in) and len(w_out) == a

        # Assign target vertex index in {0, ..., k} for each left and right point
        y_left = [0] * (k + 1)
        y_right = [0] * (k + 1)
        for pos, i in enumerate(v_in):
            y_left[i] = pos
        for pos, i in enumerate(v_out):
            y_left[i] = a + pos
        for pos, j in enumerate(w_in):
            y_right[j] = a + pos
        for pos, j in enumerate(w_out):
            y_right[j] = pos

        # Exact affine map matching AntipodalRank/LowerBound.lean:buildAffine:
        # c = (1/(k+1)) * (1, ..., 1), f(x) = sum_{i<k} x_i (yL_i - c) + sum_{j<k} x_{k+j} (yR_j - c) + c
        def eval_affine(x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
            out = [inv_k1] * (k + 1)
            for i in range(k):
                xi = x[i]
                if xi != 0:
                    ti = y_left[i]
                    for r in range(k + 1):
                        out[r] += xi * (Fraction(1 if r == ti else 0) - inv_k1)
            for j in range(k):
                xj = x[k + j]
                if xj != 0:
                    tj = y_right[j]
                    for r in range(k + 1):
                        out[r] += xj * (Fraction(1 if r == tj else 0) - inv_k1)
            return tuple(out)

        images = [eval_affine(p) for p in pts]
        # Every image lies in Delta_k (in fact at a vertex of Delta_k)
        for img in images:
            assert sum(img) == 1
            assert all(val >= 0 for val in img)
        # Q maps bijectively onto the k+1 vertices of Delta_k
        q_images = {images[idx] for idx in q_idx}
        expected_verts = {
            tuple(Fraction(1 if r == t else 0) for r in range(k + 1))
            for t in range(k + 1)
        }
        assert q_images == expected_verts
        # Every point outside Q also maps to a vertex (non-strict antipodality)
        if all(images[idx] in expected_verts for idx in range(n_pts) if idx not in q_set):
            non_strict_witnesses += 1

    assert subset_count == math.comb(2 * k + 2, k + 1)
    assert non_strict_witnesses == subset_count
    return {'points': n_pts, 'subsets': subset_count}


def verify_pm_one_contradiction(k: int) -> int:
    """Verify that for any two +-1 dependences on 2k+3 points with distinct single zeros i!=j,
    alpha^i + alpha^j and alpha^i - alpha^j together vanish at all 2k+1 remaining points (> 2)."""
    m = 2 * k + 1  # remaining points outside {i, j}
    # Balanced counts: alpha^i has k+1 ones and k+1 minus-ones on S\{i}; at j it is +-1,
    # so on the remaining 2k+1 points it has (k, k+1) or (k+1, k) of (+1, -1).
    # Regardless of sign assignment on the 2k+1 points, every position has a_r, b_r in {+1, -1},
    # so a_r + b_r = 0 iff a_r = -b_r, and a_r - b_r = 0 iff a_r = b_r.
    checked = 0
    for mask_a in range(1 << m):
        for mask_b in range(1 << m):
            zeros_sum = 0
            zeros_diff = 0
            for bit in range(m):
                a_val = 1 if (mask_a >> bit) & 1 else -1
                b_val = 1 if (mask_b >> bit) & 1 else -1
                if a_val + b_val == 0:
                    zeros_sum += 1
                if a_val - b_val == 0:
                    zeros_diff += 1
            assert zeros_sum + zeros_diff == m
            assert max(zeros_sum, zeros_diff) >= k + 1
            checked += 1
    return checked


def floor_rational_root(num: int, den: int, degree: int, scale: int) -> int:
    """Return max integer q >= 0 with (q / scale)^degree <= num / den using exact integers."""
    assert num >= 0 and den > 0 and degree >= 1 and scale >= 1
    rhs = num * (scale ** degree)
    lo = 0
    hi = scale
    while den * (hi ** degree) <= rhs:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if den * (mid ** degree) <= rhs:
            lo = mid
        else:
            hi = mid
    assert den * (lo ** degree) <= rhs < den * ((lo + 1) ** degree)
    return lo


def main() -> None:
    em = Emitter()

    # Input sweep bounds (explicitly declared for referee inspection)
    k_max_subsets = 4  # input_param: exhaustive (k+1)-subset affine-map check through k=4
    k_max_table = 5    # input_param: comparison table k=1..5 against NSW Theorem 1
    k_max_sign = 2     # input_param: exhaustive +-1 sign-pattern check through k=2 (2k+1 <= 5)

    em.emit(
        'k_max_subsets',
        k_max_subsets,
        note='input_param: exhaustive (k+1)-subset affine-map sweep bound',
    )
    em.emit(
        'k_max_table',
        k_max_table,
        note='input_param: comparison table sweep bound against NSW Theorem 1',
    )
    em.emit(
        'k_max_sign',
        k_max_sign,
        note='input_param: exhaustive ordered +-1 sign-pair sweep bound',
    )

    total_subsets_checked = 0
    for k in range(1, k_max_subsets + 1):
        res = verify_free_sum_rank_k_antipodal(k)
        em.emit(f'exact_a_k{k}', res['points'])
        em.emit(f'subsets_k{k}', res['subsets'])
        total_subsets_checked += res['subsets']
    em.check(
        'subsets_free_sum_k1_to_k4',
        total_subsets_checked == 6 + 20 + 70 + 252,
        f'verified {total_subsets_checked} exact affine maps across k=1..{k_max_subsets}',
    )
    em.emit('total_subsets_checked', total_subsets_checked)

    # k = 5 exact value (constructed directly as Delta_5 oplus Delta_5 in R^10)
    exact_a_k5 = len(free_sum_points(k_max_table))
    em.emit('exact_a_k5', exact_a_k5)

    # Ambient dimensions d = 2k and Naszodi-Szilagyi-Weiner Theorem 1 general upper bound: floor(k * ((k+1)/k)^(2k))
    for k in range(1, k_max_table + 1):
        pts_k = free_sum_points(k)
        em.emit(f'dim_k{k}', len(pts_k[0]))
        nsw_frac = Fraction(k) * (Fraction(k + 1, k) ** (2 * k))
        nsw_floor = nsw_frac.numerator // nsw_frac.denominator
        em.emit(f'nsw_ub_k{k}', nsw_floor)
        em.emit(f'nsw_gap_k{k}', nsw_floor - len(pts_k))
    # Exact numerator/denominator for k = 2: 2 * (3/2)^4 = 81/8 = 10.125
    nsw_k2_frac = Fraction(2) * (Fraction(3, 2) ** 4)
    assert nsw_k2_frac == Fraction(81, 8)
    em.emit('nsw_k2_num', nsw_k2_frac.numerator)
    em.emit('nsw_k2_den', nsw_k2_frac.denominator)

    # Exhaustive +-1 sign-pattern contradiction checks for k = 1..k_max_sign
    sign_pairs_by_k: dict[int, int] = {}
    for k in range(1, k_max_sign + 1):
        count_k = verify_pm_one_contradiction(k)
        sign_pairs_by_k[k] = count_k
        em.emit(f'sign_pairs_k{k}', count_k)
    sign_pairs_total = sum(sign_pairs_by_k.values())
    em.check(
        'pm_one_sign_contradiction_k1_k2',
        all(
            sign_pairs_by_k[k] == (1 << (2 * (2 * k + 1)))
            for k in range(1, k_max_sign + 1)
        ),
        f'verified {sign_pairs_total} ordered +-1 sign pairs across k=1..{k_max_sign}',
    )
    em.emit('sign_pairs_total', sign_pairs_total)

    # Hash-lifting asymptotic base comparison for k = 2, d_0 = 4 (NSW Theorem 3 + Korner-Marton 1988)
    # Simplex baseline b = 5: base_5^8 = 25/13
    # Free-sum A(4, 2) = 6:   base_6^8 = (36/16) = 9/4 = (3/2)^2, i.e., base_6^4 = 3/2
    base5_pow8 = Fraction(25, 13)
    base6_pow8 = Fraction(3, 2) ** 2
    assert base6_pow8 > base5_pow8
    # Outward-safe exact integer floors to 3 and 4 decimal places for lower bounds
    base5_lb3_int = floor_rational_root(25, 13, 8, 1000)
    base6_lb3_int = floor_rational_root(3, 2, 4, 1000)
    base6_lb4_int = floor_rational_root(3, 2, 4, 10000)
    base5_lb3_str = f'{base5_lb3_int // 1000}.{base5_lb3_int % 1000:03d}'
    base6_lb3_str = f'{base6_lb3_int // 1000}.{base6_lb3_int % 1000:03d}'
    base6_lb4_str = f'{base6_lb4_int // 10000}.{base6_lb4_int % 10000:04d}'
    em.check(
        'hash_base_improvement',
        base6_pow8 > base5_pow8 and base6_lb3_int == 1106 and base5_lb3_int == 1085,
        f'exact (3/2)^2={base6_pow8} > 25/13={base5_pow8}; floors {base6_lb4_str} > {base5_lb3_str}',
    )
    em.emit('hash_base_simplex_lb3', base5_lb3_str)
    em.emit('hash_base_a42_lb3', base6_lb3_str)
    em.emit('hash_base_a42_lb4', base6_lb4_str)

    # Exact rational bracket for e^2 / 2 = (1/2) * sum_{j>=0} 2^j / j!
    # Truncating after j = 12 leaves tail < (1/2) * (2^13 / 13!) * (1 / (1 - 2/14)) = (2^12 * 7) / (6 * 13!)
    partial_e2_half = Fraction(0)
    fact = 1
    pow2 = 1
    for j in range(13):
        if j > 0:
            fact *= j
            pow2 *= 2
        partial_e2_half += Fraction(pow2, 2 * fact)
    tail_bound = Fraction((pow2 * 2) * 7, 2 * (fact * 13) * 6)
    e2_half_lo = partial_e2_half
    e2_half_hi = partial_e2_half + tail_bound
    # Outward-safe 3-decimal bracket: floor(e2_half_lo * 1000) and ceil(e2_half_hi * 1000)
    e2_lb3_int = (e2_half_lo.numerator * 1000) // e2_half_lo.denominator
    e2_ub3_int = (e2_half_hi.numerator * 1000 + e2_half_hi.denominator - 1) // e2_half_hi.denominator
    e2_lb3_str = f'{e2_lb3_int // 1000}.{e2_lb3_int % 1000:03d}'
    e2_ub3_str = f'{e2_ub3_int // 1000}.{e2_ub3_int % 1000:03d}'
    # Also compute exact diagonal ratio R(k) = (k * ((k+1)/k)^(2k)) / (2k + 2) at k = 5
    r5_frac = (Fraction(k_max_table) * (Fraction(k_max_table + 1, k_max_table) ** (2 * k_max_table))) / Fraction(exact_a_k5)
    r5_lb2_int = (r5_frac.numerator * 100) // r5_frac.denominator
    r5_lb2_str = f'{r5_lb2_int // 100}.{r5_lb2_int % 100:02d}'
    em.check(
        'asymptotic_e2_half_bracket',
        Fraction(e2_lb3_int, 1000) < e2_half_lo and e2_half_hi < Fraction(e2_ub3_int, 1000) and r5_frac < e2_half_lo,
        f'exact Taylor bracket e^2/2 in ({e2_lb3_str}, {e2_ub3_str}); R(5) > {r5_lb2_str}',
    )
    em.emit('e2_half_lb3', e2_lb3_str)
    em.emit('e2_half_ub3', e2_ub3_str)
    em.emit('nsw_ratio_k5_lb2', r5_lb2_str)

    em.save()


if __name__ == '__main__':
    main()
