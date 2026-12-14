"""Exact certificates for the largest crossing number in four complete grids.
Run with Python 3.12 and NumPy. The last line refers to the 63-leaf witness.
"""

from functools import cache
from itertools import product
from math import comb
import json


def require(ok):
    if not ok:
        raise AssertionError("certificate did not reproduce")


def orders(t):
    if isinstance(t, int):
        return [(t,)]
    A, B = map(orders, t)
    return [w for x in A for y in B for w in (x + y, y + x)]


def clades(t):
    if isinstance(t, int):
        return 1 << t, []
    a, f = clades(t[0])
    b, g = clades(t[1])
    return a | b, f + g + [(a, b)]


@cache
def shapes(n):
    # Unordered full trees. Label in order so every graft can use fixed labels.
    if n == 1:
        return (0,)

    def shift(t, i):
        return t + i if isinstance(t, int) else (shift(t[0], i), shift(t[1], i))

    return tuple(
        (a, shift(b, i))
        for i in range(1, n // 2 + 1)
        for j, a in enumerate(shapes(i))
        for b in shapes(n - i)[j if n == 2 * i else 0 :]
    )


@cache
def partitions(n):
    out = [[] for _ in range(1 << n)]
    for s in range(1, 1 << n):
        a = (s - 1) & s
        while a > s // 2:
            out[s].append((a, s ^ a))
            a = (a - 1) & s
    return out


@cache
def expectation(coeff):
    # 256 times E|sum(sign_i * coeff_i)|. Fix the leading sign.
    if not coeff:
        return 0
    vals = [coeff[0]]
    for c in coeff[1:]:
        vals = [v + c for v in vals] + [v - c for v in vals]
    require(256 % len(vals) == 0)
    return (256 // len(vals)) * sum(map(abs, vals))


def graft_dp(top, n, slack=None):
    # For each split, |A∩X||B∩Y| - |A∩Y||B∩X| counts signed pairs.
    # Each coefficient multiplies a separate fair top-tree flip.
    _, nodes = clades(top)
    intersections = [
        [((s & x).bit_count(), (s & y).bit_count()) for x, y in nodes] for s in range(1 << n)
    ]
    best = [0] * (1 << n)
    keep = [[] for _ in best] if slack is not None else None
    for s, parts in enumerate(partitions(n)):
        if not parts:
            continue
        low = 10**9
        for a, b in parts:
            cost = best[a] + best[b]
            if cost > low + (slack or 0):
                continue
            coeff = []
            for (ax, ay), (bx, by) in zip(intersections[a], intersections[b]):
                d = ax * by - ay * bx
                if d:
                    coeff.append(abs(d))
            cost += expectation(tuple(sorted(coeff)))
            low = min(cost, low)
            if keep is not None:
                keep[s].append((cost, a, b))
        best[s] = low
        if keep is not None:
            keep[s] = [(c - low, a, b) for c, a, b in keep[s] if c <= low + slack]
    return best[-1], keep


def near_best(keep, mask, slack):
    if mask.bit_count() == 1:
        yield mask.bit_length() - 1, 0
        return
    for loss, a, b in keep[mask]:
        if loss > slack:
            continue
        for left, x in near_best(keep, a, slack - loss):
            for right, y in near_best(keep, b, slack - loss - x):
                yield (left, right), loss + x + y


def upper_shapes(n):
    return sorted(((graft_dp(t, n)[0], i) for i, t in enumerate(shapes(n))))


# Fm_k contains one top tree with m leaves and k grafts on those labels.
F7_9 = (
    ((0, (1, 2)), ((3, 4), (5, 6))),
    [
        (((2, 4), (1, 5)), (3, (0, 6))),
        ((3, (0, 5)), (2, (4, (1, 6)))),
        (((1, 3), 5), ((2, 4), (0, 6))),
        (((2, 3), 5), ((1, 4), (0, 6))),
        ((4, (1, 5)), ((0, 3), (2, 6))),
        (((1, 4), (0, 5)), ((2, 3), 6)),
        (((1, 3), (2, 5)), ((0, 4), 6)),
        (((0, 3), (1, 5)), (4, (2, 6))),
        (((0, 3), (2, 5)), ((1, 4), 6)),
    ],
)

F9_7 = (
    ((0, (1, 2)), ((3, (4, 5)), (6, (7, 8)))),
    [
        (((4, (2, 6)), (5, (0, 7))), (3, (1, 8))),
        ((5, (1, 7)), ((3, (2, 6)), ((0, 4), 8))),
        ((4, (1, 7)), (((2, 5), 6), ((0, 3), 8))),
        ((4, (2, 7)), (((1, 3), 6), ((0, 5), 8))),
        (((4, (1, 6)), (3, (0, 7))), ((2, 5), 8)),
        (((5, (0, 6)), ((1, 3), 7)), ((2, 4), 8)),
        (((4, (0, 6)), ((2, 3), 7)), ((1, 5), 8)),
    ],
)

F8_8 = (
    (((0, 1), (2, 3)), ((4, 5), (6, 7))),
    [
        (((2, 5), (1, 6)), ((3, 4), (0, 7))),
        (((3, 5), (1, 6)), ((2, 4), (0, 7))),
        (((1, 4), (3, 6)), ((2, 5), (0, 7))),
        (((0, 5), (2, 6)), ((3, 4), (1, 7))),
        (((0, 4), (3, 6)), ((2, 5), (1, 7))),
        (((1, 4), (2, 6)), ((3, 5), (0, 7))),
        (((0, 5), (3, 6)), ((1, 4), (2, 7))),
        (((0, 4), (2, 6)), ((1, 5), (3, 7))),
    ],
)

F8_10 = (
    (((0, 1), (2, 3)), ((4, 5), (6, 7))),
    [
        (((2, 5), (1, 6)), ((3, 4), (0, 7))),
        (((3, 5), (1, 6)), ((2, 4), (0, 7))),
        (((0, 5), (3, 6)), ((2, 4), (1, 7))),
        (((1, 4), (3, 6)), ((2, 5), (0, 7))),
        (((1, 4), (3, 6)), ((2, 5), (0, 7))),
        (((0, 5), (2, 6)), ((3, 4), (1, 7))),
        (((0, 4), (3, 6)), ((2, 5), (1, 7))),
        (((1, 4), (2, 6)), ((3, 5), (0, 7))),
        (((0, 5), (3, 6)), ((1, 4), (2, 7))),
        (((0, 4), (2, 6)), ((1, 5), (3, 7))),
    ],
)

F10_8 = (
    (((0, 1), (2, 3)), ((4, 5), ((6, 7), (8, 9)))),
    [
        (((0, 7), (4, (2, 8))), ((3, 6), (5, (1, 9)))),
        (((2, 7), (4, (1, 8))), (((0, 5), 6), (3, 9))),
        ((((3, 5), 7), (0, 8)), (((2, 4), 6), (1, 9))),
        (((2, 6), ((1, 5), 8)), ((3, 7), ((0, 4), 9))),
        ((((3, 4), 6), (1, 8)), (((2, 5), 7), (0, 9))),
        (((0, 6), (5, (2, 8))), (((1, 4), 7), (3, 9))),
        (((1, 7), ((3, 5), 8)), ((0, 6), ((2, 4), 9))),
        ((((0, 4), 6), (3, 8)), (((1, 5), 7), (2, 9))),
    ],
)

F10_10 = (
    (((0, 1), (2, 3)), ((4, 5), ((6, 7), (8, 9)))),
    [
        (((2, 7), (5, (0, 8))), ((3, 6), (4, (1, 9)))),
        (((5, (0, 6)), (3, 8)), ((4, (2, 7)), (1, 9))),
        (((1, 7), (4, (2, 8))), ((3, 6), ((0, 5), 9))),
        ((((3, 5), 7), (0, 8)), (((2, 4), 6), (1, 9))),
        (((2, 6), ((1, 5), 8)), ((3, 7), ((0, 4), 9))),
        ((((3, 4), 6), (1, 8)), (((2, 5), 7), (0, 9))),
        ((((1, 4), 7), (3, 8)), (((0, 5), 6), (2, 9))),
        (((1, 7), ((3, 5), 8)), ((0, 6), ((2, 4), 9))),
        ((((0, 4), 6), (3, 8)), (((1, 5), 7), (2, 9))),
        (((0, 6), ((2, 4), 8)), ((1, 7), ((3, 5), 9))),
    ],
)


def leaves(t):
    if isinstance(t, int):
        return (t,)
    return leaves(t[0]) + leaves(t[1])


def graft(t, items):
    if isinstance(t, int):
        return items[t]
    return graft(t[0], items), graft(t[1], items)


def newick(t):
    if isinstance(t, int):
        return str(t)
    return "(" + newick(t[0]) + "," + newick(t[1]) + ")"


def inversions(a, b):
    p = {x: i for i, x in enumerate(b)}
    return sum(p[x] > p[y] for i, x in enumerate(a) for y in a[i + 1 :])


def position(order):
    p = [0] * len(order)
    for i, x in enumerate(order):
        p[x] = i
    return p


def fit(tree, p):
    """Minimize the disagreements with an order whose positions are p."""
    if isinstance(tree, int):
        return 0, (tree,)
    a, A = fit(tree[0], p)
    b, B = fit(tree[1], p)
    x = sum(p[i] > p[j] for i in A for j in B)
    y = len(A) * len(B) - x
    return (a + b + x, A + B) if x <= y else (a + b + y, B + A)


def solve_half(family, n, k):
    top, grafts = family
    require(len(grafts) == k)
    for t in [top] + grafts:
        require(sorted(leaves(t)) == list(range(n)))
    layouts = orders(top)
    require(len(set(layouts)) == 2 ** (n - 1))

    def trial(o):
        p = position(o)
        costs, parts = zip(*(fit(g, p) for g in grafts))
        return sum(costs), o, parts

    return min(map(trial, layouts))


def check_order(tree, order):
    # In a binary tree a display order must make every clade contiguous.
    require(sorted(order) == sorted(leaves(tree)))
    pos = position(order)

    def walk(t):
        if isinstance(t, int):
            return pos[t], pos[t]
        x, y = walk(t[0])
        a, b = walk(t[1])
        require(y + 1 == a or b + 1 == x)
        return min(x, a), max(y, b)

    walk(tree)


def witness(m, n, rows, cols, want):
    # A cell (i,j) has label i*n+j in both trees.
    r, ro, inside_cols = solve_half(rows, m, n)
    c, co, inside_rows = solve_half(cols, n, m)
    left = graft(
        rows[0], [graft(g, [i * n + j for j in range(n)]) for i, g in enumerate(cols[1])]
    )
    right = graft(
        cols[0], [graft(g, [i * n + j for i in range(m)]) for j, g in enumerate(rows[1])]
    )
    L = tuple(i * n + j for i in ro for j in inside_rows[i])
    R = tuple(i * n + j for j in co for i in inside_cols[j])
    for t, o in ((left, L), (right, R)):
        require(sorted(leaves(t)) == list(range(m * n)))
        check_order(t, o)
    const = comb(m, 2) * comb(n, 2)
    total = const + r + c
    require(total == inversions(L, R) == want)
    print(
        json.dumps(
            dict(
                size=m * n,
                grid=[m, n],
                left=newick(left) + ";",
                right=newick(right) + ";",
                matching=[[i, i] for i in range(m * n)],
                minimizing_left=L,
                minimizing_right=R,
                distinct_rows_and_columns=const,
                same_column=r,
                same_row=c,
                minimum=total,
            )
        )
    )
    return total


def join_coarse(vectors, k, limit):
    """Enumerate sorted multisets whose sum in every coordinate is <= limit."""
    from bisect import bisect_right

    # Pre-sort by total for the budget pruning. All indices may repeat.
    costs = [sum(row) for row in vectors]
    require(costs == sorted(costs))
    weights = [c - costs[0] for c in costs]
    excess = len(vectors[0]) * limit - k * costs[0]
    h = k // 2
    l = k - h

    def multisets(m, budget, ceiling, start=0, prefix=()):
        if not m:
            yield prefix
            return
        for i in range(start, len(weights)):
            if weights[i] > ceiling or m * weights[i] > budget:
                break
            yield from multisets(m - 1, budget - weights[i], ceiling, i, prefix + (i,))

    # Smaller l rows have at most l/k of the excess. Their largest
    # weight is used or exceeded at least h+1 times in the full multiset.
    small = list(multisets(l, excess * l // k, excess // (h + 1)))
    small.sort(key=lambda t: t[-1])
    ends = [t[-1] for t in small]
    m = len(small)
    filters = []
    for col in zip(*vectors):
        unique = {}
        for i, s in enumerate(small):
            x = sum(col[j] for j in s)
            if x not in unique:
                unique[x] = bytearray((m + 7) // 8)
            unique[x][i // 8] |= 1 << (i % 8)
        keys = sorted(unique)
        masks = [0]
        for x in keys:
            masks.append(masks[-1] | int.from_bytes(unique[x], "little"))
        filters.append((col, keys, masks))
    for t in multisets(h, excess, excess):
        # Ensure ascending indices across the cut as well.
        valid = (1 << bisect_right(ends, t[0])) - 1
        for col, keys, masks in filters:
            bound = limit - sum(col[j] for j in t)
            valid &= masks[bisect_right(keys, bound)]
            if not valid:
                break
        while valid:
            bit = valid & -valid
            yield small[bit.bit_length() - 1] + t
            valid ^= bit


def levels(P, high, extra):
    """Group orders by selected flips. Each new bit bisects every old cell."""
    import numpy as np

    mask = list(high)
    for i in range(len(extra) + 1):
        if i:
            mask.append(extra[i - 1])
        groups = [[] for _ in range(1 << len(mask))]
        for j in range(P.shape[1]):
            idx = sum(((j >> b) & 1) << r for r, b in enumerate(mask))
            groups[idx].append(j)
        block = len(groups[0])
        require(all(len(g) == block for g in groups))
        rows = P[:, groups].sum(axis=2, dtype=np.int32)
        seq = sorted(set(map(tuple, rows.tolist())), key=lambda r: (sum(r), r))
        yield seq, block


def refine_sets(candidates, old, new, limit, k):
    """Refine a batch of multisets of size k, testing every permissible child profile."""
    import numpy as np

    d = len(old[0])
    where = {v: i for i, v in enumerate(old)}
    choices = [[] for _ in old]
    for i, row in enumerate(new):
        prev = tuple(a + b for a, b in zip(row[:d], row[d:]))
        choices[where[prev]].append(i)
    require(all(choices))
    if k == 9:
        # At seven leaves some parents have four children. Direct enumeration
        # is small, so avoid assumptions about the branching factor.
        out = set()
        for t in candidates:
            for sel in product(*(choices[i] for i in t)):
                if all(sum(a) <= limit for a in zip(*(new[i] for i in sel))):
                    out.add(tuple(sorted(sel)))
        return sorted(out)
    require(max(map(len, choices)) <= 2)
    # The two choices (when present) exchange the bisected cells. For
    # singletons we check that the two halves agree.
    variants = np.array([[v[0], v[-1]] for v in choices], dtype=np.int32)
    arr = np.array(new, dtype=np.int32)
    require(np.array_equal(arr[variants[:, 0], :d], arr[variants[:, 1], d:]))
    require(np.array_equal(arr[variants[:, 0], d:], arr[variants[:, 1], :d]))
    diff = arr[variants[:, 0], :d] - arr[variants[:, 0], d:]
    coarse = np.array(old, dtype=np.int32)
    bits = np.array(list(product((0, 1), repeat=k)), dtype=np.int32)
    # A simultaneous exchange of the two new halves is just a flip of the
    # selected cherry. Test both choices to avoid any symmetry assumption.
    signs = (1 - 2 * bits).T.copy()
    out = []
    for a in range(0, len(candidates), 1024):
        X = np.asarray(candidates[a : a + 1024], dtype=np.int32)
        margins = 2 * limit - coarse[X].sum(axis=1, dtype=np.int32)
        ok = np.ones((len(X), len(bits)), dtype=bool)
        for j in range(d):
            ok &= np.abs(diff[X, j] @ signs) <= margins[:, j, None]
            if not ok.any():
                break
        i, b = ok.nonzero()
        if len(i):
            out.append(np.sort(variants[X[i], bits[b]], axis=1))
    if not out:
        return []
    return np.unique(np.concatenate(out), axis=0)


def check_strata(P, high, extra, k, cap):
    profile = levels(P, high, extra)
    old, block = next(profile)
    cand = list(join_coarse(old, k, cap * block))
    counts = [len(cand)]
    print("stage 0", len(old), len(cand), flush=True)
    for new, block in profile:
        if len(cand):
            cand = refine_sets(cand, old, new, cap * block, k)
        counts.append(len(cand))
        print("stage", len(counts) - 1, len(new), len(cand), flush=True)
        old = new
    print("counts", counts, flush=True)
    return cand


def numbered_layouts(t):
    # Flip bits in postorder. The root bit is the most significant bit.
    if isinstance(t, int):
        return [(t,)]
    A, B = map(numbered_layouts, t)
    return [
        u + v
        for reverse in (False, True)
        for b in B
        for a in A
        for u, v in ([(b, a)] if reverse else [(a, b)])
    ]


def verify_rectangle_side(n, k, cap, stats):
    """Rule out max signed sum <= cap on one side of the 7 by 9 grid."""
    import numpy as np

    for base, index in stats:
        slack = 256 * cap - k * base
        if slack < 0:
            continue
        top = shapes(n)[index]
        _, keep = graft_dp(top, n, slack)
        # Only keep the root unflipped. Global reversal does not change
        # the best signed score against a freely orientable graft.
        layouts = numbered_layouts(top)[: 1 << (n - 2)]
        require(len(layouts) == len(set(layouts)) == 1 << (n - 2))
        data = set()
        count = 0
        for g, loss in near_best(keep, (1 << n) - 1, slack):
            row = tuple(signed_at(g, o) for o in layouts)
            require(sum(row) * (256 // len(row)) == base + loss)
            data.add(row)
            count += 1
        print(
            "side", n, "top", newick(top), "eligible", count, "distinct", len(data), flush=True
        )
        P = np.array(sorted(data), dtype=np.int32)
        cuts = clades(top)[1][:-1]
        high = [i for i, (x, y) in enumerate(cuts) if (x | y).bit_count() > 2]
        extra = [i for i in range(n - 2) if i not in high]
        require(len(check_strata(P, high, extra, k, cap)) == 0)


def signed_at(t, layout):
    # |#agreements - #disagreements| at each optimized split of t.
    p = position(layout)

    def walk(g):
        if isinstance(g, int):
            return 0, [p[g]]
        a, A = walk(g[0])
        b, B = walk(g[1])
        z = sum(1 if i < j else -1 for i in A for j in B)
        return a + b + abs(z), A + B

    return walk(t)[0]


def classes(t):
    # Standardized plane shape after forgetting all leaf labels.
    if isinstance(t, int):
        return [("", (t,))]
    return [
        ("(" + x + "," + y + ")", u + v)
        for a, A in classes(t[0])
        for b, B in classes(t[1])
        for x, u, y, v in ((a, A, b, B), (b, B, a, A))
    ]


def groups(top):
    # With root fixed, keep 16 classes of 16 layouts for the exceptional shape.
    by = {}
    for a, A in classes(top[0]):
        for b, B in classes(top[1]):
            by.setdefault((a, b), []).append(A + B)
    bins = [by[k] for k in sorted(by)]
    require(len(bins) == 16 and all(len(block) == 16 for block in bins))
    return [bins[i] + bins[j] for i, j in [(0, 15), (2, 7), (3, 3), (5, 10)]]


def dominates(u, v):
    return all(a <= b for a, b in zip(u, v))


def profiles(top, k, cap):
    # Even the uniform average summed over the grafts cannot exceed cap.
    # All other grafts cost at least the global minimum for this top shape.
    base, _ = graft_dp(top, 10)
    limit = 256 * cap - k * base
    require(limit >= 0)
    _, keep = graft_dp(top, 10, limit)
    samples = groups(top)
    vecs = set()
    count = 0
    for g, loss in near_best(keep, 1023, limit):
        count += 1
        vecs.add(tuple(sum(signed_at(g, o) for o in group) for group in samples))
    reduced = []
    for v in sorted(vecs):
        if not any(dominates(u, v) for u in reduced):
            reduced.append(v)
    print(
        "side",
        10,
        "grafts",
        k,
        "slack",
        limit,
        "eligible",
        count,
        "profiles",
        len(vecs),
        "minimal",
        len(reduced),
    )
    return reduced


def exclude(top, k, cap):
    P = profiles(top, k, cap)
    sums = {(0, 0, 0, 0)}
    for _ in range(k):
        sums = {
            (a + x, b + y, c + z, d + w)
            for a, b, c, d in sums
            for x, y, z, w in P
            if max(a + x, b + y, c + z, d + w) <= 32 * cap
        }
        print(len(sums), end=" ")
    print()
    require(not sums)


def boundaries():
    u = {n: upper_shapes(n) for n in (7, 8, 9, 10)}
    for n, arr in u.items():
        print(
            "leaves",
            n,
            "shapes",
            len(arr),
            "minimum x 256",
            arr[0][0],
            "runner up x 256",
            arr[1][0],
        )
    require([len(u[n]) for n in u] == [11, 23, 46, 98])
    require([u[n][0][0] for n in u] == [1856, 1920, 2400, 2736])
    # A crossing count one above the attained value would require
    # every layout's score to stay at or below the stated cap.
    for n, k, attained, cap in (
        (7, 9, 60, 67),
        (9, 7, 91, 68),
        (8, 8, 82, 58),
        (8, 10, 102, 74),
        (10, 8, 136, 86),
        (10, 10, 170, 108),
    ):
        require(k * comb(n, 2) - 2 * (attained + 1) == cap)
        if n == 8:
            require(k * u[n][0][0] > 256 * cap)
    verify_rectangle_side(7, 9, 67, u[7])
    verify_rectangle_side(9, 7, 68, u[9])
    for k, cap in [(8, 86), (10, 108)]:
        # Exactly one of the 98 top shapes survives the uniform test.
        eligible = [shapes(10)[j] for cost, j in u[10] if cost * k <= 256 * cap]
        require(len(eligible) == 1)
        exclude(eligible[0], k, cap)


if __name__ == "__main__":
    main = witness(7, 9, F7_9, F9_7, 907)
    witness(8, 8, F8_8, F8_8, 948)
    witness(8, 10, F8_10, F10_8, 1498)
    witness(10, 10, F10_10, F10_10, 2365)
    boundaries()
    print(json.dumps({"interval": [str(main), str(main)]}))
