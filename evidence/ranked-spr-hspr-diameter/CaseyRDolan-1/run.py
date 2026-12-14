"""Exact ranked-tree distances and checks of the swap saving bound."""

import argparse
import hashlib
import json
from collections import Counter, deque
from itertools import combinations


def check(condition, message):
    if not condition:
        raise ValueError(message)


def make_pair(k, q):
    """Make k rank pairs, followed at the bottom by a q-cycle if requested."""
    check(k >= 1 and (q == 0 or (k >= 4 and q >= 2)), "parameters")
    n = 3 + 2 * k + q
    root = 2 * n - 2
    center = root - 1
    s = [-1] * root
    t = [-1] * root
    s[center] = t[center] = root
    # Each unfilled terminal is the directed arc (target parent, source parent).
    wires = Counter({(root, root): 1, (center, center): 2})
    X = [root] + [center - 2 * j for j in range(1, k + 1)]
    Y = [root] + [x + 1 for x in X[1:]]
    blocks = []

    def split(old, new):
        # Old terminal i becomes a cherry at new[i+1] in S and new[i] in T.
        blocks.append(new)
        for i, (a, b) in enumerate(old):
            v, w = new[i], new[(i + 1) % len(new)]
            check(wires[a, b] > 0, "missing wire")
            wires[a, b] -= 1
            t[v], s[w] = a, b
            wires[v, w] += 2

    for j in range(1, k + 1):
        outer = j - 2 if j % 2 else j - 1
        inner = j - 1 if j % 2 else j - 2
        first = (X[outer], Y[outer]) if j > 1 else (root, root)
        second = (Y[inner], X[inner]) if j > 2 else (center, center)
        split([first, second], [X[j], Y[j]])
    # Clockwise from the root. New intervals alternate between the two ends.
    seq = list(range(1, k + 1, 2)) + list(reversed(range(2, k + 1, 2)))
    circle = [root] + [X[i] for i in seq] + [center] + [Y[i] for i in reversed(seq)]
    if q:
        A, B = (X, Y) if k % 2 else (Y, X)
        left, mid, small = [(A[i], B[i]) for i in (k, k - 1, k - 3)]
        y = list(range(n, n + q))
        check(q in (6, 7), "bottom cycle")
        split([left, mid] + [small] * (q - 5) + [mid, left, mid[::-1]], y)
        after = {
            left[0]: y[:1],
            mid[0]: y[1:2],
            small[0]: y[2:-2],
            small[1]: y[-2:-1],
            mid[1]: y[-1:],
        }
        circle = [u for v in circle for u in [v] + after.get(v, [])]
    before = [[] for _ in range(root + 1)]
    leaf = 0
    for (a, b), cnt in sorted(wires.items()):
        for _ in range(cnt):
            s[leaf], t[leaf] = b, a
            before[b].append(leaf)
            leaf += 1
    check(leaf == n, "wire count")
    z = [u for v in circle for u in before[v] + [v]]
    return n, s, t, z, blocks[::-1]


def children(n, p):
    root = 2 * n - 2
    check(len(p) == root, "bad parent-array length")
    ch = [[] for _ in range(root + 1)]
    for x, h in enumerate(p):
        check(n <= h <= root and x < h, "invalid edge")
        ch[h].append(x)
    check(all(len(ch[i]) == 2 for i in range(n, root + 1)), "not binary")
    return ch


def score_gap(s, t, z):
    check(sorted(z) == list(range(len(s) + 1)), "order")
    pos = [0] * len(z)
    for i, x in enumerate(z):
        pos[x] = i

    def score(p):
        return sum(pos[x] < pos[h] for x, h in enumerate(p))

    return score(s) - score(t)


def paths(n, s, t, blocks):
    """Write literal moves in both metrics. Generate HSPR from S's child table."""
    ch = children(n, s)
    hpath = []
    rpath = []
    for block in blocks:
        check(block == list(range(block[0], block[0] + len(block))), "nonconsecutive block")
        check(all(x < block[0] for r in block for x in ch[r]), "nested in block")
        rpath.extend(block[:-1])
        a, b = ch[block[0]]
        carry = a
        for v, w in zip(block, block[1:]):
            c, d = ch[w]
            hpath.extend(((v, carry, c), (v, b, d)))
            carry = v
        hpath.append((block[-1], carry, a))
        # Rotate the children in this block and update the identifiers seen above.
        old = [ch[v] for v in block]
        shift = dict(zip(block, block[-1:] + block[:-1]))
        for v in block:
            ch[shift[v]] = old[v - block[0]]
        for h in {s[v] for v in block}:
            ch[h] = [shift.get(c, c) for c in ch[h]]
    return hpath, rpath


def replay(n, s, t, hpath, rpath):
    """Check from scratch, one move at a time, without using the blocks."""
    children(n, t)
    p = s.copy()
    for v, x, y in hpath:
        check(n <= v < len(p) and 0 <= x < v and 0 <= y < v and p[x] == v < p[y], "HSPR move")
        p[x], p[v], p[y] = p[v], p[y], v
    check(p == t, "HSPR endpoint")
    p = s.copy()
    ch = children(n, p)
    for v in rpath:
        w = v + 1
        check(n <= v < w < len(p) and p[v] != w, "illegal rank swap")
        h, j = p[v], p[w]
        if h != j:
            ch[h][ch[h].index(v)] = w
            ch[j][ch[j].index(w)] = v
        p[v], p[w] = j, h
        ch[v], ch[w] = ch[w], ch[v]
        for i in (v, w):
            for x in ch[i]:
                p[x] = i
    check(p == t, "rank-swap endpoint")


def rank_inversions(n, s, t):
    """Compare unranked topology by child sets and count inversions independently."""
    sc, tc = children(n, s), children(n, t)
    labels = {tuple(sorted(tc[v])): v for v in range(n, len(t) + 1)}
    dest = list(range(n))
    for v in range(n, len(s) + 1):
        key = tuple(sorted(dest[x] for x in sc[v]))
        check(key in labels, "topology changed")
        dest.append(labels[key])
    check(sorted(dest) == list(range(len(dest))), "rank permutation")
    # Fenwick tree for the inversion count.
    fen = [0] * (n + 1)
    inv = 0
    for v in reversed(dest[n:]):
        x = v - n + 1
        a = x - 1
        while a > 0:
            inv += fen[a]
            a -= a & -a
        while x <= n:
            fen[x] += 1
            x += x & -x
    return inv


def witness(k, q):
    n, s, t, z, blocks = make_pair(k, q)
    hpath, rpath = paths(n, s, t, blocks)
    replay(n, s, t, hpath, rpath)
    h = score_gap(s, t, z)
    r = rank_inversions(n, s, t)
    check(h == len(hpath) and r == len(rpath), "bound/path mismatch")
    check(h == 3 * k + (2 * q - 1 if q else 0) and h - r == n - 3, "family formula")
    if q:
        check(h == 3 * (n - 2) // 2 + 1, "conjecture comparison")
    # A shorter RSPR path, with swaps first, could afford at most one HSPR.
    check(3 * (r - 1) - 4 < h, "two-HSPR exclusion")
    return dict(n=n, S=s, T=t, order=z, HSPR=hpath, swaps=rpath)


def near_diameter(n):
    """Two interleaved circular partitions plus an optional final partial turn."""
    check(n >= 8, "near-diameter sizes")
    M = 1 << (n.bit_length() - 1)
    reserve = int(n != M)
    if n == M + 2:
        M //= 2
    rem = n - M - reserve
    root = 2 * n - 2
    joint = root - reserve
    a, b = joint - 1, joint - 2
    s, t = [-1] * root, [-1] * root
    s[a] = s[b] = t[a] = t[b] = joint
    if reserve:
        s[joint] = t[joint] = root
    wires = Counter({(a, a): 2, (b, b): 2, (root, root): reserve})
    circle = [a, b, joint]
    interleaved = [a, b]
    top = b
    blocks = []

    def insert(old):
        nonlocal top
        q = len(old)
        check(q >= 2, "empty round")
        new = list(range(top - q, top))
        top -= q
        blocks.append(new)
        for i, (x, y) in enumerate(old):
            u, v = new[i], new[(i + 1) % q]
            check(wires[x, y] > 0, "missing arc")
            wires[x, y] -= 1
            s[v], t[u] = y, x
            wires[u, v] += 2
        return new

    def angles():
        d = len(interleaved)
        return [(x, interleaved[(i + 2) % d]) for i, x in enumerate(interleaved)]

    def expand(markers):
        return [u for v in circle for u in [v] + markers.get(v, [])]

    while len(interleaved) < M // 2:
        old = angles()
        one = insert(old)
        two = insert(old)
        pairs = {x: [y, z] for x, y, z in zip(interleaved, one, two)}
        circle = expand(pairs)
        interleaved = [v for x in interleaved for v in pairs[x]]
    if rem:
        old = angles()
        markers = {}
        if rem > len(old) + 1:
            whole = insert(old)
            markers = {x: [y] for x, y in zip(interleaved, whole)}
            rem -= len(old)
        check(2 <= rem <= len(old) + 1, "partial round")
        part = insert(old[: rem - 1] + [(root, root)])
        for i, u in enumerate(part):
            x = interleaved[i % len(old)]
            if i == len(old):
                # Last point just before the first new point in the same gap.
                markers[x].insert(0, u)
            else:
                markers.setdefault(x, []).append(u)
        j = markers[interleaved[0]]
        j.insert(j.index(part[0]) + 1, root)
        circle = expand(markers)
    elif reserve:
        circle.append(root)
    check(top == n, "rank count")
    before = [[] for _ in range(root + 1)]
    leaf = 0
    for (x, y), count in sorted(wires.items()):
        for _ in range(count):
            s[leaf], t[leaf] = y, x
            before[y].append(leaf)
            leaf += 1
    check(leaf == n, "terminal count")
    z = [u for v in circle for u in before[v] + [v]]
    hpath, rpath = paths(n, s, t, blocks[::-1])
    replay(n, s, t, hpath, rpath)
    h, r = score_gap(s, t, z), rank_inversions(n, s, t)
    check(h == len(hpath) and r == len(rpath), "long pair")
    check(h == 2 * (n - 4 - reserve) - len(blocks) and h - r == n - 4 - reserve, "long formula")
    check(h >= 2 * n - 8 - 2 * (n.bit_length() - 1), "near diameter")
    return dict(n=n, S=s, T=t, order=z, HSPR=hpath, swaps=rpath)


def census(n):
    """Enumerate full labelled graphs. Quotient only the choice of BFS source."""
    root = 2 * n - 2
    states = []

    def merge(live, parents, v):
        if len(live) == 1:
            states.append(bytes(parents))
            return
        for a, b in combinations(live, 2):
            parents[a] = parents[b] = v
            merge([x for x in live if x != a and x != b] + [v], parents, v + 1)

    merge(list(range(n)), [0] * root, n)
    ids = {p: i for i, p in enumerate(states)}
    check(len(ids) == len(states), "duplicate history")
    horiz = []
    swaps = []
    reps = []
    for j, p in enumerate(states):
        if list(p[:n]) == sorted(p[:n]):
            reps.append(j)
        ns = []
        for x, v in enumerate(p):
            if v == root:
                continue
            for y in range(v):
                if p[y] > v:
                    new = bytearray(p)
                    new[x], new[v], new[y] = p[v], p[y], v
                    ns.append(ids[bytes(new)])
        check(len(set(ns)) == (n - 1) * (n - 2), "degree")
        horiz.append(ns)
        extra = []
        for v in range(n, root - 1):
            if p[v] == v + 1:
                continue
            new = bytearray(p)
            new[v], new[v + 1] = p[v + 1], p[v]
            for child, h in enumerate(new):
                if h in (v, v + 1):
                    new[child] = 2 * v + 1 - h
            extra.append(ids[bytes(new)])
        swaps.append(extra)
    both = [x + y for x, y in zip(horiz, swaps)]

    def bfs(s, edges):
        dist = [-1] * len(states)
        dist[s] = 0
        queue = [s]
        for v in queue:
            d = dist[v] + 1
            for w in edges[v]:
                if dist[w] == -1:
                    queue.append(w)
                    dist[w] = d
        check(len(queue) == len(states), "disconnected")
        return dist

    H = R = gap = 0
    same = 0
    for start in reps:
        dh = bfs(start, horiz)
        dr = bfs(start, both)
        H = max(H, max(dh))
        R = max(R, max(dr))
        gap = max(gap, max(a - b for a, b in zip(dh, dr)))
        # For each re-ranking, count permutation cycles including fixed points.
        queue = deque([(start, tuple(range(n - 2)))])
        used = {start}
        while queue:
            i, idx = queue.popleft()
            same += 1
            visited = set()
            cycles = 0
            for j in range(n - 2):
                if j not in visited:
                    cycles += 1
                    while j not in visited:
                        visited.add(j)
                        j = idx[j]
            check(dh[i] <= 2 * (n - 2) - cycles, "re-ranking inequality")
            pos = 0
            for j in range(n - 3):
                if states[i][n + j] != n + j + 1:
                    target = swaps[i][pos]
                    pos += 1
                    if target not in used:
                        used.add(target)
                        b = list(idx)
                        b[j], b[j + 1] = b[j + 1], b[j]
                        queue.append((target, tuple(b)))
    check(H == 3 * (n - 2) // 2 and R <= H and gap <= n - 2, "diameters or swap saving")
    return n, len(states), len(reps), H, R, gap, same


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--leaves", type=int, default=10000)
    parser.add_argument("--long", action="store_true", help="choose the near-diameter family")
    parser.add_argument("--witness", action="store_true")
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    if not args.quick:
        print("n, histories, source shapes, H diameter, R diameter, max saving, rerankings")
        for m in range(2, 8):
            print(census(m), flush=True)
        for k in range(1, 65):
            witness(k, 0)
            if k >= 4:
                for q in (6, 7):
                    witness(k, q)
        for size in range(8, 258):
            near_diameter(size)
        for size in [10000, 65536]:
            long = near_diameter(size)
            print(
                f"Second family n={size}  HSPR={len(long['HSPR'])}  rank-only path={len(long['swaps'])}"
            )
    n = args.leaves
    if args.long:
        obj = near_diameter(n)
    else:
        check(n >= 17, "choose at least 17 leaves")
        q = 6 if n % 2 else 7
        obj = witness((n - 3 - q) // 2, q)
    h = len(obj["HSPR"])
    r = len(obj["swaps"])
    data = json.dumps(obj, separators=(",", ":"), sort_keys=True)
    if args.witness:
        print(data)
    sign = "<=" if args.long else "="
    bound = ">=" if args.long else "="
    print(f"n={n}  HSPR={h}  RSPR{sign}{r}  saving{bound}{h-r}  proposed={3*(n-2)//2}")
    print("Witness SHA-256", hashlib.sha256(data.encode("ascii")).hexdigest())
    print(json.dumps({"interval": [str(h), str(h)]}))


if __name__ == "__main__":
    main()
