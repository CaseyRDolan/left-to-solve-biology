# Maximum tanglegram crossing numbers within four complete grids

The main result is a pair of 63-leaf rooted binary trees for which **every layout has at least 907 crossings**, with an explicit layout attaining 907. The claim file gives the interval [907, 907] for this pair. Thus the unrestricted maximum satisfies γ(63) ≥ 907.

The program also proves that 907 is the largest minimum among all complete 7 × 9 grids. It establishes three more exact maxima in the grid families below. All four numbers are lower bounds for the unrestricted problem. Other structures at the same sizes could do better.

| Leaves | Complete grid | Different row and column | Same column | Same row | Exact grid maximum |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 63 | 7 × 9 | 756 | 60 | 91 | **907** |
| 64 | 8 × 8 | 784 | 82 | 82 | **948** |
| 80 | 8 × 10 | 1,260 | 102 | 136 | **1,498** |
| 100 | 10 × 10 | 2,025 | 170 | 170 | **2,365** |

## How to reproduce

Run `python -I run.py` with Python 3.12 and NumPy. The program needs no input files or network access. The first four lines of output each give a pair of Newick trees, their identity matching, and two attaining orders. The following lines report the exhaustive checks. The final JSON line gives the point interval for the 63-leaf pair. Each tree and graft appears literally in the source. Finding them used a search over grafts and integer optimization. Verification uses the displayed trees and exhaustively checks the upper bounds from scratch.

## The grid and its minimum

There is one leaf for each cell (i,j) of an m × n rectangle. Its label is i × n + j, with zero-based indices. On the left the m rows form a binary top tree. Each row is replaced with its own binary tree on the n columns, called a graft. The right tree interchanges rows and columns. All top trees and all grafts are free to vary. Both occurrences of the same cell are matched.

For two rows and two columns, exactly one of the two diagonals of the rectangle crosses. The number contributed by pairs in different rows and columns is therefore always C(m,2) C(n,2).

Pairs within one column depend only on the row top tree and the graft in that column. The analogous statement holds for pairs within a row. These two optimization problems use disjoint sets of flips, so the two minima can be attained simultaneously.

For a fixed top order, consider a graft split A | B. Let x be the number of pairs in A × B with the B leaf first in the top order. The best local cost is min(x, |A||B| − x). A pair separates at exactly one split, its lowest common ancestor, so all split costs can be minimized independently. The program enumerates all top orders, minimizes the sum over the grafts for each order and selects the best. It then verifies that every clade is consecutive in the attaining orders and directly counts inversions of the full matching.

## Upper bounds over all grid shapes and matchings

Let p be the number of leaves of a top tree and k the number of grafts on these labels. For a top layout o, define the score of a graft G by

    D(G,o) = sum over its splits A | B of abs(|A||B| − 2x).

The minimum crossing count on this side is

    (k C(p,2) − max_o sum_G D(G,o)) / 2.

Consequently a proposed crossing count at least h requires a sum of scores at most B = k C(p,2) − 2h **at every top order**. The check disproves these requirements for the first unattained counts on each side.

| p | k | Attained | h to exclude | B | Method |
| ---: | ---: | ---: | ---: | ---: | --- |
| 7 | 9 | 60 | 61 | 67 | Refinement |
| 9 | 7 | 91 | 92 | 68 | Refinement |
| 8 | 8 | 82 | 83 | 58 | Mean |
| 8 | 10 | 102 | 103 | 74 | Mean |
| 10 | 8 | 136 | 137 | 86 | Four tests |
| 10 | 10 | 170 | 171 | 108 | Four tests |

### Mean and enumeration

Orient the top splits uniformly and independently. For a graft split A | B and a top split X | Y the signed coefficient is

    |A ∩ X| |B ∩ Y| − |B ∩ X| |A ∩ Y|.

Indeed, pairs that separate at this top split contribute with opposite signs depending on which of A and B meets X. Multiplying the coefficients by the corresponding independent signs and summing gives the signed difference at the graft split. Taking the mean absolute value requires at most 256 sign patterns after fixing one nonzero sign by symmetry. The program works in units of 1/256. The expectation routine may discard coefficient signs and zeros since the signs are uniform.

For every top shape, dynamic programming over subsets finds the smallest mean score of any graft. A singleton costs zero. At each nontrivial subset try every unordered bipartition, adding its mean split cost and the two child minima. Interchanging the two children is immaterial. Recursively pairing shapes of sizes a and p−a with a ≤ p−a generates every unordered top shape, once per pair of child shapes. Fixing its labeling loses nothing because every labeled graft is considered.

| p | Top shapes | Smallest mean score × 256 | Second smallest × 256 |
| ---: | ---: | ---: | ---: |
| 7 | 11 | 1,856 | 1,888 |
| 8 | 23 | 1,920 | 2,112 |
| 9 | 46 | 2,400 | 2,560 |
| 10 | 98 | 2,736 | 2,784 |

For a top shape with minimum scaled mean b, reject it if kb > 256B. This alone settles both 8-leaf sides. Otherwise each graft can exceed b by at most 256B − kb since all remaining grafts cost at least b. The excess at any node is the excess of that split with optimal children plus the two child excesses. All three are nonnegative. Recursing through them with the remaining budget enumerates every admissible graft. Different grafts with identical score vectors are interchangeable. Repetitions are always permitted.

### Seven and nine leaves

The full reversal of a top order preserves all scores. Fix the root and group the other orders by the flips above the cherries, where a cherry is a pair of sibling leaves. Replace each graft by the sums of its scores in those groups. A group containing q orders can contribute at most qB across the k grafts. This is a necessary test even before refining the groups.

The coarse search orders the profiles by total. Give each profile a weight equal to its total minus the smallest total. The total weight of a feasible multiset is bounded by E, the sum of the coordinate limits minus k times that smallest total. Sort the k choices, allowing repeats. Split them into a prefix of the lowest-weight entries of length l = ceil(k/2) and the remaining r choices. The prefix has weight at most floor(lE/k) by averaging. Its last weight is at most floor(E/(r+1)) because the last prefix member and all r suffix members weigh at least that much. The program enumerates all such prefixes and all suffixes of weight at most E. For each suffix, bit sets intersect the allowable prefix indices for the index ordering and each coordinate limit. This preserves every feasible multiset.

Reveal one cherry flip at a time. Each old coordinate splits into two new coordinates whose sum is the old one. Every refinement must come from one of the retained multisets. At p = 7 the program tries the entire Cartesian product of its possible refinements. At p = 9 each old profile has at most two refinements and the halves exchange under the two choices, both checked in the program. For a singleton both halves agree. With combined sum S and signed difference d, requiring both child totals to be at most L is equivalent to |d| ≤ 2L − S. The program tests all 128 sign choices with integer matrix multiplication, then sorts and deduplicates multisets. Empty output at any stage proves impossibility.

| Top tree in zero-based labels | Eligible grafts | Distinct vectors | Coarse survivors | After one flip | After two flips |
| --- | ---: | ---: | ---: | ---: | ---: |
| `((0,(1,2)),((3,4),(5,6)))` | 624 | 416 | 72 | 0 | 0 |
| `((0,1),((2,3),(4,(5,6))))` | 208 | 144 | 39 | 156 | 0 |
| `((0,(1,2)),(3,(4,(5,6))))` | 184 | 168 | 0 | 0 | 0 |
| `((0,(1,2)),((3,(4,5)),(6,(7,8))))` | 9,168 | 4,084 | 189,078 | 454,680 | 0 |

### Ten leaves

Only the shape `(((0,1),(2,(3,4))),((5,6),(7,(8,9))))` survives the mean test. Four necessary inequalities suffice. Fix the root, erase leaf labels from each displayed child, serialize each remaining plane shape with empty strings for leaves and parentheses and commas for internal nodes, and sort the pairs of shape strings. This gives 16 classes of 16 orders. Use the four pairs of class indices (0,15), (2,7), (3,3), (5,10), with indices starting at zero. The third test counts class 3 twice. Each coordinate is a sum over 32 orders with multiplicity and hence at most 32B for a feasible multiset. These tests can be chosen freely because the hypothesized bound must hold on every order.

Discard a vector if a coordinatewise smaller vector is available. Any feasible choice would remain feasible after such replacements. Starting at zero, add one retained vector at a time, dropping sums that exceed a coordinate limit. All contributions are nonnegative. The 8-graft case has 832 eligible grafts, 21 vectors, 15 minimal vectors and zero terminal sums. The 10-graft case has 3,632 eligible grafts, 58 vectors, 21 minimal vectors and zero terminal sums.

## Arithmetic and scope

All crossing counts, masks and subset calculations use integers. NumPy uses signed 32-bit arithmetic for the refinement. Each individual unscaled score there is at most 36. A combined sum over at most nine grafts and 128 orders is at most 41,472. Even twice that fits easily. The large masks are arbitrary-precision Python integers. The final interval has width zero. The replay is deterministic.

These graphs model the display of paired phylogenetic trees. No statement about particular biological samples follows from the count.

## Related work

The [Left to Solve problem](https://lefttosolve.com/biology/p/tanglegram-maximum-crossing-number) asks for better examples or exact maxima. See [Czabarka, Liu and Székely](https://arxiv.org/abs/2307.04309) for published bounds. The grid and average arguments build on the public contributions in [#184](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/184), [#390](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/390) and [#394](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/394). The latter two also motivate the search over graft profiles.

The 63- and 64-leaf counts improve on 889 and 944 in [#213](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/213) and [#211](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/211), respectively. The restricted 10 × 10 upper bound closes the 2,365–2,367 interval in #390. These comparisons concern those submissions and do not assert priority over all other work. This computation and proof were developed with OpenAI Codex.
