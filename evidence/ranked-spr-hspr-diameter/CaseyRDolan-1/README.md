# How many moves can rank swaps save?

**Two rankings of the same labelled branching pattern on 10,000 leaves are exactly 14,998 HSPR moves apart and exactly 5,001 RSPR moves apart.** Rank swaps save 9,997 moves. The proposed HSPR diameter formula gives 14,997. The singleton interval in `claim.json` is the **HSPR distance of this particular pair**.

When branches record the ancestry of a set of species, the tree topology tells us which groups share ancestors. The ranks put the branching events in chronological order. Here both trees encode exactly the same groups, including their leaf labels. Only the order of the events changes.

Write $H(S,T)$ for HSPR distance and $R(S,T)$ for the distance when swaps of consecutive incomparable ranks are also permitted. Define $G(n)$ as the maximum of $H(S,T)-R(S,T)$ over pairs on $n$ leaves. The two distances in this subtraction are always evaluated on the same pair.

## Results

1. For all $n\ge2$, $G(n)\le n-2$. Some maximizer has identical unranked topology at both ends. For every $n\ge17$ we construct a pair with that property and
   $$H=\lfloor3(n-2)/2\rfloor+1,\qquad R=H-(n-3).$$
   Hence **$n-3\le G(n)\le n-2$** for all those sizes. The lower bound still holds if we restrict to pairs violating the proposed HSPR formula.
2. A second construction gives a pair with identical unranked topology for every $n\ge8$ with
   $$H\ge2n-8-2\lfloor\log_2 n\rfloor,\qquad H-R\ge n-5.$$
   At powers of two the exact value for this pair is $H=2n-4-2\log_2 n$. Thus even with the labelled topology fixed, HSPR distance can come within $O(\log n)$ of the unrestricted upper bound $2(n-2)$.

| Family | Leaves | Proposed HSPR formula | Exact HSPR | RSPR | Saving |
|---|---:|---:|---:|---:|---:|
| First | 17 | 22 | 23 | 9 | 14 |
| First | 18 | 24 | 25 | 10 | 15 |
| First, primary certificate | 10,000 | 14,997 | 14,998 | 5,001 | 9,997 |
| Second | 10,000 | 14,997 | 19,967 | 9,969 to 9,972 | 9,995 to 9,998 |
| Second | 65,536 | 98,301 | 131,036 | 65,502 to 65,504 | 65,532 to 65,534 |

The earlier [nine-leaf result](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/39) already refutes the formula. [PR 624](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/624) counts eight-leaf pairs going from 9 to 3 and [PR 232](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/232) studies larger diameter witnesses. Here the goal is to quantify the largest saving across sizes and exhibit large distances from changing ranks alone. The remaining one-move gap for $G(n)$ and the general diameters are open in this analysis.

## Moves and the two elementary bounds

Use leaf identifiers $0,\ldots,n-1$ and internal identifier $n+i-1$ for rank $i$. The root has identifier $2n-2$. We use the graph of [Collienne, Whidden and Gavryushkin, *Ranked Subtree Prune and Regraft*](https://doi.org/10.1007/s11538-023-01244-2), specifically Theorem 2 for moves, Corollary 2 for the general diameter bound and Theorem 10 for ordering swaps.

Write $p$ for the parent array. In a horizontal move $(v,x,y)$ we have $x,y<v$ and $p(x)=v<p(y)$. Put $h=p(v)$ and $j=p(y)$. Simultaneously change the parents of $x,v,y$ to $h,j,v$. This promotes $x$ and grafts its sibling next to $y$. The rank of the root has no nontrivial move. A rank swap interchanges consecutive internal identifiers in both the children and parents of edges, provided the two vertices are nonadjacent.

One rank swap costs at most three horizontal moves. For consecutive incomparable vertices $v,w$ in increasing rank order with children $(a,b),(c,d)$ respectively, use

$$ (v,a,c),\quad(v,b,d),\quad(w,v,a). $$

The moves remain legal if the two original parents coincide. Consequently an RSPR path with $s$ swaps and $t$ horizontal moves implies $H\le3s+t$.

For any linear order $z$ of **all** identifiers write $C(x,y)=[x<_z y]$ and $A(p)=\sum_{x\ne\text{root}}C(x,p(x))$. The drop under a horizontal move is

$$
(C(x,v)+C(v,h)-C(x,h))-(C(y,v)+C(v,j)-C(y,j)).
$$

Each parenthesis is zero or one by transitivity. Thus $H(S,T)\ge A(S)-A(T)$. This score is from [PR 298](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/298). A linear order and a path whose length equals the gap certify exact distance even for trees too large for full graph search.

## The universal upper bound on savings

Take a shortest RSPR path. By Theorem 10 we may put its $s$ swaps first, reaching $U$, and its $t$ horizontal moves last. Every part of a shortest path is shortest between its endpoints. Thus $R(S,U)=s$ and

$$H(S,T)-R(S,T)\le H(S,U)-s.$$

In particular a maximum saving can be witnessed by two rankings of the same labelled topology. Let $m=n-2$. Let $\pi$ send each nonroot internal rank of $S$ to the rank of the same unranked vertex of $U$, and let $c$ count its cycles including fixed points. We prove

$$ H(S,U)\le 2m-c. $$

Since a transposition changes the cycle count by one, $s\ge m-c$. Subtracting gives the desired $G(n)\le m$.

### Proof of the re-ranking inequality

We specialize the directed paths and cycles of [PR 298](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/298) and give the routing argument here. Choose a primary and a secondary child at each nonroot internal vertex of the unranked tree, consistently in both rankings. Direct source edges down and target edges up. Join each source leaf to its identically labelled target leaf. Regard the two source root branches as input ports and the two target root branches as output ports. At each nonroot internal rank $r$ add a cross edge from the target copy of $r$ to the source copy of $r$.

In the source route the incoming edge from the parent to the primary child and the incoming cross edge to the secondary child. In the target route the primary child to the parent and the secondary child to the outgoing cross edge. These local pairings decompose the edges into two open paths and closed trails. After crossing at $r$, follow the secondary branch and then primary branches to a leaf. On the target side the route retraces that same unranked path back up to the vertex of rank $\pi(r)$ and takes its cross edge. Hence there are exactly $c$ closed trails. Every closed trail has a cross edge.

Process the lowest remaining rank and then contract its aligned pair of leaves to a single labelled leaf. A solution of the contracted problem lifts by restoring that pair and raising subsequent ranks by one. Retain the routing choices at all surviving vertices. The following rule realizes the bypasses of the two removed vertices. Here $(x,y)$ are the primary and secondary source children, $(u,w)$ are the corresponding target children, and each ordered pair in the table means **promote the first leaf and graft at the second**, at the current rank.

| Shared children | Moves in order | Closed trails lost |
|---|---|---:|
| None | $(x,w)$ then $(y,u)$ | 0 |
| Only $x=u$ | $(x,w)$ then $(y,x)$ | 0 |
| Only $x=w$ | $(y,u)$ | 0 |
| Only $y=u$ | $(x,w)$ | 0 |
| Only $y=w$ | $(x,u)$ | 1 |
| Both | None | At most 1 |

To check the table, let $h,k$ be the source and target slots holding this rank. Each leaf is a connection between one source slot and one target slot. With no shared leaf, $h$ connects to the former target slot of $x$, the former source slot of $w$ connects to the target slot of $y$ through the cross edge, and the source slot of $u$ connects to $k$. Those are precisely the three connections after the two moves and contraction. If $x=u$, the first leaf returns to the cherry in the second move, connecting $h$ to $k$ and leaving the secondary connection intact. If $x=w$ or $y=u$, tracing through the common leaf joins two of the three connections, so the single displayed move suffices. If $y=w$, that leaf closes the cross edge into a cycle and the other two connections remain. When both leaves agree as a set only $h$ to $k$ remains. The slots distinguish parallel incidences, even when they share a parent.

All grafts go to an outside leaf at that step. Suppressing along the routes preserves every closed trail that leaves the removed part. A wholly removed closed trail must use the sole removed cross edge. The moves spent plus the number of closed trails lost are at most two in each row. After $m$ contractions no cross edge remains. Summing proves $H(S,U)+c\le2m$.

## A construction that adds $2q-1$ horizontal moves

Use the circular score interpretation in [PR 434](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/434). For every nonroot vertex $x$, draw clockwise arcs $p_T(x)\to x\to p_S(x)$. Cut just before the first point in the order. The number of these arcs crossing the cut is

$$ D=2n-2-A(S)+A(T). $$

A leaf can always be placed immediately before its source parent, breaking ties by label. Its two arcs then act as one clockwise arc from its target parent to its source parent. Call this a wire $(a,b)$, with a full turn if $a=b$. We keep the internal points in a circle and postpone placing the leaves until the end.

Select $q\ge2$ distinct wires $(a_i,b_i)$, allowing equal endpoints on different wires. Put new points $v_0,\ldots,v_{q-1}$ in this cyclic order with the property that the clockwise segment from $v_i$ to $v_{i+1}$ lies strictly inside wire $i$, with indices modulo $q$. These $q$ segments partition one full turn. Give the points a consecutive block of ranks below all the old internal ranks, increasing with $i$.

Replace the leaf of wire $i$ by a cherry rooted at $v_i$ in the target and $v_{i+1}$ in the source. Use the same two fresh leaf labels on both sides. Thus the unranked tree stays common. This replaces the old arc by

- the two outside portions $a_i\to v_i$ and $v_{i+1}\to b_i$ from the new internal edges, and
- two copies of the middle portion $v_i\to v_{i+1}$ from the two new leaf wires.

Together the extra middle portions add exactly one turn to $D$. The leaf count increases by $q$, so the score gap increases by $2q-1$. Old leaf placements can be chosen afresh because the wire endpoints determine their cut counts.

### Paths for the block

The new cherries are incomparable. Move the lowest one to the highest rank in the block by $q-1$ consecutive swaps. This rotates the child pairs into their target ranks. Contracting those cherries now recovers the old pair. Later expansions merely replace these children by lower subtrees, which can travel intact. Process the newest block first. The total swap count equals the sum of $q-1$ over blocks, also the inversion count of the re-ranking since no two blocks interleave in rank.

Here is the horizontal version, used in `paths`. Denote the original children of $v_0$ by $a,b$. At $v_0$ promote $a$ and then $b$, grafting successively at the two children of $v_1$. The vertex $v_1$ now has children $v_0,b$. At each $v_i$ for $1\le i\le q-2$ promote $v_{i-1}$ and then $b$, grafting successively at the two original children of $v_{i+1}$. This restores $v_{i-1}$ to the old parent of $v_i$ and leaves $v_{i+1}$ with children $v_i,b$. Finally at $v_{q-1}$ promote $v_{q-2}$ and graft at $a$. The two original children $a,b$ are reunited under $v_{q-1}$ in the old position of $v_0$. All original block parents are above the entire block and the original children are below it. Each graft therefore spans the required rank. This uses $2q-1$ moves, exactly the increase in the lower bound. Starting with identical trees, induction gives equality in the HSPR bound for the full construction.

## First family, with exact RSPR as well

Start with three leaves, the root $P$ and its internal child $C$. There is one loop at $P$ and two at $C$. Perform $k$ blocks of size two, with new points $X_j,Y_j$ at step $j$. A forward wire of pair $j$ goes from $X_j$ to $Y_j$ and a reverse wire goes from $Y_j$ to $X_j$. There are two copies of each at creation.

Place the points clockwise in the order

$$P,\ X_{i_1},\ldots,X_{i_k},\ C,\ Y_{i_k},\ldots,Y_{i_1},$$

where the index list has the odd indices in increasing order followed by the even indices in decreasing order.

- At step 1 use the loop at $P$ and one loop at $C$. At step 2 use a forward wire of pair 1 and the other loop at $C$.
- For odd $j\ge3$ use the forward wire of pair $j-2$ and the reverse wire of pair $j-1$. For even $j\ge4$ use the forward wire of pair $j-1$ and the reverse wire of pair $j-2$.

Each forward segment of the new pair is contained strictly within the chosen forward wire and its complement strictly within the chosen reverse wire. This follows from the order of the indices, which places each new interval between its two predecessors. A loop at $P$ or $C$ covers the indicated segment at the initial steps. Each odd pair supplies forward wires only to the next two steps, and each even pair supplies reverse wires only to the next two steps. In particular the supplies suffice.

After these blocks alone we have $n=2k+3$, $H=3k$ and $R=k$ by the three-move simulation bound. A final block makes the horizontal distance exceed the proposed formula.

For $k\ge4$ write $(A_i,B_i)=(X_i,Y_i)$ if $k$ is odd and $(Y_i,X_i)$ otherwise. In cyclic order starting at $A_k$ the six selected points occur as

$$A_k,\ A_{k-1},\ A_{k-3},\ B_{k-3},\ B_{k-1},\ B_k.$$

Let $J,L,M$ be the wires $A_i\to B_i$ for $i=k,k-1,k-3$ respectively. We have both copies of each, and one copy of the reverse of $L$. Indeed pair $k$ is new and the other two pairs contributed only their opposite direction to the preceding steps. The reverse of $L$ was used just once.

For $q=6$ or $7$, take the wires in the order

$$J,\ L,\ \underbrace{M,\ldots,M}_{q-5},\ L,\ J,\ L^{\rm rev}.$$

In the five successive gaps between the displayed six points put $1,1,q-4,1,1$ new points, respectively, in block order. The circular segment condition holds directly. This gives

$$n=3+2k+q,\qquad H=3k+2q-1,\qquad R\le r=k+q-1.$$

To see that $R=r$, suppose a path of length at most $r-1$ exists. With $t$ horizontal moves its horizontal simulation has length at most $3(r-1)-2t$. For $q=6,7$, $3(r-1)-4<H$. Thus $t\le1$. A single nontrivial horizontal move changes the unranked labelled tree. The pruned subtree acquires a different sibling leaf set, since the old and new siblings lie on distinct branches spanning the same rank. Swaps preserve the unranked tree, so $t=1$ is impossible. A path with only swaps requires at least $r$ moves by the inversion count. This proves the two exact distances.

Choose $q=6$ for odd $n\ge17$ or $q=7$ for even $n\ge18$ and $k=(n-3-q)/2$. Substitution gives the asserted excess of one and saving of $n-3$.

## Second family, with horizontal distance near $2n$

Begin with a balanced four-leaf tree with two cherries. Use their two internal points to form two circular partitions, initially a one-point partition each. A one-point partition has a single full-turn arc. Each partition arc is present as two wires. The two sets of endpoints alternate.

In a full round suppose the two partitions have $d$ endpoints in total. List the endpoints $z_0,\ldots,z_{d-1}$ in circular order. The old wires go from $z_i$ to $z_{i+2}$ modulo $d$. Use one copy of every wire in a block of length $d$, putting $v_i$ strictly between $z_i$ and $z_{i+1}$. Each $v_i\to v_{i+1}$ lies strictly inside the required old wire. Repeat with the other copies in a second length-$d$ block, placing $v'_i$ strictly between $v_i$ and $z_{i+1}$. The two new circular partitions alternate and again every arc occurs twice. Unused internal points may sit anywhere in the indicated gaps.

Each round doubles the number of leaves. After $t$ rounds the core has $M=4\cdot2^t$ leaves and has used $2t$ blocks. The two original cherry ranks are fixed. By the block calculation the horizontal distance is $2(M-4)-2t=2M-4-2\log_2 M$ and the swap path costs $M-4-2t$.

### Intermediate sizes

For any $n\ge8$ let $B$ be the largest power of two at most $n$. If $n=B$, use the core directly. Otherwise, add one fixed parent above the initial four-leaf tree with a spare leaf on its other side. Its wire is a loop at the new root. This root's location in the auxiliary circle is free until the loop is used.

Use a core of size $M=B$ except when $n=B+2$, in which case take $M=B/2$. Put $r=n-1-M$ and $d=M/2$. Then $r=0$ or $2\le r\le2d+1$. If $r>d+1$, first use one complete block of size $d$ from the next round, reserving the other copies. Decrease $r$ by $d$. If $r$ is positive we now have $2\le r\le d+1$.

For this last block take the first $r-1$ old wires in their circular order and close with the spare loop. Put point $v_i$ in the gap just after $z_i$ for $0\le i<r$ (indices modulo $d$). When $r=d+1$, put $v_d$ just before $v_0$ in the same gap. Put the spare root immediately after $v_0$ and before $v_1$. The first $r-1$ segments lie inside their old wires and the closing segment avoids the root. This proves feasibility even at the exceptional size $B+2$.

Let $e=0$ for a power of two and $1$ otherwise, and let $b$ be the number of blocks. There are at most $2\lfloor\log_2 n\rfloor-2$ blocks. We have

$$ H=2(n-4-e)-b,\qquad R\le n-4-e-b.$$

This proves both claimed bounds. The intervals for $R$ in the table use $H-(n-2)\le R$ and the explicit swap path. The length of that path is the minimum among paths using swaps alone. A shorter path using both kinds of moves is not ruled out for this family.

## Reproduction and error analysis

Run with Python 3.12. Only standard-library modules are used.

```sh
python3 -I run.py
python3 -I run.py --quick --leaves 17 --witness
python3 -I run.py --quick --leaves 10000 --witness
python3 -I run.py --quick --long --leaves 65536
```

The default checks the 10,000-leaf first-family pair. With `--quick --witness` the first output line is a JSON object. `S` and `T` are the two parent arrays omitting the root entry, `order` is the auxiliary order from first to last, `HSPR` contains the triples $(v,x,y)$, and each entry of `swaps` is the lower of the two consecutive identifiers. The SHA-256 of the compact, key-sorted JSON line, excluding its newline, is `b4cd4bdd26aaf7415c47a36e303910bc78eec343a59626890feff3d1e62a03ec` for the primary pair. The last line of a run gives the interval for the selected HSPR distance.

The verifier checks every parent, degree and rank, evaluates the ascent score directly on the completed labelled endpoints, constructs both paths and replays them from scratch without access to the schedule of blocks. It also matches unordered child sets bottom up and counts rank inversions by an independent Fenwick-tree calculation. All comparisons are exact integers. Digests identify the witnesses and play no part in the proof. The large instances use matching upper and lower certificates in place of enumerating an infeasible state space.

The default run also checks every size from 8 through 257 for the second family, both choices of the last block for $4\le k\le64$ in the first, and the two-swap-rank construction without that block for $1\le k\le64$. It generates both full labelled graphs through seven leaves. Permuting the leaf labels preserves both distances, so sorting leaf parents suffices to pick source representatives while retaining every target. For each such source the program also traverses its rank-only component and checks the cycle inequality against the BFS distances.

| Leaves | Labelled trees | Sources | H diameter | R diameter | Maximum saving |
|---|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 0 | 0 |
| 3 | 3 | 1 | 1 | 1 | 0 |
| 4 | 18 | 2 | 3 | 2 | 2 |
| 5 | 180 | 5 | 4 | 4 | 2 |
| 6 | 2,700 | 16 | 6 | 5 | 4 |
| 7 | 56,700 | 61 | 7 | 7 | 4 |

As an additional development check, I compared each of the 59,602 labelled states at these sizes against both neighbour sets from the [authors' rankedSPR project](https://github.com/lenacoll/rankedSPR) using [treeOclock's C implementation](https://github.com/bioDS/treeOclock/blob/HEAD/spr.c) (Git blob `2704c6f139e26b4a0680e7728f9ad79711fb0d40` for `spr.c`). They agreed exactly. The C move functions also replayed both paths on the 17, 18, 9,999 and 10,000 leaf first-family examples and the 10,000 and 65,536 leaf second-family examples. The external C code is unnecessary for the standalone check.

Prepared with OpenAI Codex (GPT-6). The directed pairing method and single-order score build on [woud420's PR 298](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/298). The circle interpretation builds on [TheBeems' PR 434](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/434). All endpoint arrays, move sequences and small-graph results are generated locally.

