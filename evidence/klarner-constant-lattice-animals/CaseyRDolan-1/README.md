# Counting extra contacts in a lattice animal

I propose the strict upper bound $\lambda<4.15418$ for the [square lattice animal problem](https://lefttosolve.com/biology/p/klarner-constant-lattice-animals). The comparison is with the pending $4.1543999$ of [#1081](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1081). The lower endpoint in the output is the [Barequet, Rote and Shalah bound](https://geometry.stanford.edu/lgl_2024/papers/brs-lg4-15/brs-lg4-15.pdf) from the problem statement. Only the upper endpoint is claimed as a contribution.

Two changes contribute. For small perimeter I count every known neighbor of the site being queried. This gives a local code with two global constraints, one from the earliest discovery in each block and one from the boundary of the block. For large perimeter I keep the full width-16 upper calculation and use a selected subgraph of a taller transfer for the savings. This makes it possible to check 14 rows in the return calculation within the memory budget.

Run `python3 -I run.py` with assertions enabled and the repository dependencies. It generates every table in memory. The computation checks local code weights, constructs the strip and return estimates, verifies their inequalities including tails, and performs the final comparisons in rational arithmetic. The mathematical arguments justifying the checks follow. The accompanying note contains a Lean proof of the finite coding lemma with explicit hypotheses.

## AI disclosure

OpenAI Codex (GPT-6) generated this contribution, including the mathematical argument, the verifier changes and the Lean note. The program builds on prior contributors’ work as credited below. Local checks do not constitute independent review.

## Exploration

An animal is a finite nonempty edge-connected set of lattice sites, up to translation. Let $n$ be its number of sites, $P$ its number of edges to vacant sites, and $I$ its number of internal edges. Then $I=2n-P/2$. Write $Z=I-(n-1)=n+1-P/2$.

Put the lexicographically least occupied site at the origin. Label it occupied and put it in a queue. At each step choose a queued site $u$ with the most already processed neighbors, breaking ties lexicographically. Query every unlabelled neighbor of $u$ in a fixed direction order, mark each answer and enqueue the new occupied sites. Then move $u$ from queued to processed. The exploration uses just the first priority of [#1081](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1081), following [#971](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/971) and [#400](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/400).

The same decisions are made by a decoder who has seen the answers so far. Connectivity ensures that when the queue empties all occupied sites have been found. Thus transcripts are injective and prefix-free. The occupied site $u$ conducting a query is called the parent of the queried site.

At a query, let $a$ and $c$ be the numbers of other already labelled neighbors of the queried site that are occupied and vacant respectively, excluding its parent. Thus $a+c\le3$. Call a query isolated when $a+c=0$. Write $F$ for the number of isolated queries and $S$ for the number of occupied answers with $a>0$.

Two identities are useful.

* The sum of $a$ over occupied answers equals $Z$. Every occupied site except the origin has a parent edge, giving $n-1$ edges. Every other internal edge is counted at its later discovery endpoint.
* Summing $1+a$ over vacant answers and $c$ over occupied answers gives $P$. For each occupied-vacant edge, charge it once at the later label. At a vacant answer the parent supplies the additional one. A vacant neighbor of a newly labelled occupied site was already known and contributes to $c$.

## Why there are two budgets

I claim
$$
 F+S\le n+3,\qquad 3F+2Z\le 3(n+3).
$$

Let $m$ count processed neighbors when selecting $u$. If a query at $u+d$ has a perpendicular unit direction $e$ with $u+e$ processed, then $u+d+e$ already has a label, so the query is not isolated. With $m=1$ the only possible isolated query points directly away from that neighbor. With $m\ge2$ there is no such query, since at most one processed neighbor can be collinear with a still unlabelled neighbor.

After processing the origin, partition the order into blocks beginning with one $m=1$ step and including all following $m\ge2$ steps up to the next $m=1$ step. Every queued site has a processed neighbor, and the first step after the root, if present, has $m=1$. The root can generate at most four isolated queries, and each block at most one.

Fix a block $C$ and let $A$ be the sites processed before it. At this boundary every queued site has exactly one neighbor in $A$ by the selection rule. Every occupied site still unlabelled has none. The same statement holds after the block, or the exploration has ended. In particular, **every internal edge between distinct blocks is a parent edge**. At the boundary just after its earlier block, the later endpoint is queued and has exactly one processed neighbor. Its parent must be that neighbor. The observation also covers edges incident to the root.

Order the sites of $C$ by discovery, which need not be processing order. The first one cannot have had any extra known occupied neighbor at discovery. Such an edge would be a nonparent edge, hence internal to $C$ by the preceding paragraph, with an earlier discovery endpoint in $C$. Consequently at most $|C|-1$ sites in the block contribute to $S$. Here contributions to $S$ are assigned to the block of the discovered site, while contributions to $F$ are assigned to the block of the querying parent. Summing gives $F+S\le4+(n-1)$.

Write $b_C=|C|$, let $d$ be the number of sites of $C$ with no neighbor in $A$, let $e_C$ count its internal edges, and let $H$ count edges from $C$ to the complement of $A\cup C$, including vacancies. Exactly $d$ parent edges are internal to $C$. Thus the number $Z_C$ of nonparent edges in $C$ satisfies
$$
 4b_C=2e_C+b_C-d+H,\qquad Z_C=e_C-d,\qquad
 2Z_C=3b_C-H-d.
$$

Each site loses at most one edge to $A$. On the top row of $C$ every site has an upward edge leaving $C$, so even after allowing one loss per site, the row contributes at least its two horizontal end edges in total. The bottom row contributes at least two by the same count if distinct. In a single row there is also a downward edge at each site, giving at least three in total. This proves $H\ge3$ even for a singleton. Hence $2Z_C\le3(b_C-1)$. Sum over blocks, using that all nonparent edges are internal to blocks, to obtain the second budget. If $n=1$ both budgets hold directly.

## A local code

Use the exact rationals
$$
 s=0.6042,\quad x=(1-s)/s,\quad y=x+s,\quad
 \tau=1.16835,\quad \eta=1.014679,\quad \alpha=y/\eta^3.
$$
The last four quantities $y,\tau,\eta,\alpha$ exceed one. At a query with counts $a,c$, put $D_0=y$ if isolated and $D_0=1$ otherwise. Assign the two branch weights
$$
 w_{\rm vac}=\frac{s^{1+a}}{D_0},\qquad
 w_{\rm occ}=\frac{x s^c \tau^a}{D_0\alpha^{[a>0]}}.
$$
`exploration` checks positivity and $w_{\rm vac}+w_{\rm occ}\le1$ for all ten pairs. Products down any finite prefix-free family therefore sum to at most one, by induction on its decision tree. At fixed $n$ the family is finite.

The weight of each animal is
$$
 \frac{x^{n-1}s^P\tau^Z}{y^F\alpha^S}.
$$
The two budgets are used simultaneously. Since $y=\alpha\eta^3$,
$$
 y^F\alpha^S\eta^{2Z}
 =\alpha^{F+S}\eta^{3F+2Z}\le y^{n+3}.
$$
Every transcript thus weighs at least $x^{n-1}s^P(\tau\eta^2)^Z/y^{n+3}$. Put $\rho=p/q=141/88$. For $P\le\rho n$, use $0<s<1$ and $\tau\eta^2>1$ to bound this below by
$$
 \frac{\tau\eta^2}{xy^3}
 \left(\frac{x}{y}s^\rho(\tau\eta^2)^{1-\rho/2}\right)^n .
$$
The reciprocal of the parenthesized factor bounds the limsup of the $n$th roots of the counts in this class.

## Return calculation for large perimeter

### Dependencies and changes

The large-perimeter part uses the [pinned proof of mrcoven94-17, #971](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/b4a393df30db1311d9cd69954f7c093208da4dcb/evidence/klarner-constant-lattice-animals/mrcoven94-17/README.md#strip-decomposition-and-edge-weights), from “Strip decomposition and edge weights” through the end of “Integer arithmetic and memory architecture in the strip calculation”. In particular the endpoint codes, exclusions, directional return comparisons and tail induction are dependencies. The implementation adapts [Smart-turtle's #1081 verifier](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/791615ea797ad1078622b19047799325da0ca185/evidence/klarner-constant-lattice-animals/Smart-turtle-1/run.py), itself adapted from [#971](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/b4a393df30db1311d9cd69954f7c093208da4dcb/evidence/klarner-constant-lattice-animals/mrcoven94-17/run.py). Credit also goes to their predecessors including #961, #959, #951, #478 and TheBeems #400. The constants and changes below replace the corresponding ones in those arguments.

The upper transfer, with width $16$ and seam spacing $D=15$, is unchanged from #1081. In particular its frontier tables are complete. The interior site and edge weights $z_i,h_i,v_i$, the scan parameters including $b=0.291154$, and the endpoint prices are unchanged. A seam run of length $l$ now pays $\beta^l/Q$ with
$$
 \beta=0.291047,\qquad Q=1.107063.
$$
The distinction between $b$ and $\beta$ matters. The main scan still scales continuations with $b$. Every singleton allowance, rebate, revised price and savings comparison involving the actual seam price is recomputed. The verifier checks the forced-singleton condition, the return caps and all $7\cdot6\cdot21=882$ comparisons. The largest required $Q$, rounded up to twelve decimal places, is $1.107029098149$. The two tail envelopes are tested at length 21. For lengths beyond that cutoff the uncorrected normalized continuation is dominated by the envelope, with extra multiplier $\beta/b\le1$ per step. The last length-specific saving from code 7 occurs at length 20.

### A smaller graph for lower sums

Only the lower sums for deductions in `reflection_gain` use the following modifications.

1. Use base height $H=14$ and span 36. The base is connected and contains the mark on row zero. The opposite seam at row 15 stays vacant. The extension argument in #971 now uses anchors on row 13, with row 14 alone available for extension. Allocate an anchor's column and also the preceding column if it has no anchor. These blocks are disjoint. A one-column block may add the site above the anchor or leave it vacant. For two columns the code enumerates all four subsets and tests connectivity to the anchor. Prices include the site and vertical factors and all within-block horizontal edges. At a left edge the factor $\min(1,h_{14})$ is safe whether or not the adjacent block contributes an edge. Removing row 14 recovers the base. The seam and first two interior rows, on which the exclusion tests depend, are unaffected.
2. Generate the entire height-14 transition graph, then choose up to 214,000 states in each layer. A transition between selected states keeps its exact original coefficient and successor under the renumbering. A transition to a dropped state goes to the reject slot $-2$. Acceptance $-1$ remains separate. Retain the empty state at index zero and use the selected original packed words for the code-7 test. Each retained list is strictly increasing. There is no identification of two distinct partition states.
3. This is a restriction to a subset of base paths in the nonnegative lower sums. Each retained path lifts by its layer indices to one original path with the same choices and prices. A discarded path earns no saving. The same selected graph is used in every pass, with forward and backward vectors using that graph on their respective sides of each cut. In particular, terms cancelled and replaced in the short-gap computation use the same old vector on the same graph. Selection is independent of the mark, endpoint tests, rebates and iteration. In each direction the restriction is applied before taking the lower sum. It never deletes a path from a sum used to upper-bound the full scan. Increasing the base height can therefore be combined with a smaller state list without assuming that any discarded state is unreachable.
4. `thin_returns` chooses the lists by nine short integer sweeps in each direction. This is a ranking heuristic only. It uses a fictitious seam factor $1/2$, clips scores and sorts by a product of forward and backward scores. Any such lists containing the empty state would work for the argument in item 3. The actual return vectors start afresh. In the selection sweeps the entries are at most $2^{36}$, transition multipliers at most $2^{24}$, and there are fewer than $2^{21}$ inputs and at most four alternatives per layer. After the right shift, even a scatter to a single target is below $2^{59}$. The clipped score product is at most $2^{62}$ and the special score for state zero is $2^{62}+1$.
5. The return unit is $2^{-34}$ and the transition unit remains $2^{-24}$. All lower products round down. Vector dot products are recombined in Python integers with denominator $2^{68}$. The selected lengths remain below $2^{18}$, so the height-12 dot-product guards of #971 apply unchanged. The other overflow guards and upward rounding of the full scan are unchanged.

### From the scan to a growth rate

For clarity, the strip argument is used as follows. For each placement, decompose the animal into connected pieces in consecutive closed strips as in #971. A newly visited seam run creates a marked call across that seam. The shared run fixes the displacement, so the ordered pieces reconstruct the animal. For each mark and pair of endpoint codes, the recomputed upper sum after allowable deductions, multiplied by $\beta^l$, is at most $Q$ times the proposed call bound. The comparison for a blocked singleton uses its exact weight. The inequalities give the call bounds by induction at any finite depth. The forward and backward supersolutions give a finite sum at the unmarked root. Taking increasing depth limits for nonnegative weights gives a finite placement sum.

The products use the **full reflected arrays** in the verifier. With $h_i,z_i$ indexed from 1 to 14 and $v_i$ from 1 to 15, write
$
 B=\left(\prod_{i=1}^{7}h_i\right)^2
   \left(\prod_{i=1}^{7}v_i\right)^2 v_8,\qquad
 J=\beta B\left(\prod_{i=1}^{7}z_i\right)^2,\qquad K=QB.
$
Here $v_1=v_{15}=0.782$ and the middle factor $v_8=1.067$ occurs once. Thus $K\approx0.965710651$. The squares in these formulas come from reflection within the strip. The following count over two orientations is a separate step.

Multiply placement weights over the $D$ phases in each of two orientations. Every site receives every site weight twice, including $\beta$. Each internal edge receives $B$ once, and horizontal and vertical runs total $P/2$ by counting exposed ends. This gives $J^{2n}K^{-P/2}$. The geometric mean is bounded by the arithmetic mean for each animal, so the sum over animals of $J^{n/D}K^{-P/(4D)}$ is finite. Since $0<K<1$, the growth rate for $P>\rho n$ is at most $J^{-1/D}K^{\rho/(4D)}$.

## Strict comparisons

At $U=4.15418$ the program uses integers and rational arithmetic to verify
$$
 (Ux)^{2q}s^{2p}(\tau\eta^2)^{2q-p}>y^{2q},
 \qquad U^{4Dq}J^{4q}>K^p,\qquad 0<K<1 .
$$
The approximate class bounds are $4.154137701$ and $4.154179960$, respectively. The strict tests use the exact rationals. Since the limsup growth rate of a sum of two nonnegative sequences is at most the greater of their two limsup growth rates, these comparisons give $\lambda<U$.

The Lean note covers the lattice boundary estimate, the two budgets given block data, the ten local comparisons, the finite coding inequality and the two final integer cross-products. Assigning the data to the exploration, the strip argument, the implementation of the transfer and the final limit argument remain mathematical and computational review items.
