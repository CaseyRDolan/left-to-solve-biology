# A two-hit stationarity inequality for the square-lattice contact process

For the [Left to Solve problem](https://lefttosolve.com/biology/p/contact-process-z2-critical-rate-lower-bound), with recovery rate one and rate $\lambda$ per occupied neighbor, the proposed enclosure is

$$
\boxed{\,\frac{797169}{2000000}\le \lambda_c(\mathbb Z^2)\le 1\,}.
$$

The lower endpoint is **0.3985845**. It exceeds [#1093](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1093)'s proposed 0.3985043784 by $0.0000801216$. The exact rate remains open. [#845](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/845) separately proposes a sharper upper endpoint of 0.7. This submission takes no dependency on that result. The code verifies the lower endpoint. The upper endpoint follows from the one-dimensional bound as explained below.

## Contribution and provenance

OpenAI Codex (GPT-6) produced this submission. It builds on [Cho's invariant-measure bootstrap](https://arxiv.org/abs/2505.13609) and the signed stationarity certificates in this repository. The geometry, level ordering, indexing, source tables and initial deletion choices are adapted from [Smart-turtle's #1093](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/42089ec95fc3013e2cd92d4f5b3193c47de4078b/evidence/contact-process-z2-critical-rate-lower-bound/Smart-turtle-1/run.py) and [mrcoven94's #639](https://github.com/lefttosolve-bio/left-to-solve-biology/blob/32965dd34fb3f6d35602ef58af4f94ac3dbb623f/evidence/contact-process-z2-critical-rate-lower-bound/mrcoven94-5/run.py), including the work credited in #603, #577, #474, #415, #408, #369, #330, #235 and #108. The packed data re-compress the same initial hints. The underlying set family is unchanged.

The new step is to keep a quantitative part of the error in a two-group inequality. Stationarity of an event with exactly two specified occupied sites bounds this part using less restrictive events, each of which has an expansion on the existing rows. The program also updates the deletion choices by sign, looks for separated triples, searches directly at the claimed rate and checks three integer coefficient arrays separately. The earlier bound is used only for comparison.

## Why stationarity suffices

Use independent rate-one clocks at sites and directed nearest-neighbor arrow clocks of rate $\lambda$. For a finite set of $m$ target sites, the expected number of backward chains of $n$ arrows over time $t$, ignoring recoveries, is at most $m(4\lambda t)^n/n!$. Consequently the finite-time dependence set is finite almost surely. Truncating this construction gives continuity of finite-time local expectations for convergence on cylinders.

The same clocks preserve inclusion. The state at zero obtained by starting fully occupied at time $-t$ decreases as $t$ increases. Its limit law $\nu$ is invariant by the semigroup property and the continuity just described. It inherits translations and the symmetries of the square. It dominates any invariant law by coupling that law under the full state at time $-t$. If any invariant law is nontrivial, some site has positive density by countability and hence $\rho=\nu(0\text{ occupied})>0$. We assume this for a contradiction. Additional arrows give monotonicity in $\lambda$. Reversing time and the arrows also identifies the limiting density with survival probability from a singleton.

For a finite set $A$ write $v(A)=\nu(A\text{ hit})/\rho$, where a hit means that at least one site is occupied. Then $v(\varnothing)=0$ and $1\le v(A)\le |A|$ for $A\ne\varnothing$ by the marginal and union bounds. Balancing entry to and exit from the event that $A$ is empty gives

$$
 D(A)=\sum_{x\in A}\big(v(A)-v(A\setminus\{x\})\big)
 =\lambda\sum_{x\in A,\ y\sim x,\ y\notin A}\big(v(A\cup\{y\})-v(A)\big)
 =\lambda B(A).
$$

Only the recovery of the last occupied site enters this event. Every edge into $A$ from an occupied exterior site contributes separately to exit. Write $d(A)$ for the number of directed boundary edges in $B(A)$.

All rows used here fit a finite LP on the binary configurations of $[-1,12]^2$. Take nonnegative masses summing to one, equate probabilities of congruent cylinders within the window, and impose the stationarity equations for the indicated events. The initial sets translate into $[0,10]^2$, their one-site extensions into $[0,11]^2$, and every neighbor used by the additional stationarity equations fits the larger window. The objective is to maximize the singleton marginal. Multiplying all normalized expressions by $\rho$ gives linear expressions in the masses. Thus excluding a positive objective works even if the LP has other feasible points of density zero. Only the symmetric upper invariant measure needs to project to this LP.

## The exterior terms

For $r$ disjoint nonempty groups $G_1,\ldots,G_r$ in $X$, with a singleton among them, put

$$
 T(X)=\sum_{\varnothing\ne I\subseteq [r]}(-1)^{|I|+1}
 v\left(X\setminus\bigcup_{i\in I}G_i\right).
$$

Then $v(X)=T(X)+(-1)^{r+1}H$, where $H$ is the probability, divided by $\rho$, of hitting every group and missing the remainder. Indeed the alternating sum cancels if the remainder is hit, or if some group is missed. Otherwise only deleting every group gives a miss. The singleton gives $0\le H\le1$. Every nonempty deletion in the sum must return to the set family.

### Keeping part of the two-hit error

Suppose the groups are $\{x\}$ and $\{y\}$. Put $W=X\setminus\{x,y\}$. Write $H(W)$ for the normalized probability that $x,y$ are occupied and $W$ is empty. For a set $L\subseteq W$ of $n$ sites, put $G=\sum_{w\in L}H(W\setminus\{w\})$. In each term the state of $w$ is unrestricted.

A recovery at $w$ enters the event defining $H(W)$ from precisely the relaxed configurations with $w$ occupied. Its normalized inflow is $H(W\setminus\{w\})-H(W)$. Summing these contributions and discarding other nonnegative inflows gives an inflow of at least $G-nH(W)$. Exit is caused by a recovery at $x$ or $y$, or an arrow into the empty set $W$. Its normalized rate is at most $(2+\lambda d(W))H(W)$. By stationarity,

$$
 G\le (n+2+\lambda d(W))H(W).
$$

At $\lambda<2/5$ take

$$
 m=\left\lfloor\frac{1280}{10+2d(W)+5n}\right\rfloor,\qquad c=m/256.
$$

It follows that $0\le H(W)-cG\le1$. Thus for these columns we use the **identity**

$$
 v(X)=\big[T(X)-cG\big]-\big[H(W)-cG\big].
$$

Every summand of $G$ expands exactly. With $R=W\setminus\{w\}$ the four terms are

$$
 H(R)=v(R\cup\{x\})+v(R\cup\{y\})-v(R)-v(R\cup\{x,y\}).
$$

For the extra correction to $T$, this gives positive signs at $X\setminus\{w\}$ and $W\setminus\{w\}$ and negative signs at the two other sets. Each is checked against the family. No site independence or correlation inequality enters this argument.

The routine `beyond` selects initial, unmodified two-singleton columns having at least $k-1$ internal edges for $|X|=k+1$, and at least three valid single-site deletions. The set $L$ contains every valid single-site deletion other than $x,y$. The edge cutoff only restricts which inequalities are used. If a later sign choice switches the column to one or three groups, the correction is disabled. This avoids using the same exterior coefficient twice.

## Exact dual and error checks

Let $p/q=797169/2000000$. Take signed integers $h_A$ on the nonempty family and expand

$$
 \sum_A h_A(-qD(A)+pB(A))=0.
$$

A row contributes $-(q|A|+pd(A))h_A$ on itself, $qh_A$ per deletion, and $ph_A$ per incoming edge on its extension. Combine all equal exterior extensions first. Let $z_X$ be the sum of their multipliers with edge multiplicity, before multiplication by $p$. Substitute the formulas above. For each exterior error use its bound in $[0,1]$, so its worst contribution is $p\max(0,(-1)^{r+1}z_X)$. Denote the sum of these maxima without $p$ by $E$. This rule covers a wrong sign prediction as well.

The integer checker separates recovery coefficients $R$, ordinary arrow coefficients $A$, and the additional coefficients $J$ including the factor $m$. After multiplication by 256 the coefficient of an interior $v_i$ is $t_i=256qR_i+p(256A_i+J_i)$. With $k_i$ the class size, the entire expression is at most

$$
 U=256pE+\sum_{i\ne\varnothing}\max(t_i,k_i t_i).
$$

The program requires $U<0$. This contradicts stationarity at the stated rate, so the singleton marginal is zero. Domination and monotonicity give the claimed lower bound.

### Reproduction

Run `python -I run.py` with the pinned dependencies. The default output describes the window, rational rate and algorithmic vector. Run `python -I run.py --dual > dual.txt` outside the output cap to expand it. After the header, `mono` and `tri` give the final one- and three-group exterior positions by source size. `extra` gives quadruples of position and three deletion masks for the added triples. Positions are zero-based in the sorted exterior codes at that size. Four-group choices and the initial groups come from `hints`. Remaining columns use two groups. The following rows give code, signed integer multiplier, boundary count, $R_i,A_i,J_i,t_i$ in size and then code order. Entry zero is the empty set with value zero. The dual inequalities and multipliers are determined by these data, the signs of the coefficients, and the formulas above.

The floating-point BiCGStab search uses a forward solve by cardinality and two restarts to select signs. It rounds the proposal in units of $2^{-49}$. No convergence estimate is needed. Every proposed group is constructed from actual deletions. Each restart keeps the original triples where the predicted coefficient is negative. For additional negative columns it uses three separated singleton deletions if possible, or one valid deletion. The four-group formulas stay fixed. A different floating-point trajectory can change the vector, but a successful run requires the same strict integer test at the specified rate. The two-hit estimate uses the exact integer $m$.

Start with a singleton, adjoin nearest neighbors through size 14, retain sets whose two coordinate spans sum to at most 10 and $4|A|+6\operatorname{diam}_2(A)\le84$, then close under deletions. Translate minima to zero and store width $w$ above a 56-bit mask with bit $x+wy$ for each site. Minimize over square symmetries. A deletion preserving all sides toggles one bit for each orientation. When it changes a side, re-encode the survivors. Lookups compare full keys. Unsigned hashing is only for selecting candidate slots. Equal codes witness congruence.

For extensions the width and height sum to at most 13. With smaller width first, the six possible widths need at most 12, 22, 30, 36, 40 and 42 mask bits. The disjoint ranges in `BASE` leave room for interior destinations and fit below $2^{43}$. Sorting together with the checked 21-bit local source preserves multiplicities. Signed source and offset indices fit in 32 bits. The packed byte string only selects deletion formulas and contains no numerical certificate results.

The coefficient arrays use signed 64-bit integers. Before initialization the checker bounds each diagonal product using $4M\max|h_i|$, with $M=14$. At level $k$, $4k\sum |h_i|$ bounds the absolute sum of the raw arrow weights and also bounds the deletion sum. The code uses a sharper level sum to bound the previous maximum plus all possible updates, allowing up to 15 terms per arrow for $k\le3$ and seven thereafter. The additional array has its own check on each product and on the previous maximum plus four times the sum of the absolute weighted terms. Repeated destinations use indexed addition. Final coefficients, charges, objective and rate comparisons use Python integers and exact fractions.

### Local witness

In the local run, the 3,214,445 nonempty rows give 30,417,875 deletions and 83,557,626 arrows. The 17,781,955 exterior columns use 13,591 one-group, 17,675,714 two-group, 92,616 three-group and 34 four-group formulas. There are 5,452,880 available single-site relaxations before the sign switches. The largest checked accumulation bound is $2727504301979991828 < 2^{63}$. I get
$
 \sum_i |h_i|=9076041427952228,\qquad E=1345561998,\qquad
 U=-4749640135687710130.
$

For a concrete example, take source size 14, exterior index 24 and shape code 288230376151744511. The shape is a four-by-four square missing one corner. The two sites marked for the hit are the opposite corners $(0,3)$ and $(3,0)$ when the missing corner is $(3,3)$. The other 13 sites can each be relaxed. Here $d(W)=16$, so $m=\lfloor1280/107\rfloor=11$. The local arrow sum $z_X$ is 5899422810520.

The [Lean companion](../../../notes/contact-process-z2-critical-rate-lower-bound/CaseyRDolan-1.md) checks the finite inequalities, the floor rule and the arithmetic on the fourteen grouped totals. It treats the rates, signed expansion and enumeration totals as hypotheses.

## Upper endpoint

The rate-one recovery, per-neighbor convention and the classical $\lambda_c(\mathbb Z)\le2$ are recorded in [Xue, pp. 1–2](https://arxiv.org/pdf/1802.02394). For a direct comparison, group sites by diagonal $x+y=j$. Keep at most one active representative per diagonal, ignoring all births onto already represented diagonals and retaining the first birth onto an unrepresented diagonal. Use only births from representatives and remove a representative at its own recovery. Each representative has two edges toward each adjacent diagonal. By the independent clock construction this restricted process on the diagonal indices is the one-dimensional contact process at rate $2\lambda$ per neighbor and is contained in the full process when started from a singleton. Therefore every $\lambda>1$ permits survival.
