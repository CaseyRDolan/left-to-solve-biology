# How far must a successful defense divert the fire?

**Partial result for the [one-firefighter honeycomb problem](https://lefttosolve.com/biology/p/hexagonal-grid-firefighter-one-per-turn).** In any finite containment, at least **21** distinct boundary vertices must have first-contact deadlines later than their ordinary distances from the source. At least one must be delayed by **22 turns or more**. More generally, at least $23-2j$ of them must have delay at least $2j$ for $1\le j\le11$. The sum of delays is at least **242**.

This is a restriction on **every** successful play, including one that takes arbitrarily long. It comes from an exact, sharp bound on how far the fire must spread in three specified directions in its first 38 turns. The possibility of containment after large detours stays open.

## Coordinate bound

Use triples of integers whose sum $b$ is zero or one. Add a coordinate unit at sum zero and subtract one at sum one. In the notation of [#81](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/81), take $(i,j,b)\mapsto(-i,-j,i+j+b)$. Write $C_t$ for all sites burnt through turn $t$, including the origin at time zero. Keep $C_t$ constant after a stop.

For the three coordinates write $A_i=\max_{C_t} x_i$ and $a_i=-\min_{C_t}x_i$. For **every** permutation $(i,j,k)$ the following inequalities hold.

$$
 A_i+A_j+a_k\ \ge\ \min(19,\lceil t/2\rceil),\qquad
 a_i+a_j+A_k\ \ge\ \min(19,\lfloor t/2\rfloor).
$$

In particular the minimum of the six sums is at least 19 from turn 38 onwards. The two bounds are separately sharp through turn 38. This differs from bounding the total size of an enclosure. It guarantees a lower bound even on the three extents pointing *away* from any candidate for the most distant site.

### The finite test

Work with root $(0,0,e)$ for $e=0,1$. In the second case use the grid isometry $(x,y,z)\mapsto(-x,-y,1-z)$ from the ordinary root. For $0\le B\le18$, put $T=2B+1+e$. Test whether a defender can keep all burns through $T$ in

$$
 x\le p,\quad y\le q,\quad z\ge e-r,\qquad
 p,q,r\in\mathbb N,\quad p+q+r=B,\quad p\le q.
$$

If the corresponding sum of three observed extents is at most $B$, enlarge the bounds to use the slack and swap $x,y$ if necessary. This gives a tested triple. Thus failure of every test proves both inequalities by monotonicity in time. For the detour theorem **only the tests at $B=18$ are needed**.

To see sharpness, protect the following sites on turns $2k+1,2k+2$, respectively, for $k\ge0$.

| Root type | Odd turn | Even turn |
|---|---|---|
| $e=0$ | $(1,-k,k)$ | $(-k,k+1,-1)$ |
| $e=1$ | $(-k,k,0)$ | $(1,-k-1,k+1)$ |

These are the exterior neighbours of $x\le0, z\ge e$, listed at their ordinary distances from the root. Each can be paid for in time. The maximum of $y$ in that sector is attained by alternating $+y$ and $-x$, starting with the step allowed by the root color. This is the familiar two-ray idea of [Gavenčiak, Kratochvíl and Prałat, §3.2](https://arxiv.org/pdf/1305.7076). An explicit simulation appears below.

## Why the enumeration is exhaustive

The deadline reduction and exchanges adapt thatoneguy006's [desk notes #1722 and #1732](https://lefttosolve.com/api/desk/board?problem=hexagonal-grid-firefighter-one-per-turn&since=1721) and [TheBeems #346](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/346). The exterior is compulsory in this test, so an exchange opening an exterior vertex would be invalid. We only open interior guards. The program below needs no closing-order estimate or previously reported numerical lower bound.

**Time cutoff.** Let $D(v)$ be ordinary distance to the forbidden exterior. For $v=(x,y,z)$ of color $b$ it equals

$$
 \max\{0,\min(2(p-x)+1+b,\ 2(q-y)+1+b,\ 2(r+z-e)+2-b)\}.
$$

Each coordinate can move in a given direction only on alternate turns. Always taking that step when possible attains each individual bound. A visit at time $s$ matters only when $s+D(v)\le T$. Every prefix of a path reaching the exterior by $T$ meets this test, since $D$ changes by at most one per edge. Thus we may omit every other visit, including irrelevant contacts with shielded vertices. Every relevant visit is detected on its first arrival or earlier.

**Deadlines.** Fix a set of shielded sites. Spread as if they were blocked from the start, retaining only relevant visits. A shield's deadline is the first date a relevant path would hit it with all preceding sites unshielded. Drop shields with no such deadline. A successful play gives a set preventing escape with at most $s$ deadlines through each date $s$. Conversely these inequalities allow placing the shields in deadline order. Any first violation of this comparison would require reaching a shield before its assigned turn by a path with unshielded predecessors. An irrelevant path cannot reach such a shield before a relevant deadline. Spare turns can be spent arbitrarily far away.

**Exchange for interior shields.** If any successful set exists, choose one minimizing the vector of cumulative deadline counts through $1,\ldots,T$ lexicographically. This is a finite choice inside the radius-$T$ ball. Let $v$ be an interior shield first hit at $d$. It has an earlier burnt neighbour. Each of its other two neighbours is harmless for this exchange if any of the following holds.

* It was reached unshielded by $d+1$.
* It was already shielded with deadline at most $d+1$.
* A visit to it at $d+1$ would be irrelevant.

Neither of those two neighbours can be harmless. Otherwise open $v$. If there is one remaining non-harmless neighbour, shield it, retaining its shield if already present. A newly opened route first reaches $v$ no earlier than $d$. A continuation through a harmless burnt site cannot improve the old arrival there, because one can use the old prefix to that site and the same suffix. If a new shield blocks that old prefix, then it could previously be reached by $d+1$, contrary to its choice. An irrelevant continuation cannot matter. A harmless shield is already due by the earliest new contact. Thus there is at most one new or accelerated obligation, due no earlier than $d+1$, and no new escape. This replaces a deadline at $d$ by at most one later deadline, a contradiction.

**Batches.** On a date, force every newly exposed exterior vertex to be a shield. Among the relevant new interior candidates, join two if they share a neighbour outside the old burns and shields. The two must have the same decision. If one were shielded and the other burnt, their common neighbour would be harmless for the shield by the next turn, even if its visit were irrelevant. Therefore enumerate whole connected components. Disallow shielding a component if any member has two old burnt contacts, touches an old shield, or has an onward neighbour that is out of time. These are precisely the exclusions needed by the replay. At each step keep only subsets fitting the cumulative deadline budget. All other candidates burn. An empty relevant wave or reaching the horizon would leave an unresolved branch, causing the program to fail.

## From the six sums to the detour theorem

Suppose a play has a finite final burn $C$ and let $G$ be the set of **all** its exterior neighbours, including those in holes. Put $K=|G|$ and $W=\sum_i(A_i+a_i)$ for the final extents.

**Projection count.** We have $K\ge W+3$. Each coordinate has consecutive occupied levels by connectivity. At each occupied $x$ level choose a site of $C$ maximizing $y-z$. Following $+y$ at color zero or $-z$ at color one gives an exterior neighbour on that line. Cycle the coordinates for the other two families. Each chosen neighbour identifies its level within a family. To check that different families never choose the same neighbour $v$, consider a color-one $v$ chosen for $x$. Then $v-e_y$ is burnt and $v-e_z$ is absent by maximality. The $y$ mark would require $v-e_z$ burnt, the $z$ mark would require $v-e_y$ absent. At color zero the two conditions for $x$ are that $v+e_z$ is burnt and $v+e_y$ absent, with the same cyclic exclusion. This proves the count.

**Radius.** Ordinary distance from the origin is $\rho(v)=\sum_i|v_i|$. The lower bound follows from unit steps. Alternating positive and negative target steps realizes equality since the positive count exceeds the negative count by zero or one. If every mixed sum is at least $m\ge1$, a burnt site uses at most $W-m$ in absolute coordinate sum. Indeed, choose signs to match it. The complementary three extents add to at least $m$. If all its coordinates have one weak sign, its radius is at most one and $W\ge2m$. Every $v\in G$ consequently has

$$
 \rho(v)\le W-m+1\le K-m-2.
$$

**Calendar.** Each $v\in G$ has a distinct positive payment turn no later than its first-contact deadline $d(v)$, one plus the least intrinsic distance in $C$ to a neighbour of $v$. The difference $d(v)-\rho(v)$ is even by bipartiteness. For integer $s\ge1$, every guard with delay below $s$ must be paid by $K-m-3+s$. Hence at least $m+3-s$ guards have delay at least $s$. Substitute $m=19$ and $s=2j-1$, then round up to an even delay. Summing the resulting eleven bounds twice gives $2(21+19+\cdots+1)=242$.

The split between the two checks matters. The C++ replay establishes the finite premise with the exchange argument above. Lean checks the projection count, connected-level argument, radius bound and calendar implications **conditional on the six sums**, including the numerical delay profile. It does not verify the search or prove the unrestricted conjecture.

## Reproduction

Run `check.cpp` with its default argument to replay the 200 cases at $B=18$. That run uses both root colors and tests through turns 37 and 38 respectively. My eight-thread replay took about four minutes. The total of 5,864,519,836 counts recursive calls, including rejected histories. No symmetry reduction other than $p\le q$ is needed. All candidate arrays have space for the full coordinate box. In at most 38 turns each coordinate changes by at most 38. The two extra cells at each end allow the common-neighbour test.

For all the smaller bounds too, use the loop below. The C++ file also works serially without OpenMP. The Python scripts check the equality examples and the first four lower bounds by direct enumeration without the exchanges. Run Lean with the repository's Lean and Mathlib 4.33.1 environment.

```sh
c++ -O3 -std=c++17 -fopenmp check.cpp -o check
export OMP_NUM_THREADS=8
for i in $(seq 0 18)
do
  ./check "$i" || exit 1
done
python3 -I sharp.py
python3 -I tiny.py
lake env lean Honeycomb.lean
```

The two visit counts in each row are for $e=0$ and $e=1$.

```text
B=0 cases=2 visits=1+2 survivors=0
B=1 cases=4 visits=4+9 survivors=0
B=2 cases=8 visits=23+36 survivors=0
B=3 cases=12 visits=76+124 survivors=0
B=4 cases=18 visits=254+390 survivors=0
B=5 cases=24 visits=766+1132 survivors=0
B=6 cases=32 visits=2392+3477 survivors=0
B=7 cases=40 visits=7067+10334 survivors=0
B=8 cases=50 visits=22546+31747 survivors=0
B=9 cases=60 visits=68997+97746 survivors=0
B=10 cases=72 visits=224449+308025 survivors=0
B=11 cases=84 visits=701379+956443 survivors=0
B=12 cases=98 visits=2311979+3065718 survivors=0
B=13 cases=112 visits=7254805+9587858 survivors=0
B=14 cases=128 visits=24063564+30954263 survivors=0
B=15 cases=144 visits=75515915+97141145 survivors=0
B=16 cases=162 visits=251208535+315521622 survivors=0
B=17 cases=180 visits=787694146+990746192 survivors=0
B=18 cases=200 visits=2627444561+3237075275 survivors=0
```

### check.cpp

```cpp
// C++17. No search library, table of answers, or heuristic cutoff.
// c++ -O3 -std=c++17 -fopenmp check.cpp -o check && ./check
// Without OpenMP this is a serial program. Use ./check 10 for a quick test.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <memory>
#include <vector>

constexpr int H = 38, W = 2 * H + 5, N = 2 * W * W;
enum Color : unsigned char { freeSite, hot, shield, pending, grouped };
struct Cell {
    int near[3];
    int last;    // last possible burn time from which the exterior is in range
};
struct Round {
    int wave[N], size;
    int batch[N], count;  // interior candidates, grouped in place
    int start[N], stop[N], choices;
    int forced[N], blocked;
};
struct Test {
    int e, p, q, r, T;
    uint64_t visits = 0;
    int deepest = 0;
    bool survived = false;
};

struct Replay {
    Cell grid[N];
    Color color[N];
    Round layer[H+1];
    Test *test;

    // At t a wave has already burned. Try every subset of the eligible
    // groups for date t+1. 'credit' is t+1 minus shields already due.
    bool subsets(int t, int i, int credit) {
        Round &u = layer[t];
        if (i < u.choices) {
            if (subsets(t, i+1, credit)) return true;
            int a = u.start[i], b = u.stop[i];
            if (b-a > credit) return false;
            for (int j=a; j<b; ++j) color[u.batch[j]] = shield;
            if (subsets(t, i+1, credit-(b-a))) return true;
            for (int j=a; j<b; ++j) color[u.batch[j]] = grouped;
            return false;
        }
        Round &v = layer[t+1];
        v.size = 0;
        for (int j=0; j<u.count; ++j) {
            int x = u.batch[j];
            if (color[x] == grouped) {
                color[x] = hot;
                v.wave[v.size++] = x;
            }
        }
        if (search(t+1, credit+1)) return true;
        for (int j=0; j<v.size; ++j) color[v.wave[j]] = grouped;
        return false;
    }

    bool search(int t, int credit) {
        ++test->visits;
        test->deepest = std::max(t, test->deepest);
        Round &u = layer[t];
        if (t == test->T || u.size == 0) return true;
        u.blocked = u.choices = u.count = 0;
        int n = 0;
        // Reuse next wave storage until the groups have been assembled.
        int *offered = layer[t+1].wave;
        for (int j=0; j<u.size; ++j) {
            for (int x : grid[u.wave[j]].near) {
                if (color[x] != freeSite) continue;
                if (grid[x].last == test->T) {
                    u.forced[u.blocked++] = x;
                    color[x] = shield;
                } else if (grid[x].last >= t+1) {
                    offered[n++] = x;
                    color[x] = pending;
                }
            }
        }
        credit -= u.blocked;
        if (credit >= 0) {
            for (int j=0; j<n; ++j) {
                int first = offered[j];
                if (color[first] != pending) continue;
                int a = u.count;
                u.batch[u.count++] = first;
                color[first] = grouped;
                bool allowed = true;
                for (int k=a; k<u.count; ++k) {
                    int contacts = 0;
                    for (int y : grid[u.batch[k]].near) {
                        if (color[y] == hot) { ++contacts; continue; }
                        if (color[y] == shield) { allowed = false; continue; }
                        for (int z : grid[y].near) {
                            if (color[z] == pending) {
                                color[z] = grouped;
                                u.batch[u.count++] = z;
                            }
                        }
                        // There must be two possible onward obligations.
                        if (grid[y].last < t+2) allowed = false;
                    }
                    if (contacts != 1) allowed = false;
                }
                if (allowed && u.count-a <= credit) {
                    u.start[u.choices] = a;
                    u.stop[u.choices++] = u.count;
                }
            }
            assert(n == u.count);
            if (subsets(t, 0, credit)) return true;
            for (int j=0; j<n; ++j) color[u.batch[j]] = freeSite;
        } else {
            for (int j=0; j<n; ++j) color[offered[j]] = freeSite;
        }
        for (int j=0; j<u.blocked; ++j) color[u.forced[j]] = freeSite;
        return false;
    }

    static int id(int x, int y, int b) {
        return b*W*W + (x+H+2)*W + (y+H+2);
    }
    void run(Test &s) {
        test = &s;
        std::fill_n(color, N, freeSite);
        // b is the sum of the three coordinates. The third is b-x-y.
        for (int x=-H-1; x<=H+1; ++x)
        for (int y=-H-1; y<=H+1; ++y)
        for (int b=0; b<=1; ++b) {
            int z = b-x-y, sign = 1-2*b;
            int distance = std::max(0, std::min({
                2*(s.p-x)+1+b, 2*(s.q-y)+1+b, 2*(s.r+z-s.e)+2-b
            }));
            grid[id(x,y,b)] = {{id(x,y,1-b), id(x,y+sign,1-b),
                              id(x+sign,y,1-b)}, s.T-distance};
        }
        int root = id(0,0,s.e);
        color[root] = hot;
        layer[0].size = 1;
        layer[0].wave[0] = root;
        s.survived = search(0,1);
    }
};

int main(int argc, char **argv) {
    int B = argc == 2 ? std::atoi(argv[1]) : 18;
    if (argc > 2 || B<0 || 2LL*B+2>H) return 2;
    std::vector<Test> table;
    for (int e=0;e<=1;++e) for (int p=0;2*p<=B;++p)
    for (int q=p;p+q<=B;++q) table.push_back({e,p,q,B-p-q,2*B+1+e});
    std::sort(table.begin(),table.end(),[](Test a, Test b) {
        return a.r != b.r ? a.r < b.r : a.p > b.p;
    });
    #pragma omp parallel
    {
        std::unique_ptr<Replay> replay(new Replay);
        #pragma omp for schedule(dynamic)
        for (int i=0; i<(int)table.size(); ++i) replay->run(table[i]);
    }
    uint64_t sum[2] = {};
    for (const Test &s : table) {
        if (s.survived) {
            std::printf("UNRESOLVED e=%d p=%d q=%d r=%d\n",s.e,s.p,s.q,s.r);
            return 1;
        }
        sum[s.e] += s.visits;
    }
    std::printf("B=%d cases=%zu visits=%llu+%llu survivors=0\n",
        B,table.size(),(unsigned long long)sum[0],(unsigned long long)sum[1]);
}
```

### sharp.py

```python
"""Check tightness of the six directional bounds by playing the full game."""
def neighbours(v):
    for axis in range(3):
        w = list(v)
        w[axis] += 1 - 2*sum(v)
        yield tuple(w)


for e in (0, 1):
    hot, guards = {(0, 0, e)}, set()
    for t in range(1, 40):
        k = (t-1)//2
        if e == 0:
            guard = (1, -k, k) if t % 2 else (-k, k+1, -1)
        else:
            guard = (-k, k, 0) if t % 2 else (1, -k-1, k+1)
        assert sum(guard) in (0, 1) and guard not in hot | guards
        guards.add(guard)
        hot |= {w for v in hot for w in neighbours(v)} - guards
        X, Y, Z = zip(*hot)
        assert (max(X), max(Y), e-min(Z)) == (0, (t+1-e)//2, 0)
    print(f"e={e} matches through turn 39, {len(hot)} sites reached")
```

### tiny.py

```python
"""Direct tests for the first four lower bounds. No exchanges or time trimming."""
from itertools import combinations


def neighbours(v):
    for j in range(3):
        p = list(v)
        p[j] += 1 - 2*sum(v)
        yield tuple(p)


def play(e, p, q, r, T):
    def dfs(t, hot, protected):
        if t == T:
            return True
        candidates = {y for x in hot for y in neighbours(x)} - hot - protected
        must = {v for v in candidates if v[0] > p or v[1] > q or e-v[2] > r}
        credit = t+1-len(protected)-len(must)
        for k in range(credit+1):
            for choice in combinations(candidates-must, k):
                more = must | set(choice)
                if dfs(t+1, hot | (candidates-more), protected | more):
                    return True
        return False

    return dfs(0, {(0, 0, e)}, set())


for b in range(4):
    for e in range(2):
        T = 2*b+1+e
        for p in range(b+1):
            for q in range(b-p+1):
                assert not play(e, p, q, b-p-q, T)
        assert play(e, 0, b, 0, T-1)
    print(f"B={b} passed for both roots")
```

### Honeycomb.lean

```lean
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval

/-!
# A geometric obstruction to containment on the honeycomb

The finite search is separate. This file proves the projection count and the
detour bounds from six inequalities on coordinate extrema, for an arbitrary
finite connected region with a feasible boundary calendar.
-/

open Finset
namespace Honeycomb
abbrev V := ℤ × ℤ × ℤ
abbrev x (p : V) := p.1
abbrev y (p : V) := p.2.1
abbrev z (p : V) := p.2.2
abbrev color (p : V) := x p + y p + z p
def Valid (p : V) := color p = 0 ∨ color p = 1
def unit (a b : ℤ) := b = a+1 ∨ b = a-1
def Step (p q : V) :=
  (unit (x p) (x q) ∧ y p = y q ∧ z p = z q) ∨
  (x p = x q ∧ unit (y p) (y q) ∧ z p = z q) ∨
  (x p = x q ∧ y p = y q ∧ unit (z p) (z q))

/-- Every nontrivial cut of C has an edge across it. -/
def Connected (C : Finset V) :=
  ∀ A : Finset V, A ⊆ C → A.Nonempty → (C \ A).Nonempty →
    ∃ p ∈ A, ∃ q ∈ C \ A, Step p q

structure Region (C G : Finset V) : Prop where
  valid : ∀ p ∈ C, Valid p
  connected : Connected C
  boundary : ∀ p ∈ C, ∀ q, Valid q → Step p q → q ∉ C → q ∈ G
  contact : ∀ q ∈ G, ∃ p ∈ C, Step p q

/-- An occupied level has a last point in a chosen transverse direction. -/
lemma lastPoint {C : Finset V} {f : V → ℤ} {i : ℤ}
    (hi : i ∈ C.image f) (h : V → ℤ) :
    ∃ p ∈ C, f p = i ∧ ∀ v ∈ C, f v = i → h v ≤ h p := by
  obtain ⟨p,hp,he⟩ := mem_image.mp hi
  obtain ⟨q,hq,hm⟩ := exists_max_image (C.filter fun v => f v = i) h
    ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  exact ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2,
    fun v hv hvi => hm v (mem_filter.mpr ⟨hv,hvi⟩)⟩

def markX (C : Finset V) (q : V) : Prop :=
  (color q = 1 ∧ (x q, y q-1, z q) ∈ C ∧ (x q, y q, z q-1) ∉ C) ∨
  (color q = 0 ∧ (x q, y q, z q+1) ∈ C ∧ (x q, y q+1, z q) ∉ C)

lemma coverX {C G : Finset V} (R : Region C G) {i : ℤ} (hi : i ∈ C.image x) :
    ∃ q ∈ G, markX C q ∧ x q = i := by
  obtain ⟨p,hp,he,hm⟩ := lastPoint hi (fun p => y p - z p)
  rcases R.valid p hp with hs | hs
  · have hc : color (x p, y p+1, z p) = 1 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p, y p+1, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [y,z] at this
      omega
    have ho : (x p, y p+1, z p-1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [y,z] at this
      omega
    refine ⟨(x p, y p+1, z p), R.boundary p hp _ (Or.inr hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · left
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho
  · have hc : color (x p, y p, z p-1) = 0 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p, y p, z p-1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [y,z] at this
      omega
    have ho : (x p, y p+1, z p-1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [y,z] at this
      omega
    refine ⟨(x p, y p, z p-1), R.boundary p hp _ (Or.inl hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · right
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho

def markY (C : Finset V) (q : V) : Prop :=
  (color q = 1 ∧ (x q, y q, z q-1) ∈ C ∧ (x q-1, y q, z q) ∉ C) ∨
  (color q = 0 ∧ (x q+1, y q, z q) ∈ C ∧ (x q, y q, z q+1) ∉ C)

lemma coverY {C G : Finset V} (R : Region C G) {i : ℤ} (hi : i ∈ C.image y) :
    ∃ q ∈ G, markY C q ∧ y q = i := by
  obtain ⟨p,hp,he,hm⟩ := lastPoint hi (fun p => z p - x p)
  rcases R.valid p hp with hs | hs
  · have hc : color (x p, y p, z p+1) = 1 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p, y p, z p+1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [z,x] at this
      omega
    have ho : (x p-1, y p, z p+1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [z,x] at this
      omega
    refine ⟨(x p, y p, z p+1), R.boundary p hp _ (Or.inr hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · left
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho
  · have hc : color (x p-1, y p, z p) = 0 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p-1, y p, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [z,x] at this
      omega
    have ho : (x p-1, y p, z p+1) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [z,x] at this
      omega
    refine ⟨(x p-1, y p, z p), R.boundary p hp _ (Or.inl hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · right
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho

def markZ (C : Finset V) (q : V) : Prop :=
  (color q = 1 ∧ (x q-1, y q, z q) ∈ C ∧ (x q, y q-1, z q) ∉ C) ∨
  (color q = 0 ∧ (x q, y q+1, z q) ∈ C ∧ (x q+1, y q, z q) ∉ C)

lemma coverZ {C G : Finset V} (R : Region C G) {i : ℤ} (hi : i ∈ C.image z) :
    ∃ q ∈ G, markZ C q ∧ z q = i := by
  obtain ⟨p,hp,he,hm⟩ := lastPoint hi (fun p => x p - y p)
  rcases R.valid p hp with hs | hs
  · have hc : color (x p+1, y p, z p) = 1 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p+1, y p, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [x,y] at this
      omega
    have ho : (x p+1, y p-1, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [x,y] at this
      omega
    refine ⟨(x p+1, y p, z p), R.boundary p hp _ (Or.inr hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · left
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho
  · have hc : color (x p, y p-1, z p) = 0 := by unfold color at *; simp only [x,y,z] at *; omega
    have hn : (x p, y p-1, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [x,y] at this
      omega
    have ho : (x p+1, y p-1, z p) ∉ C := by
      intro ha
      have := hm _ ha he
      simp only [x,y] at this
      omega
    refine ⟨(x p, y p-1, z p), R.boundary p hp _ (Or.inl hc) ?_ hn, ?_, he⟩
    · simp [Step, unit, x, y, z]
    · right
      refine ⟨hc, ?_, ?_⟩
      · simpa [x,y,z] using hp
      · exact ho

lemma coverCount {C G : Finset V} {f : V → ℤ} {m : V → Prop} [DecidablePred m]
    (h : ∀ ⦃i⦄, i ∈ C.image f → ∃ q ∈ G, m q ∧ f q = i) :
    (C.image f).card ≤ (G.filter m).card := by
  have hsub : C.image f ⊆ (G.filter m).image f := by
    intro i hi
    obtain ⟨q,hq,hm,he⟩ := h hi
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hm⟩,he⟩
  exact (card_le_card hsub).trans card_image_le

theorem projectionCount {C G : Finset V} (R : Region C G) :
    (C.image x).card + (C.image y).card + (C.image z).card ≤ G.card := by
  classical
  let X := G.filter (markX C)
  let Y := G.filter (markY C)
  let Z := G.filter (markZ C)
  have hx : (C.image x).card ≤ X.card := coverCount (fun _ h => coverX R h)
  have hy : (C.image y).card ≤ Y.card := coverCount (fun _ h => coverY R h)
  have hz : (C.image z).card ≤ Z.card := coverCount (fun _ h => coverZ R h)
  have hxy : Disjoint X Y := by
    simp only [disjoint_left, X, Y, mem_filter, markX, markY]
    grind
  have hxz : Disjoint X Z := by
    simp only [disjoint_left, X, Z, mem_filter, markX, markZ]
    grind
  have hyz : Disjoint Y Z := by
    simp only [disjoint_left, Y, Z, mem_filter, markY, markZ]
    grind
  have hs : X ∪ Y ∪ Z ⊆ G := union_subset
    (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hc := card_le_card hs
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hxz,hyz⟩),
    card_union_of_disjoint hxy] at hc
  omega

structure Extrema (C : Finset V) (f : V → ℤ) (lo hi : ℤ) : Prop where
  bounds : ∀ p ∈ C, lo ≤ f p ∧ f p ≤ hi
  left : lo ∈ C.image f
  right : hi ∈ C.image f

lemma noGaps {C : Finset V} (hc : Connected C) {f : V → ℤ} {l h : ℤ}
    (ext : Extrema C f l h) (hs : ∀ p q, Step p q → f q ≤ f p + 1) :
    h+1-l ≤ ((C.image f).card : ℤ) := by
  obtain ⟨a,ha,ha'⟩ := mem_image.mp ext.left
  obtain ⟨b,hb,hb'⟩ := mem_image.mp ext.right
  have sub : Icc l h ⊆ C.image f := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    by_cases eq : i = l
    · exact eq.symm ▸ ext.left
    let A := C.filter fun p => f p < i
    have hA : A.Nonempty := ⟨a,mem_filter.mpr ⟨ha,by omega⟩⟩
    have hB : (C \ A).Nonempty := by
      refine ⟨b,mem_sdiff.mpr ⟨hb,fun hh => ?_⟩⟩
      have := (mem_filter.mp hh).2
      omega
    obtain ⟨p,hp,q,hq,hstep⟩ := hc A (filter_subset _ _) hA hB
    have hp' := (mem_filter.mp hp).2
    obtain ⟨hq',hq''⟩ := mem_sdiff.mp hq
    have hh : ¬ f q < i := fun w => hq'' (mem_filter.mpr ⟨hq',w⟩)
    have := hs p q hstep
    exact mem_image.mpr ⟨q,hq',by omega⟩
  have hcard := card_le_card sub
  rw [Int.card_Icc] at hcard
  omega

/-- B is a lower bound on each sum of three signed extrema with mixed signs.
The parameters a,b,c are the negative extents, A,B,D the positive ones. -/
structure Spread (C : Finset V) (m a b c A B D : ℤ) : Prop where
  X : Extrema C x (-a) A
  Y : Extrema C y (-b) B
  Z : Extrema C z (-c) D
  xy : m ≤ A+B+c
  xz : m ≤ A+b+D
  yz : m ≤ a+B+D
  xOnly : m ≤ A+b+c
  yOnly : m ≤ a+B+c
  zOnly : m ≤ a+b+D

abbrev radius (p : V) : ℤ :=
  (x p).natAbs + ((y p).natAbs : ℤ) + ((z p).natAbs : ℤ)

theorem guardRadius {C G : Finset V} (R : Region C G) {m a b c A B D : ℤ}
    (S : Spread C m a b c A B D) (hm : 1 ≤ m) :
    ∀ q ∈ G, radius q + m + 2 ≤ (G.card : ℤ) := by
  have hx := noGaps R.connected S.X (by unfold Step unit; intros; omega)
  have hy := noGaps R.connected S.Y (by unfold Step unit; intros; omega)
  have hz := noGaps R.connected S.Z (by unfold Step unit; intros; omega)
  have hn := projectionCount R
  have hc : m+m+3 ≤ (G.card : ℤ) := by
    have hu := S.xy
    have hv := S.zOnly
    omega
  intro q hq
  obtain ⟨p,hp,hpq⟩ := R.contact q hq
  have hl : radius q ≤ radius p+1 := by
    unfold Step unit at hpq
    unfold radius
    omega
  have h := R.valid p hp
  unfold Valid color at h
  have h1 := S.X.bounds p hp
  have h2 := S.Y.bounds p hp
  have h3 := S.Z.bounds p hp
  obtain ⟨_,_,_,h4,h5,h6,h7,h8,h9⟩ := S
  suffices radius p + m + 3 ≤ (G.card : ℤ) by omega
  unfold radius
  omega

structure Calendar (G : Finset V) (pay due : V → ℤ) : Prop where
  slots : Set.InjOn pay (↑G)
  timely : ∀ q ∈ G, 1 ≤ pay q ∧ pay q ≤ due q
  parity : ∀ q ∈ G, ∃ k : ℤ, due q = radius q + 2*k

/-- A lower tail for the delays, valid at every integer cutoff r. -/
theorem delayProfile {C G : Finset V} (R : Region C G) {m a b c A B D : ℤ}
    (S : Spread C m a b c A B D) (hm : 1 ≤ m) {pay due : V → ℤ}
    (L : Calendar G pay due) {r : ℤ} (hr : 1 ≤ r) :
    m+3-r ≤ ((G.filter fun q => r ≤ due q - radius q).card : ℤ) := by
  let early := G.filter fun q => ¬ r ≤ due q - radius q
  let finish := (G.card : ℤ) - (m+3-r)
  have hc : early.card ≤ (Icc 1 finish).card := by
    apply card_le_card_of_injOn pay
    · intro q hq
      obtain ⟨hg,hh⟩ := mem_filter.mp (show q ∈ early from hq)
      have h := guardRadius R S hm q hg
      obtain ⟨h1,h2⟩ := L.timely q hg
      exact mem_Icc.mpr ⟨h1,by unfold finish; omega⟩
    · exact L.slots.mono (show (↑early : Set V) ⊆ (↑G : Set V) from
        fun _ h => (mem_filter.mp h).1)
  have hne : G.Nonempty := by
    obtain ⟨q,hq,_⟩ := coverX R S.X.left
    exact ⟨q,hq⟩
  obtain ⟨q,hq⟩ := hne
  have hf : 0 ≤ finish := by
    have := guardRadius R S hm q hq
    unfold radius at this
    unfold finish
    omega
  rw [Int.card_Icc] at hc
  have he := card_filter_add_card_filter_not (s := G) (fun q => r ≤ due q - radius q)
  unfold early finish at *
  omega

/-- At least 23 - 2j guards have delay at least 2j, for j = 1,...,11. -/
theorem evenProfile19 {C G : Finset V} (R : Region C G) {a b c A B D : ℤ}
    (S : Spread C 19 a b c A B D) {pay due : V → ℤ} (L : Calendar G pay due)
    (j : ℤ) (hj : 1 ≤ j) :
    23 - 2*j ≤ ((G.filter fun q => 2*j ≤ due q - radius q).card : ℤ) := by
  have h := delayProfile R S (by decide) L (r := 2*j-1) (by omega)
  have he : (G.filter fun q => 2*j-1 ≤ due q - radius q) =
      (G.filter fun q => 2*j ≤ due q - radius q) := by
    ext q
    simp only [mem_filter]
    apply and_congr_right
    intro hq
    obtain ⟨k,hk⟩ := L.parity q hq
    omega
  rw [he] at h
  omega

/-- The two numerical consequences when the six projection sums are at least 19. -/
theorem detours19 {C G : Finset V} (R : Region C G) {a b c A B D : ℤ}
    (S : Spread C 19 a b c A B D) {pay due : V → ℤ} (L : Calendar G pay due) :
    21 ≤ (G.filter fun q => radius q < due q).card ∧
    ∃ q ∈ G, radius q + 22 ≤ due q := by
  constructor
  · have h := delayProfile R S (by decide) L (r := 1) (by decide)
    have he : (G.filter fun q => 1 ≤ due q - radius q) =
        (G.filter fun q => radius q < due q) := by
      ext q
      simp only [mem_filter]
      apply and_congr_right
      intro _
      omega
    rw [he] at h
    omega
  · have h := delayProfile R S (by decide) L (r := 21) (by decide)
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (G.filter fun q => 21 ≤ due q - radius q).card
      from by omega)
    obtain ⟨hg,he⟩ := mem_filter.mp hq
    obtain ⟨k,hk⟩ := L.parity q hg
    exact ⟨q,hg,by omega⟩

end Honeycomb

#print axioms Honeycomb.projectionCount
#print axioms Honeycomb.guardRadius
#print axioms Honeycomb.delayProfile
#print axioms Honeycomb.evenProfile19
#print axioms Honeycomb.detours19
```
