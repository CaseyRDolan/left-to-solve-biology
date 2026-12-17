# A finite coding lemma for square lattice animals

Companion to [the evidence folder](../../evidence/klarner-constant-lattice-animals/CaseyRDolan-1/README.md). The source below is self-contained given Mathlib. I checked it with Lean 4.33.1. Copy the fenced block into a Lean file and run `lake env lean Klarner.lean` in a Mathlib project.

* `rim_bound` works with an arbitrary finite nonempty set of sites in $\mathbb Z^2$. It proves that at least three outgoing incidences remain after allowing one lost incidence per site, truncated at zero locally.
* `local_bound` checks the branch weights. `kraft` proves the finite tree inequality for any pruned tree of legal queries. `counts_blocks` uses the lattice bound and the block incidences, and `denom` combines the budgets. `count_bound` bounds the number of leaves times the minimum transcript mass by one for a class of fixed $n,P,Z$.
* `Exact.small` and `Exact.large` check the final two cross-products separately. For the former, $s=3021/5000$ and $x/y=(1979\cdot5000)/(1979\cdot5000+3021^2)$. For the latter, the integer numerators include 14 interior horizontal factors, 15 vertical factors and 14 interior site factors, in units of $10^{-7}$. The middle vertical factor appears once. The two seam constants use units of $10^{-6}$.
* `Klarner.Returns.subset_bound` proves that retaining any subset of successor states, decreasing nonnegative edge coefficients and rounding down nonnegatively at each step gives a lower sum. The induction includes arbitrary terminal payoff bounds. `renumber` permits an injective change of index, and `deduct` gives the direction of the upper bound after subtraction. For the return scan, interpret each layer as the transitions across a cut for a particular family of admissible paths. Multiple choices can be separated into different intermediate states. The restriction must apply to lower sums only.

The interface is conditional. The mathematical proof in the evidence file supplies the injection into the tree, the per-block and global hypotheses in `Block` and `Fits`, and the identification of the arithmetic expressions with the class bounds. Identifying the implemented arrays with the hypotheses of the subset lemma, and justifying the deductions as valid savings, remain outside the formalization. The formal results here do not assert a standalone theorem about the limiting growth constant.

```lean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
Finite coding lemma for Klarner's constant.
The geometric hypotheses are explicit in Block and Fits. The file
does not formalize the lattice exploration or the strip transfer.
-/

namespace Klarner

open Finset
abbrev Site := ℤ × ℤ

def row (C : Finset Site) (r : ℤ) := C.filter (fun p => p.2 = r)

def leftGap (C : Finset Site) (p : Site) : ℕ :=
  if (p.1-1,p.2) ∈ C then 0 else 1
def rightGap (C : Finset Site) (p : Site) : ℕ :=
  if (p.1+1,p.2) ∈ C then 0 else 1
def upGap (C : Finset Site) (p : Site) : ℕ :=
  if (p.1,p.2+1) ∈ C then 0 else 1
def downGap (C : Finset Site) (p : Site) : ℕ :=
  if (p.1,p.2-1) ∈ C then 0 else 1
def rim (C : Finset Site) (p : Site) : ℕ :=
  leftGap C p + rightGap C p + upGap C p + downGap C p - 1

theorem horizontal (C : Finset Site) (r : ℤ) (hr : (row C r).Nonempty) :
    2 ≤ ∑ p ∈ row C r, (leftGap C p + rightGap C p) := by
  obtain ⟨l, hl, lmin⟩ := exists_min_image (row C r) Prod.fst hr
  obtain ⟨u, hu, umax⟩ := exists_max_image (row C r) Prod.fst hr
  have h₁ : (l.1-1, l.2) ∉ C := by
    intro hm
    have hx := lmin (l.1-1, l.2) (mem_filter.mpr ⟨hm, (mem_filter.mp hl).2⟩)
    dsimp only at hx
    omega
  have h₂ : (u.1+1, u.2) ∉ C := by
    intro hm
    have hx := umax (u.1+1, u.2) (mem_filter.mpr ⟨hm, (mem_filter.mp hu).2⟩)
    dsimp only at hx
    omega
  have hL := single_le_sum (f := leftGap C) (fun i _ => Nat.zero_le _) hl
  have hR := single_le_sum (f := rightGap C) (fun i _ => Nat.zero_le _) hu
  rw [show leftGap C l = 1 by simp [leftGap, h₁]] at hL
  rw [show rightGap C u = 1 by simp [rightGap, h₂]] at hR
  rw [sum_add_distrib]
  exact add_le_add hL hR

theorem rim_bound (C : Finset Site) (hne : C.Nonempty) :
    3 ≤ ∑ p ∈ C, rim C p := by
  obtain ⟨v, hv, htop⟩ := exists_max_image C Prod.snd hne
  obtain ⟨w, hw, hbot⟩ := exists_min_image C Prod.snd hne
  have tv : v ∈ row C v.2 := mem_filter.mpr ⟨hv,rfl⟩
  have bw : w ∈ row C w.2 := mem_filter.mpr ⟨hw,rfl⟩
  have top : ∀ p ∈ row C v.2, upGap C p = 1 := by
    intro p hp
    have hrow := (mem_filter.mp hp).2
    have hmiss : (p.1,p.2+1) ∉ C := by
      intro hn
      have h := htop _ hn
      dsimp only at h hrow
      omega
    simp [upGap, hmiss]
  have bot : ∀ p ∈ row C w.2, downGap C p = 1 := by
    intro p hp
    have hrow := (mem_filter.mp hp).2
    have hmiss : (p.1,p.2-1) ∉ C := by
      intro hn
      have h := hbot _ hn
      dsimp only at h hrow
      omega
    simp [downGap, hmiss]
  have h₁ := horizontal C v.2 ⟨v, tv⟩
  have h₂ := horizontal C w.2 ⟨w, bw⟩
  by_cases eq : v.2 = w.2
  · rw [← eq] at bot
    have hextra : 1 ≤ ∑ _p ∈ row C v.2, (1 : ℕ) :=
      single_le_sum (f := fun _ => (1 : ℕ)) (fun i _ => Nat.zero_le _) tv
    apply le_trans _ (sum_le_sum_of_subset (filter_subset _ C :
      row C v.2 ⊆ C))
    have h3 := add_le_add h₁ hextra
    rw [← sum_add_distrib] at h3
    apply le_trans h3
    apply sum_le_sum
    intro p hp
    unfold rim
    rw [top _ hp, bot _ hp]
    omega
  · have dis : Disjoint (row C v.2) (row C w.2) := by
      apply disjoint_left.mpr
      intro p h g
      exact eq ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
    have hs : row C v.2 ∪ row C w.2 ⊆ C :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    apply le_trans _ (sum_le_sum_of_subset hs)
    rw [sum_union dis]
    apply le_trans (show 3 ≤ 2+2 by decide)
    apply add_le_add
    · refine h₁.trans (sum_le_sum ?_)
      intro p hp
      unfold rim
      rw [top _ hp]
      omega
    · refine h₂.trans (sum_le_sum ?_)
      intro p hp
      unfold rim
      rw [bot _ hp]
      omega

def s : ℚ := 6042 / 10000
def x : ℚ := (1 - s) / s
def y : ℚ := x + s
def t : ℚ := 116835 / 100000
def h : ℚ := 1014679 / 1000000
def α : ℚ := y / h^3

theorem hs : 0 < s := by decide +kernel
theorem hx : 0 < x := by decide +kernel
theorem hy : 1 < y := by decide +kernel
theorem ht : 0 < t := by decide +kernel
theorem hh : 1 ≤ h := by decide +kernel
theorem ha : 1 ≤ α := by decide +kernel

structure Counts where
  occupied : ℕ
  perimeter : ℕ
  excess : ℕ
  isolated : ℕ
  positive : ℕ

def combine (c d : Counts) : Counts :=
  ⟨c.occupied + d.occupied, c.perimeter + d.perimeter,
    c.excess + d.excess, c.isolated + d.isolated, c.positive + d.positive⟩

def mass (c : Counts) : ℚ :=
  x^c.occupied * s^c.perimeter * t^c.excess / (y^c.isolated * α^c.positive)

def vacant (a b : ℕ) : Counts := ⟨0, 1+a, 0, if a+b = 0 then 1 else 0, 0⟩
def occupied (a b : ℕ) : Counts :=
  ⟨1, b, a, if a+b = 0 then 1 else 0, if a = 0 then 0 else 1⟩

theorem mass_pos (c : Counts) : 0 < mass c := by
  have := hs
  have := hx
  have := hy
  have := ht
  have := ha
  unfold mass
  positivity

theorem mass_combine (c d : Counts) : mass (combine c d) = mass c * mass d := by
  simp only [mass, combine, pow_add, div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 2000000 in
theorem local_bound : ∀ a b : Fin 4, a.val + b.val ≤ 3 →
    mass (vacant a b) + mass (occupied a b) ≤ 1 := by
  decide +kernel

/-- A finite pruned binary tree. A rejected branch returns no transcript. -/
inductive Tree where
  | skip
  | accept
  | ask (a b : Fin 4) (legal : a.val + b.val ≤ 3) (v o : Tree)

def leaves : Tree → List Counts
  | .skip => []
  | .accept => [⟨0,0,0,0,0⟩]
  | .ask a b _ v o =>
    (leaves v).map (combine (vacant a b)) ++ (leaves o).map (combine (occupied a b))

theorem extend (l : List Counts) (c : Counts) :
    ((l.map (combine c)).map mass).sum = mass c * (l.map mass).sum := by
  induction l with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons, List.sum_cons, mass_combine, ih, mul_add]

theorem kraft (u : Tree) : ((leaves u).map mass).sum ≤ 1 := by
  induction u with
  | skip => simp [leaves]
  | accept => simp [leaves, mass]
  | ask a b hleg v o hv ho =>
    simp only [leaves, List.map_append, List.sum_append, extend]
    exact (add_le_add (mul_le_of_le_one_right (mass_pos _).le hv)
      (mul_le_of_le_one_right (mass_pos _).le ho)).trans (local_bound a b hleg)

/-- Boundary incidences for a block after processing the root. -/
structure Block where
  size : ℕ
  unseen : ℕ
  external : ℕ
  internal : ℕ
  excess : ℕ
  isolated : ℕ
  positive : ℕ
  atMostOne : isolated ≤ 1
  firstFree : positive + 1 ≤ size
  sites : Finset Site
  nonempty : sites.Nonempty
  edgesOut : (∑ v ∈ sites, rim sites v) ≤ external
  incidence : 4 * size + unseen = 2 * internal + size + external
  treeEdges : internal = excess + unseen

theorem counts_block (b : Block) :
    b.positive + b.isolated ≤ b.size ∧
    2*b.excess + 3*b.isolated ≤ 3*b.size := by
  have := b.atMostOne
  have := b.firstFree
  have := (rim_bound b.sites b.nonempty).trans b.edgesOut
  have := b.incidence
  have := b.treeEdges
  constructor <;> omega

theorem counts_blocks (l : List Block) :
    (l.map Block.positive).sum + (l.map Block.isolated).sum ≤ (l.map Block.size).sum ∧
    2*(l.map Block.excess).sum + 3*(l.map Block.isolated).sum ≤ 3*(l.map Block.size).sum := by
  induction l with
  | nil => simp
  | cons b l hl =>
    have hb := counts_block b
    simp only [List.map_cons, List.sum_cons]
    constructor <;> omega

def Fits (c : Counts) (n P Z : ℕ) : Prop :=
  c.occupied + 1 = n ∧ c.perimeter = P ∧ c.excess = Z ∧
  ∃ l : List Block, (l.map Block.size).sum = c.occupied ∧
    (l.map Block.positive).sum = c.positive ∧
    (l.map Block.excess).sum = c.excess ∧
    c.isolated ≤ 4 + (l.map Block.isolated).sum

theorem budgets {c : Counts} {n P Z : ℕ} (hfit : Fits c n P Z) :
    c.positive+c.isolated ≤ n+3 ∧ 2*Z+3*c.isolated ≤ 3*(n+3) := by
  obtain ⟨_,_,_,l,_,_,_,_⟩ := hfit
  have := counts_blocks l
  constructor <;> omega

theorem denom_aux (a b : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {F S Z N : ℕ} (h₁ : S+F ≤ N) (h₂ : 2*Z+3*F ≤ 3*N) :
    (b^2)^Z * ((a*b^3)^F * a^S) ≤ (a*b^3)^N := by
  calc
    _ = a^(S+F) * b^(2*Z+3*F) := by
      rw [mul_pow, pow_add, pow_add, pow_mul, pow_mul]
      ring
    _ ≤ a^N * b^(3*N) := mul_le_mul (pow_le_pow_right₀ ha h₁) (pow_le_pow_right₀ hb h₂)
      (by positivity) (by positivity)
    _ = _ := by rw [pow_mul, mul_pow]

theorem denom {F S Z N : ℕ} (h₁ : S+F ≤ N) (h₂ : 2*Z+3*F ≤ 3*N) :
    (h^2)^Z * (y^F * α^S) ≤ y^N := by
  have h₀ : h ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hh)
  have e : y = α * h^3 := (div_mul_cancel₀ y (pow_ne_zero 3 h₀)).symm
  rw [e]
  exact denom_aux α h ha hh h₁ h₂

def floorMass (n P Z : ℕ) : ℚ :=
  x^(n-1) * s^P * (t*h^2)^Z / y^(n+3)

theorem floor_aux (a b d e f g : ℚ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < e) (hg : 0 < g) (N P Z : ℕ) (bd : f^Z * g ≤ e) :
    a^N * b^P * (d*f)^Z / e ≤ a^N * b^P * d^Z / g := by
  rw [div_le_div_iff₀ he hg, mul_pow]
  calc
    _ = (a^N * b^P * d^Z) * (f^Z * g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bd (by positivity)

theorem floor_le {c : Counts} {n P Z : ℕ} (hfit : Fits c n P Z) :
    floorMass n P Z ≤ mass c := by
  have d := budgets hfit
  obtain ⟨e₁,e₂,e₃,_⟩ := hfit
  have e : c.occupied = n-1 := by omega
  have y0 : 0 < y := zero_lt_one.trans hy
  have a0 : 0 < α := zero_lt_one.trans_le ha
  unfold floorMass mass
  rw [e, e₂, e₃]
  exact floor_aux x s t (y^(n+3)) (h^2) (y^c.isolated * α^c.positive)
    hx hs ht (pow_pos y0 _) (mul_pos (pow_pos y0 _) (pow_pos a0 _))
    _ _ _ (denom d.1 d.2)

theorem list_bound {ι : Type} (l : List ι) (f : ι → ℚ) (p : ℚ)
    (hl : ∀ c ∈ l, p ≤ f c) :
    (l.length : ℚ) * p ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hhead := hl c (List.mem_cons_self ..)
    have hrest := ih (fun i hmem => hl i (List.mem_cons_of_mem _ hmem))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [add_comm _ p]
    exact add_le_add hhead hrest

theorem count_bound (u : Tree) {n P Z : ℕ}
    (hc : ∀ c ∈ leaves u, Fits c n P Z) :
    ((leaves u).length : ℚ) * floorMass n P Z ≤ 1 := by
  apply le_trans _ (kraft u)
  apply list_bound (leaves u) mass (floorMass n P Z)
  intro c hmem
  exact floor_le (hc c hmem)

#print axioms count_bound

/- Integer cross-products for the two final comparisons in the note.
   The price factors are the unscaled entries from the scan. -/
namespace Exact

def p : ℕ := 141
def q : ℕ := 88
def D : ℕ := 15
def upperN : ℕ := 415418
def upperD : ℕ := 100000

theorem small :
    (upperN * 1979 * 5000)^(2*q) * 3021^(2*p) *
      (116835 * 1014679^2)^(2*q-p) >
    (upperD * (1979 * 5000 + 3021^2))^(2*q) * 5000^(2*p) *
      (100000 * 1000000^2)^(2*q-p) := by
  decide +kernel

def zN : ℕ := (2672568*2427533*2374036*2345332*2329495*2320700*2319210)^2
def hN : ℕ := (8930000*9690000*10040000*10220000*10310000*10360000*10380000)^2
def vN : ℕ := (7820000*9490000*10050000*10360000*10520000*10610000*10650000)^2 *
    10670000
def JN : ℕ := 291047 * hN * vN * zN
def JD : ℕ := 1000000 * 10000000^(14+15+14)
def KN : ℕ := 1107063 * hN * vN
def KD : ℕ := 1000000 * 10000000^(14+15)

theorem large : 0 < KN ∧ KN < KD ∧
    upperN^(4*D*q) * JN^(4*q) * KD^p >
    upperD^(4*D*q) * JD^(4*q) * KN^p := by
  decide +kernel

#print axioms small
#print axioms large

end Exact

end Klarner

/-!
A supplementary lemma for the subset used in the height-14 calculation.
An index here names an original state, including any terminal states.
Integrating this lemma with the packed array implementation still needs
the state and coefficient correspondence described in the evidence.
-/

namespace Klarner.Returns
open Finset

structure Layer where
  full : Finset ℕ
  keep : Finset ℕ
  subset : keep ⊆ full
  cost : ℕ → ℕ → ℚ
  nonneg : ∀ i j, 0 ≤ cost i j
  lower : ℕ → ℕ → ℚ
  lower_nonneg : ∀ i j, 0 ≤ lower i j
  lower_price : ∀ i j, lower i j ≤ cost i j
  round : ℚ → ℚ
  down : ∀ z, 0 ≤ z → 0 ≤ round z ∧ round z ≤ z

/-- The full sum starts at i and traverses the list in order. -/
def fullSum (terminal : ℕ → ℚ) : List Layer → ℕ → ℚ
  | [], i => terminal i
  | T :: rest, i =>
    ∑ j ∈ T.full, T.cost i j * fullSum terminal rest j

/-- The reduced sum may also use downward rounding at each edge. -/
def lowerSum (terminal : ℕ → ℚ) : List Layer → ℕ → ℚ
  | [], i => terminal i
  | T :: rest, i =>
    ∑ j ∈ T.keep, T.round (T.lower i j * lowerSum terminal rest j)

/-- No requirement on how the retained indices were selected. -/
theorem subset_bound (f g : ℕ → ℚ) (hg : ∀ i, 0 ≤ g i) (hgf : ∀ i, g i ≤ f i)
    (layers : List Layer) (i : ℕ) :
    0 ≤ lowerSum g layers i ∧ lowerSum g layers i ≤ fullSum f layers i := by
  induction layers generalizing i with
  | nil => exact ⟨hg i, hgf i⟩
  | cons T rest ih =>
    have hc : ∀ j, 0 ≤ T.lower i j * lowerSum g rest j :=
      fun j => mul_nonneg (T.lower_nonneg i j) (ih j).1
    simp only [lowerSum, fullSum]
    constructor
    · exact sum_nonneg (fun j _ => (T.down _ (hc j)).1)
    · calc
        _ ≤ ∑ j ∈ T.keep, T.cost i j * fullSum f rest j := by
          apply sum_le_sum
          intro j _
          exact (T.down _ (hc j)).2.trans
            (mul_le_mul (T.lower_price i j) (ih j).2 (ih j).1 (T.nonneg i j))
        _ ≤ ∑ j ∈ T.full, T.cost i j * fullSum f rest j := by
          apply sum_le_sum_of_subset_of_nonneg T.subset
          intro j _ _
          exact mul_nonneg (T.nonneg i j) ((ih j).1.trans (ih j).2)

/-- A compressed array indexed by a strictly increasing list counts
each retained state once, including in the presence of a tie in score. -/
theorem renumber (indices : Finset ℕ) (original : ℕ → ℕ) (price : ℕ → ℚ)
    (unique : Set.InjOn original (↑indices : Set ℕ)) :
    (∑ j ∈ indices.image original, price j) =
      ∑ j ∈ indices, price (original j) := by
  exact sum_image unique

/-- Deducting a certified lower sum preserves the upper bound. -/
theorem deduct (total charge upper estimate : ℚ)
    (ht : total ≤ upper) (he : estimate ≤ charge) :
    total - charge ≤ upper - estimate := sub_le_sub ht he

#print axioms subset_bound
#print axioms renumber
#print axioms deduct
end Klarner.Returns
```
