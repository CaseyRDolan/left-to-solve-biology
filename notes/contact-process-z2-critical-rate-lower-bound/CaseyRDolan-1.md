# Lean checks for the two-hit estimate

This is a companion to the certified computation. It checks the finite inequalities in Lean 4 with Mathlib. Save the block as `Contact.lean` and run `lean Contact.lean` in the indicated Mathlib environment. It was checked using Lean 4.33.1.

* `inclusion` proves the alternating deletion identity for an arbitrary nonempty list of group-hit indicators. The recursion sums the undeleted branch and subtracts the deleted branch.
* `pairMass` expands a two-hit probability as four hit probabilities. `recoveryRate` checks the pointwise lower estimate from the relaxed events.
* `manyFlows` turns the pointwise bounds and stationarity into the summed flow estimate on a finite weighted space. `grid` and `flowGap` verify the exact floor rule and the unit interval for the remaining error.
* `certificate` proves the final contradiction from a zero signed sum, the component bounds and a strictly negative objective.
* `margin` checks the grouped integer arithmetic on the fourteen totals from the local vector. `fromGroupedOutput` turns those totals and explicit hypotheses into the contradiction. `improvement` checks the difference from #1093 and the rate cutoff.

The script assumes the rate bounds for entering and leaving the event, the stationary balance equations and the signed expansion used by the certificate. Their stochastic interpretation and the argument about the infinite lattice are in the README. The Python checker builds the geometry and verifies the actual integer vector. Lean does not execute this enumeration or certify the entire infinite-system theorem.

```lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Finite inequalities for the square-lattice stationary certificate.
   A normalized cylinder measure is represented by weights on a finite set.
   Stationarity and event rate bounds are explicit hypotheses. -/
namespace Contact
open Finset

def hit (b : Bool) : ℝ := if b then 1 else 0

-- The undeleted term has sign +1. Each deletion reverses the sign.
def alt (rest : Bool) : List Bool → ℝ
  | [] => hit rest
  | b :: bs => alt (rest || b) bs - alt rest bs

theorem inclusion (bs : List Bool) (r : Bool) (h : bs ≠ []) :
    alt r bs = (-1 : ℝ)^(bs.length+1) * hit (!r && bs.all id) := by
  induction bs generalizing r with
  | nil => contradiction
  | cons b bs ih =>
    by_cases hb : bs = []
    · subst bs
      cases b <;> cases r <;> norm_num [alt, hit]
    · rw [alt, ih _ hb, ih _ hb, List.length_cons, pow_succ _ (bs.length+1)]
      cases r <;> cases b <;> cases h' : bs.all id <;>
        simp [List.all_cons, h', hit]

-- The remainder is empty exactly when r is false.
theorem pair (r x y : Bool) :
    hit (r || x) + hit (r || y) - hit r - hit (r || x || y)
      = hit (!r && x && y) := by
  cases r <;> cases x <;> cases y <;> norm_num [hit]

variable {Ω : Type} (s : Finset Ω) (μ : Ω → ℝ)
def mass (s : Finset Ω) (μ f : Ω → ℝ) := ∑ i ∈ s, μ i * f i

theorem monoMass (hμ : ∀ i ∈ s, 0 ≤ μ i) {u v : Ω → ℝ}
    (h : ∀ i ∈ s, u i ≤ v i) : mass s μ u ≤ mass s μ v :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hμ i hi)

theorem pairMass (r x y : Ω → Bool) :
    mass s μ (fun i => hit (r i || x i)) + mass s μ (fun i => hit (r i || y i))
    - mass s μ (fun i => hit (r i)) - mass s μ (fun i => hit (r i || x i || y i))
      = mass s μ (fun i => hit (!r i && x i && y i)) := by
  unfold mass
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add, ← mul_sub, ← mul_sub, pair]

-- Flows into and out of a two-hit pattern.
-- Single-site updates into E are disjoint by the choice of the recovered site.
-- For each selected site i, f i indicates that the relaxed event holds.
theorem recoveryRate {I : Type} (w : Finset I) (f : I → Bool) (e : Bool) :
    (∑ i ∈ w, hit (f i)) - (w.card : ℝ) * hit e
      ≤ ∑ i ∈ w, hit (f i && !e) := by
  cases e with
  | false => simp [hit]
  | true =>
    have h : (∑ i ∈ w, hit (f i)) ≤ ∑ _i ∈ w, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      cases h' : f i <;> simp [hit]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    simpa [hit, sub_nonpos] using h

theorem manyFlows (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (e g a b : Ω → ℝ) (n d : ℝ)
    (entrance : ∀ i ∈ s, g i - n * e i ≤ a i)
    (departure : ∀ i ∈ s, b i ≤ d * e i)
    (balance : mass s μ a = mass s μ b) :
    mass s μ g ≤ (d + n) * mass s μ e := by
  have h₁ := monoMass s μ hμ (u := fun i => g i - n * e i) (v := a) entrance
  have h₂ := monoMass s μ hμ (u := b) (v := fun i => d * e i) departure
  have h₃ (k : ℝ) : mass s μ (fun i => k * e i) = k * mass s μ e := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₃] at h₂
  have h₄ : mass s μ (fun i => g i - n * e i) = mass s μ g - n * mass s μ e := by
    rw [← h₃]
    simp [mass, mul_sub, Finset.sum_sub_distrib]
  rw [h₄] at h₁
  linarith

theorem reduction (e g c bound : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hg : 0 ≤ g) (hc : 0 ≤ c) (safe : c * bound ≤ 1) (h : g ≤ bound * e) :
    0 ≤ e - c * g ∧ e - c * g ≤ 1 := by
  have h₁ := mul_le_mul_of_nonneg_left h hc
  have h₂ := mul_le_mul_of_nonneg_right safe he
  have h₃ := mul_nonneg hc hg
  constructor <;> linarith

-- The program floors the rational weight on a grid of mesh 1/256.
theorem grid (n d : ℕ) (rate : ℝ) (hr : rate ≤ 2/5) :
    (((1280 / (10 + 2*d + 5*n) : ℕ) : ℝ) / 256) *
      (2 + rate * (d : ℝ) + (n : ℝ)) ≤ 1 := by
  set m := 1280 / (10 + 2*d + 5*n)
  have h : m * (10 + 2*d + 5*n) ≤ 1280 := Nat.div_mul_le_self _ _
  have hu : (m : ℝ) * (10 + 2*(d : ℝ) + 5*(n : ℝ)) ≤ 1280 := by
    exact_mod_cast h
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hd) hm
  linarith

-- Algebraic form of the four extra columns for each relaxed remainder.
theorem replacement (v a b r e g c : ℝ)
    (hi : a + b - r - v = e) :
    v = (a + b - r - c*g) - (e - c*g) := by linarith

theorem flowGap (n d : ℕ) (rate e g : ℝ)
    (hr : rate ≤ 2/5) (he : 0 ≤ e) (he' : e ≤ 1) (hg : 0 ≤ g)
    (bal : g ≤ (2 + rate * (d : ℝ) + (n : ℝ)) * e) :
    let coeff := ((1280 / (10 + 2*d + 5*n) : ℕ) : ℝ) / 256
    0 ≤ e - coeff * g ∧ e - coeff * g ≤ 1 := by
  apply reduction e g _ _ he he' hg _ (grid n d rate hr) bal
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem charge (z e : ℝ) (he : 0 ≤ e) (hu : e ≤ 1) :
    z * e ≤ max z 0 := by
  rcases le_total z 0 with hz|hz
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hz he) (le_max_right _ _)
  · exact le_trans (mul_le_of_le_one_right hz hu) (le_max_left _ _)

theorem residual (t k v : ℝ) (hv : 1 ≤ v) (hk : v ≤ k) :
    t*v ≤ if 0 < t then t*k else t := by
  split
  · exact mul_le_mul_of_nonneg_left hk (by linarith)
  · simpa using mul_le_mul_of_nonpos_left hv (show t ≤ 0 by linarith)

-- The two index sets can be unrelated, and all coefficients are signed.
theorem certificate {I J : Type} (u : Finset I) (w : Finset J)
    (t k v : I → ℝ) (z e : J → ℝ)
    (hv : ∀ i ∈ u, 1 ≤ v i ∧ v i ≤ k i)
    (he : ∀ j ∈ w, 0 ≤ e j ∧ e j ≤ 1)
    (balance : (∑ i ∈ u, t i * v i) + (∑ j ∈ w, z j * e j) = 0)
    (negative : (∑ i ∈ u, if 0 < t i then t i * k i else t i) +
                 (∑ j ∈ w, max (z j) 0) < 0) : False := by
  have h₁ := Finset.sum_le_sum (s := u) fun i hi =>
    residual (t i) (k i) (v i) (hv i hi).1 (hv i hi).2
  have h₂ := Finset.sum_le_sum (s := w) fun j hj =>
    charge (z j) (e j) (he j hj).1 (he j hj).2
  exact (not_lt_of_ge ((le_of_eq balance.symm).trans (add_le_add h₁ h₂))) negative

-- Grouped output from the local witness, in order of cardinality.
-- The enumeration producing the fourteen inputs is external to Lean.
def bySize : List ℤ :=
  [-5054558099656303138,
   -343173858394,
   4328942622795,
   18389713666320,
   87828910231721,
   417351688175107,
   1480770128980715,
   3743216957053253,
   6542433554337758,
   7831796471659421,
   6227541990282261,
   3066788440531800,
   820690221461406,
   81250153231373]

theorem margin :
    bySize.sum + 256 * 797169 * 1345561998 = -4749640135687710130 := by
  decide +kernel

theorem fromGroupedOutput {I J : Type} (u : Finset I) (w : Finset J)
    (t k v : I → ℝ) (z e : J → ℝ)
    (hv : ∀ i ∈ u, 1 ≤ v i ∧ v i ≤ k i)
    (he : ∀ j ∈ w, 0 ≤ e j ∧ e j ≤ 1)
    (balance : (∑ i ∈ u, t i * v i) + (∑ j ∈ w, z j * e j) = 0)
    (rows : (∑ i ∈ u, if 0 < t i then t i * k i else t i) = (bySize.sum : ℝ))
    (chargeSum : (∑ j ∈ w, max (z j) 0) = 256 * 797169 * 1345561998) : False := by
  apply certificate u w t k v z e hv he balance
  rw [rows, chargeSum]
  have h : bySize.sum + 256 * 797169 * 1345561998 < 0 := by
    rw [margin]
    decide
  exact_mod_cast h

theorem improvement :
    (797169 / 2000000 : ℚ) - 498130473 / 1250000000 = 801216 / 10000000000 ∧
    (797169 / 2000000 : ℚ) < 2/5 := by
  norm_num

#print axioms margin
#print axioms fromGroupedOutput
#print axioms improvement
#print axioms inclusion
#print axioms pairMass
#print axioms recoveryRate
#print axioms manyFlows
#print axioms reduction
#print axioms replacement
#print axioms grid
#print axioms flowGap
#print axioms certificate
end Contact
```
