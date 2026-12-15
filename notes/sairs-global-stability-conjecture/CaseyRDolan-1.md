# A Lean proof excluding nonconstant periodic SAIRS solutions in the Section 3 region

Supporting result for [PR 769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769). The certified volume claim and both boxes are unchanged. This note supplies a separately checkable theorem about the region containing both boxes.

## Scope

Let $a=\alpha+\delta_A+\mu$, $b=\delta_I+\mu$, $P=b\beta_A+\alpha\beta_I$ and $M=\max(a,b)$. Assume constant nonnegative rates with $\mu,\alpha,\beta_I>0$ and

$$
R_0>1,\qquad \beta_A\le\beta_I,\qquad \beta_A M<P,\qquad \gamma<M .
$$

The theorem `SAIRS.Model.periodic_constant` says that every periodic solution on the closed unit simplex is constant. The proof starts from the four original ODEs, the simplex identity and nonnegativity. It includes the disease-free face. It allows $\beta_A=0$. The definition `wideExample` gives a point in the Wide box and `wideExample_threshold` checks $R_0>1$ there.

This theorem excludes one possible kind of counterexample to Conjecture 15 in this region. It leaves convergence of general trajectories and global asymptotic stability for the full parameter range to be formalized.

## Route through the file

1. `SAIRS.mixed_bound` proves the four sign cases for the logarithmic term in the [manuscript](../../evidence/sairs-global-stability-conjecture/CaseyRDolan-1/README.md). `SAIRS.Rates.gap` uses $(k-n)(2M-k)\ge0$ to simplify a parameter bound.
2. `SAIRS.Model.section_three` proves that $V'\le0$ when $S,I>0$, $A\ge0$, $r>-\min(a,b)$ and $T(r)\le L$. It characterizes equality exactly by $S=ab/P$ and $I'=0$. This includes differentiating the integral in $V$ and deriving the reduced equations from the original system.
3. For a positive periodic solution, extrema of $S$ and $r$ imply both growth bounds. The energy is then periodic and nonincreasing, hence constant. The equality conditions and the equations force all four components to be constant.
4. If $I$ ever vanishes, monotonicity of $e^{bt}I(t)$ and periodicity of $I$ give $I\equiv0$. The remaining equations yield the disease-free case. Otherwise the boundary equations force $S,A>0$ everywhere.

## Replay

From a checkout with the repository's Lean and Mathlib dependencies available, extract the single Lean block and run the commands below. The final command replays the module's declarations against its imports.

```sh
sed -n '/^```lean$/,/^```$/p' notes/sairs-global-stability-conjecture/CaseyRDolan-1.md | sed '1d;$d' > SAIRSPeriodic.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SAIRSPeriodic.olean SAIRSPeriodic.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v SAIRSPeriodic'
```

Local replay used Lean 4.33.1. The dependency reports for the two main theorems and the example threshold list only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 is `3d4e7b55d9e2bd15ec72854a786313698947e8a1368ac0b0ba66805407a21093`.

```lean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.Tactic.NormNum

/-!
# SAIRS. Lyapunov derivative and exclusion of nonconstant periodic solutions

Formal companion to Section 3 of Left to Solve Biology PR 769
https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769

Checked with Lean 4.33.1 and Mathlib. In a matching Mathlib project run
    lake env lean SAIRSPeriodic.lean

Theorem SAIRS.Model.section_three computes the sign and the equality case
of the Lyapunov derivative on a specified domain in the original ODE.

Theorem SAIRS.Model.periodic_constant excludes nonconstant periodic solutions
on the closed unit simplex. It proves the growth-domain bounds from periodicity.
The rate sector is given explicitly in SAIRS.Model. The main restrictions are
    β_A ≤ β_I,  β_A max(a,b) < b β_A + α β_I,  γ < max(a,b),  R₀ > 1.
Here a = α + δ_A + μ and b = δ_I + μ. All rates are constant and nonnegative,
with μ, α, β_I strictly positive.

Absence of periodic solutions other than equilibria is weaker than global
asymptotic stability. This file does not claim the latter.
-/
noncomputable section
namespace SAIRS

open Real

/-- The loss from changing the scale of the logarithm. -/
def K (x : ℝ) := log (1 + x) - x / (1 + x)

private theorem K_bounds {x : ℝ} (hx : 0 < 1 + x) :
    0 ≤ K x ∧ K x ≤ x ^ 2 / (1 + x) := by
  unfold K
  constructor
  · apply sub_nonneg.mpr
    calc
      x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
      _ ≤ _ := one_sub_inv_le_log_of_pos hx
  · have h : log (1 + x) ≤ x := by linarith [log_le_sub_one_of_pos hx]
    calc
      _ ≤ x - x / (1 + x) := sub_le_sub h le_rfl
      _ = _ := by field_simp; ring

private theorem K_mono {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) : K x ≤ K t := by
  have hx1 : 0 < 1 + x := by linarith
  have ht1 : 0 < 1 + t := by linarith
  have h := log_le_sub_one_of_pos (div_pos hx1 ht1)
  rw [log_div hx1.ne' ht1.ne'] at h
  have h' : (1 + x) / (1 + t) - 1 ≤ x / (1 + x) - t / (1 + t) := by
    field_simp
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxt)]
  unfold K
  linarith

/-- The positive part controlled by the derivative estimate. -/
def loss (L Q A x t : ℝ) :=
  L * (A + (x - t)^2 / ((1 + x) * (1 + t)^2)) + Q * (x^2 / (1 + x))

/-- The four sign cases in the mixed logarithmic term. -/
theorem mixed_bound {L Q A x t : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    (hx : 0 < 1 + x) (ht : 0 < 1 + t) (hT : Q * t ≤ L)
    (hA : 0 ≤ A) (hAt : 0 < t → K t ≤ A) :
    Q * (t - x) * K x ≤ loss L Q A x t := by
  obtain ⟨hk, hku⟩ := K_bounds hx
  have hD : 0 ≤ x^2 / (1 + x) := div_nonneg (sq_nonneg _) hx.le
  have hB : 0 ≤ (x-t)^2 / ((1+x)*(1+t)^2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.le (sq_nonneg _))
  unfold loss
  by_cases hxt : t ≤ x
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr hxt)) hk).trans
      (add_nonneg (mul_nonneg hL.le (add_nonneg hA hB)) (mul_nonneg hQ.le hD))
  have hxt' : x < t := lt_of_not_ge hxt
  by_cases ht0 : t ≤ 0
  · have h1 : Q * (t - x) ≤ Q := by nlinarith
    exact (mul_le_mul h1 hku hk hQ.le).trans
      (le_add_of_nonneg_left (mul_nonneg hL.le (add_nonneg hA hB)))
  have htpos : 0 < t := lt_of_not_ge ht0
  by_cases hx0 : 0 ≤ x
  · have h1 : Q * (t - x) ≤ L := by nlinarith [mul_nonneg hQ.le hx0]
    have h2 : K x ≤ A := (K_mono hx0 hxt'.le).trans (hAt htpos)
    exact (mul_le_mul h1 (h2.trans (le_add_of_nonneg_right hB)) hk hL.le).trans
      (le_add_of_nonneg_right (mul_nonneg hQ.le hD))
  have hs : -x ≤ (t - x) / (1 + t) := by
    apply (le_div_iff₀ ht).mpr
    nlinarith [mul_pos htpos hx]
  have hd : x^2 / (1 + x) ≤ (x-t)^2 / ((1+x)*(1+t)^2) := by
    have hh := (sq_le_sq₀ (show 0 ≤ -x by linarith)
      (show 0 ≤ (t-x)/(1+t) by exact div_nonneg (by linarith) ht.le)).mpr hs
    rw [neg_sq] at hh
    refine (div_le_div_of_nonneg_right hh hx.le).trans_eq ?_
    rw [div_pow, div_div]
    ring
  calc
    _ ≤ (L + Q) * (x^2 / (1+x)) := by
      apply mul_le_mul _ hku hk (by linarith)
      nlinarith [mul_pos hQ hx]
    _ = L * (x^2 / (1+x)) + Q * (x^2 / (1+x)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (hd.trans (le_add_of_nonneg_left hA)) hL.le) le_rfl


/-- A strict derivative estimate once the two scalar bounds on A hold. -/
theorem decay {m L Q j A x t : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    (hx : 0 < 1 + x) (ht : 0 < 1 + t) (hT : Q * t ≤ L)
    (hA : 0 ≤ A) (hAt : 0 < t → K t ≤ A) (hj : 0 ≤ j) (hjm : j < m)
    (hoff : x ≠ 0 ∨ 0 < A) :
    -m * loss L Q A x t + j * (Q * (t - x) * K x) < 0 := by
  have hB : 0 ≤ (x-t)^2 / ((1+x)*(1+t)^2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.le (sq_nonneg _))
  have hpos : 0 < loss L Q A x t := by
    unfold loss
    rcases hoff with he|he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hL.le (add_nonneg hA hB))
        (mul_pos hQ (div_pos (sq_pos_of_ne_zero he) hx))
    · exact add_pos_of_pos_of_nonneg (mul_pos hL (add_pos_of_pos_of_nonneg he hB))
        (mul_nonneg hQ.le (div_nonneg (sq_nonneg _) hx.le))
  have h := mul_le_mul_of_nonneg_left (mixed_bound hL hQ hx ht hT hA hAt) hj
  linarith only [h, mul_lt_mul_of_pos_right hjm hpos]

/-- Parameter assumptions for Section 3. Set M=max(a,b), n=min(a,b), k=b+α,
d=p/(bp+αq), g=γ. In particular d=0 allows p=0. -/
structure Rates where
  M : ℝ
  n : ℝ
  k : ℝ
  d : ℝ
  g : ℝ
  hn : 0 < n
  hnM : n ≤ M
  hnk : n ≤ k
  hk : k ≤ M + n
  hd : 0 ≤ d
  hdM : d * M < 1
  hdk : d * k ≤ 1
  hg : 0 ≤ g
  hgM : g < M

namespace Rates
variable (p : Rates)

def σ := p.M * p.n * p.d
def ℓ := p.M + p.n - p.σ
def C := p.M + p.n + p.g
def D := p.M * p.n + p.g * p.k
def H (r : ℝ) := 1 + p.d*r
def J := p.g * (1 - p.d*p.k)
def W (r : ℝ) := p.D + (p.σ + p.g)*r
def U (r : ℝ) := r * (p.ℓ + r)
def Q (r : ℝ) := p.W r / p.H r
def T (r : ℝ) := p.U r / p.H r
def t (r : ℝ) := p.U r / p.W r
def A (r : ℝ) := p.ℓ*r/p.D - p.t r/(1+p.t r)

theorem hM : 0 < p.M := p.hn.trans_le p.hnM
theorem k_pos : 0 < p.k := p.hn.trans_le p.hnk
theorem D_pos : 0 < p.D :=
  add_pos_of_pos_of_nonneg (mul_pos p.hM p.hn) (mul_nonneg p.hg p.k_pos.le)
theorem σ_nonneg : 0 ≤ p.σ := mul_nonneg (mul_pos p.hM p.hn).le p.hd
theorem σ_lt : p.σ < p.n := by
  unfold σ
  linarith only [mul_lt_mul_of_pos_right p.hdM p.hn]
theorem ℓ_pos : 0 < p.ℓ := by unfold ℓ; linarith [p.σ_lt, p.hM]

/-- A short proof using (k-n)(2M-k) ≥ 0 avoids a case split at σ=M/2. -/
theorem gap : p.k - p.ℓ ≤ p.M - p.σ := by
  have h1 := mul_nonneg (sub_nonneg.mpr p.hnk)
    (show 0 ≤ 2*p.M-p.k by linarith only [p.hk, p.hnM])
  have h2 := mul_le_mul_of_nonneg_left p.hdk (mul_pos p.hM p.hn).le
  apply le_of_mul_le_mul_right _ p.k_pos
  unfold ℓ σ
  linarith only [h1,h2]

theorem linear_margin : 0 < p.ℓ * (p.C - p.n) - p.D := by
  have h1 := mul_le_mul_of_nonneg_left p.gap p.hg
  have h2 := mul_pos (sub_pos.mpr p.hgM)
    (sub_pos.mpr (p.σ_lt.trans_le p.hnM))
  unfold ℓ at h1
  unfold ℓ C D
  linarith only [h1,h2]

theorem quadratic_margin : 0 < p.ℓ^2 + 2*p.ℓ*(p.σ+p.g) - 2*p.D := by
  have h3 : 2*(p.k - p.ℓ) ≤ p.M := by
    have h4 : p.k - p.ℓ ≤ p.σ := by unfold ℓ; linarith only [p.hk]
    linarith only [p.gap, h4]
  have h1 := mul_le_mul_of_nonneg_left h3 p.hg
  have h2 := mul_pos (sub_pos.mpr p.hgM) p.hM
  have h4 := (sq_le_sq₀ p.σ_nonneg p.hn.le).mpr p.σ_lt.le
  unfold ℓ at h1
  unfold ℓ D
  linarith only [h1,h2,h4]

variable {r : ℝ} (hr : -p.n < r)
include hr

theorem H_pos : 0 < p.H r := by
  unfold H
  linarith only [p.hdM, mul_le_mul_of_nonneg_left
    (show -p.M ≤ r by linarith only [p.hnM,hr]) p.hd]

theorem W_pos : 0 < p.W r := by
  have h1 := mul_nonneg p.hg (show 0 ≤ p.k+r by linarith only [p.hnk,hr])
  have h2 := mul_pos (mul_pos p.hM p.hn) (p.H_pos hr)
  unfold H at h2
  unfold W D σ
  linarith only [h1,h2]

theorem t_domain : 0 < 1 + p.t r := by
  have h1 := mul_nonneg p.hg (show 0 ≤ p.k+r by linarith only [p.hnk,hr])
  have h2 := mul_pos (show 0 < p.M+r by linarith only [p.hnM,hr])
    (show 0 < p.n+r by linarith only [hr])
  unfold t
  have hW := p.W_pos hr
  field_simp
  unfold W D U ℓ
  linarith only [h1,h2]

theorem gain : 0 ≤ p.J / p.H r ∧ p.J / p.H r ≤ p.g := by
  constructor
  · exact div_nonneg (mul_nonneg p.hg (sub_nonneg.mpr p.hdk)) (p.H_pos hr).le
  · apply (div_le_iff₀ (p.H_pos hr)).mpr
    unfold J H
    apply mul_le_mul_of_nonneg_left _ p.hg
    linarith only [mul_nonneg p.hd (show 0 ≤ p.k+r by linarith only [p.hnk,hr])]


theorem A_pos_of_ne (hr0 : r ≠ 0) : 0 < p.A r := by
  have hw := p.W_pos hr
  have hd := p.D_pos
  have hf : 0 < p.W r + p.U r := by
    have h := mul_pos (p.t_domain hr) hw
    unfold t at h
    rw [add_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at h
    exact h
  have hh : p.t r / (1+p.t r) = p.U r / (p.W r + p.U r) := by
    rw [div_eq_div_iff (p.t_domain hr).ne' hf.ne']
    unfold t
    field_simp
  have hp : 0 < p.ℓ * (p.C+r) - p.D := by
    linarith only [p.linear_margin, mul_pos p.ℓ_pos
      (show 0 < p.n+r by linarith only [hr])]
  have hid : p.ℓ * r * (p.W r + p.U r) - p.U r * p.D =
      r^2 * (p.ℓ * (p.C+r) - p.D) := by
    unfold W U C ℓ
    ring
  unfold A
  rw [hh]
  exact sub_pos.mpr ((div_lt_div_iff₀ hf hd).mpr
    (sub_pos.mp (hid.symm ▸ mul_pos (sq_pos_of_ne_zero hr0) hp)))

theorem A_nonneg : 0 ≤ p.A r := by
  by_cases hr0 : r = 0
  · simp [A,t,U,hr0]
  exact (p.A_pos_of_ne hr hr0).le

theorem K_le_A (ht : 0 < p.t r) : K (p.t r) ≤ p.A r := by
  have hw := p.W_pos hr
  have hd := p.D_pos
  have hel := p.ℓ_pos
  have hr0 : 0 < r := by
    have hup : 0 < p.U r := (div_pos_iff_of_pos_right hw).mp ht
    have hsum : 0 < p.ℓ + r := by
      unfold ℓ
      linarith only [hr, p.σ_lt, p.hnM]
    exact (mul_pos_iff_of_pos_right hsum).mp hup
  have hy : 0 ≤ p.ℓ*r/p.D := (div_pos (mul_pos hel hr0) hd).le
  have hpoly : (2*p.D*(p.ℓ*r) + (p.ℓ*r)^2)*p.W r - 2*p.D^2*p.U r =
      r^2 * (p.D * (p.ℓ^2+2*p.ℓ*(p.σ+p.g)-2*p.D) + p.ℓ^2*(p.σ+p.g)*r) := by
    unfold W U
    ring
  have hnn := mul_nonneg (sq_nonneg r)
    (add_nonneg (mul_pos hd p.quadratic_margin).le
      (mul_nonneg (mul_nonneg (sq_nonneg p.ℓ) (add_nonneg p.σ_nonneg p.hg)) hr0.le))
  have hbase : p.t r ≤ p.ℓ*r/p.D + (p.ℓ*r/p.D)^2/2 := by
    unfold t
    field_simp
    linarith only [hpoly,hnn]
  have hlog : log (1 + p.t r) ≤ p.ℓ*r/p.D := by
    apply (log_le_iff_le_exp (p.t_domain hr)).mpr
    exact le_trans (by linarith only [hbase]) (quadratic_le_exp_of_nonneg hy)
  exact sub_le_sub hlog le_rfl

/-- The exact scalar expression for V' from Section 3, with j = J / H. -/
def slope (L m X r : ℝ) : ℝ :=
  -m * loss L (p.Q r) (p.A r) (X/p.Q r) (p.t r) +
    (p.J / p.H r) * (p.Q r * (p.t r - X/p.Q r) * K (X/p.Q r))

theorem slope_neg {L m X : ℝ} (hL : 0 < L) (hm : p.g < m)
    (hX : 0 < X + p.Q r) (hT : p.T r ≤ L) (off : X ≠ 0 ∨ r ≠ 0) :
    p.slope L m X r < 0 := by
  have hQ : 0 < p.Q r := div_pos (p.W_pos hr) (p.H_pos hr)
  have hx : 0 < 1 + X/p.Q r := by
    rw [← div_self hQ.ne', ← add_div]
    exact div_pos (by linarith only [hX]) hQ
  have hQt : p.Q r * p.t r = p.T r := by
    have hw := p.W_pos hr
    unfold Q t T
    rw [div_mul_div_comm, mul_comm (p.H r), mul_div_mul_left _ _ hw.ne']
  apply decay hL hQ hx (p.t_domain hr) (hQt.trans_le hT) (p.A_nonneg hr)
    (p.K_le_A hr) (p.gain hr).1 ((p.gain hr).2.trans_lt hm)
  exact off.imp (fun h => div_ne_zero h hQ.ne') (p.A_pos_of_ne hr)


/-- The sum is the positive denominator H(T+Q). -/
theorem F_pos : 0 < p.W r + p.U r := by
  have hw := p.W_pos hr
  have h := mul_pos (p.t_domain hr) hw
  unfold t at h
  rw [add_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at h
  exact h

theorem Q_pos : 0 < p.Q r := div_pos (p.W_pos hr) (p.H_pos hr)

theorem Q_mul_t : p.Q r * p.t r = p.T r := by
  unfold Q T t
  rw [div_mul_div_comm, mul_comm (p.H r), mul_div_mul_left _ _ (p.W_pos hr).ne']

theorem Q_deriv : HasDerivAt p.Q (p.J/(p.H r)^2) r := by
  have hw : HasDerivAt p.W (p.σ + p.g) r := by
    exact ((((hasDerivAt_id' r).const_mul (p.σ+p.g)).const_add p.D)).congr_deriv (mul_one _)
  have hh : HasDerivAt p.H p.d r := by
    exact ((((hasDerivAt_id' r).const_mul p.d).const_add 1)).congr_deriv (mul_one _)
  refine (hw.div hh (p.H_pos hr).ne').congr_deriv ?_
  congr 1
  unfold H W J D σ
  ring

/-- Q / (H (T + Q)²) in a form without nested quotients. -/
def density (r : ℝ) := p.W r / (p.W r + p.U r)^2

def G (r : ℝ) := ∫ u in (0 : ℝ)..r, p.density u

theorem G_deriv : HasDerivAt p.G (p.density r) r := by
  have hc : ContinuousOn p.density (Set.Ioi (-p.n)) := by
    exact ContinuousOn.div (f := p.W) (g := fun u => (p.W u + p.U u)^2)
      (by unfold W; fun_prop)
      (by unfold W U; fun_prop)
      (fun _ hu => pow_ne_zero _ (p.F_pos hu).ne')
  have sub : Set.uIcc 0 r ⊆ Set.Ioi (-p.n) := by
    intro u hu
    exact lt_of_lt_of_le (lt_min (by linarith only [p.hn]) hr) hu.1
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono sub).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc r hr)
    (hc.continuousAt (Ioi_mem_nhds hr))

theorem density_eq (X : ℝ) :
    p.density r * (p.H r * (X - p.T r)) =
    (X / p.Q r - p.t r) / (1 + p.t r)^2 := by
  have ht := p.t_domain hr
  have hq := p.Q_pos hr
  have hh := p.H_pos hr
  have hw := p.W_pos hr
  have hf := p.F_pos hr
  have hd : p.density r * p.H r * p.Q r * (1+p.t r)^2 = 1 := by
    unfold density Q t
    field_simp
  rw [← p.Q_mul_t hr, eq_div_iff (pow_ne_zero 2 ht.ne')]
  apply (mul_right_cancel₀ hq.ne')
  rw [sub_mul, div_mul_cancel₀ _ hq.ne']
  linear_combination (X - p.Q r * p.t r) * hd

omit hr in
private theorem entropy_deriv {X q : ℝ → ℝ} {u a b : ℝ}
    (hX : HasDerivAt X a u) (hq : HasDerivAt q b u) (hq0 : 0 < q u)
    (hx : 0 < 1 + X u/q u) :
    HasDerivAt (fun v => X v - q v * log (1 + X v / q v))
      ((X u/q u)/(1 + X u/q u)*a - b*K (X u/q u)) u := by
  have hy := ((hX.div hq hq0.ne').const_add 1).log hx.ne'
  refine (hX.sub (hq.mul hy)).congr_deriv ?_
  simp only [Pi.div_apply]
  have hsum : 0 < q u + X u := by
    have h := mul_pos hx hq0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hq0.ne'] at h
  unfold K
  field_simp
  ring


omit hr in
/-- Cancellation of the incidence term and the exact concave tangent remainder. -/
private theorem balance {q x t X T m L j b c : ℝ}
    (hx : 0 < 1 + x) (ht : 0 < 1 + t) (hX : q*x = X) (hT : q*t = T) :
    x/(1+x) * (m*(L-X) - c*(X+q)) - j*(X-T)*K x + c*X -
        m*L*(b + (x-t)/(1+t)^2) =
    -m * loss L q (b - t/(1+t)) x t + j * (q*(t-x)*K x) := by
  subst X T
  have hi : x/(1+x) * (m*(L-q*x) - c*(q*x+q)) + c*(q*x) =
      m*L*(x/(1+x)) - m*q*(x^2/(1+x)) := by
    field_simp
    ring
  have htan : x/(1+x) - t/(1+t) - (x-t)/(1+t)^2 =
      -(x-t)^2/((1+x)*(1+t)^2) := by
    field_simp
    ring
  unfold loss
  linear_combination hi + m*L*htan


end Rates
namespace Rates
variable (p : Rates)

/-- The logarithmic Lyapunov function of Section 3. Replacing log(I/I*) by
log I only changes the value by a constant on each fixed model. -/
def V (L m κ X I r : ℝ) :=
  X - p.Q r * log (1 + X / p.Q r) + κ * (I * (r + p.ℓ)) -
    m * L * (p.ℓ/p.D * log I + p.G r)

/-- The reduced equations at one time u. The hypotheses are on the three state
derivatives. No derivative or sign hypothesis about V is included. -/
structure SystemAt (L m κ : ℝ) (X I r : ℝ → ℝ) (u : ℝ) : Prop where
  dI : HasDerivAt I (r u * I u) u
  dr : HasDerivAt r (p.H (r u) * (X u - p.T (r u))) u
  dX : HasDerivAt X (m * (L-X u) - κ * I u * p.H (r u) * (X u + p.Q (r u))) u

variable {L m κ : ℝ} {X I r : ℝ → ℝ} {u : ℝ}

theorem V_deriv (sys : p.SystemAt L m κ X I r u)
    (hr : -p.n < r u) (hI : 0 < I u) (hX : 0 < X u + p.Q (r u)) :
    HasDerivAt (fun v => p.V L m κ (X v) (I v) (r v)) (p.slope L m (X u) (r u)) u := by
  have hq := p.Q_pos hr
  have hh := p.H_pos hr
  have hx : 0 < 1 + X u / p.Q (r u) := by
    rw [← div_self hq.ne', ← add_div]
    exact div_pos (by linarith only [hX]) hq
  have dq : HasDerivAt (fun v => p.Q (r v))
      (p.J / p.H (r u) * (X u - p.T (r u))) u := by
    refine ((p.Q_deriv hr).comp u sys.dr).congr_deriv ?_
    field_simp
  have dB := entropy_deriv sys.dX dq hq hx
  have dG : HasDerivAt (fun v => p.G (r v))
      ((X u / p.Q (r u) - p.t (r u)) / (1 + p.t (r u))^2) u :=
    ((p.G_deriv hr).comp u sys.dr).congr_deriv (p.density_eq hr (X u))
  have dY : HasDerivAt (fun v => κ * (I v * (r v + p.ℓ)))
      (κ * I u * p.H (r u) * X u) u := by
    refine ((sys.dI.mul (sys.dr.add_const p.ℓ)).const_mul κ).congr_deriv ?_
    have ht : p.H (r u) * p.T (r u) = r u * (p.ℓ + r u) := by
      unfold T U
      field_simp
    linear_combination -(κ * I u) * ht
  have dlog : HasDerivAt (fun v => p.ℓ / p.D * log (I v)) (p.ℓ * r u / p.D) u := by
    refine ((sys.dI.log hI.ne').const_mul (p.ℓ / p.D)).congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hI.ne']
    ring
  refine ((dB.add dY).sub ((dlog.add dG).const_mul (m*L))).congr_deriv ?_
  exact balance hx (p.t_domain hr) (mul_div_cancel₀ (X u) hq.ne') (p.Q_mul_t hr)

/-- Strict decay away from X = r = 0, on the portion T ≤ L of the domain.
This gives a derivative statement for every time at which the stated hypotheses hold. -/
theorem V_strict (sys : p.SystemAt L m κ X I r u)
    (hr : -p.n < r u) (hI : 0 < I u) (hX : 0 < X u + p.Q (r u))
    (hL : 0 < L) (hm : p.g < m) (hT : p.T (r u) ≤ L)
    (off : X u ≠ 0 ∨ r u ≠ 0) :
    deriv (fun v => p.V L m κ (X v) (I v) (r v)) u < 0 := by
  rw [(p.V_deriv sys hr hI hX).deriv]
  exact p.slope_neg hr hL hm hX hT off


theorem V_nonpos (sys : p.SystemAt L m κ X I r u)
    (hr : -p.n < r u) (hI : 0 < I u) (hX : 0 < X u + p.Q (r u))
    (hL : 0 < L) (hm : p.g < m) (hT : p.T (r u) ≤ L) :
    deriv (fun v => p.V L m κ (X v) (I v) (r v)) u ≤ 0 ∧
    (deriv (fun v => p.V L m κ (X v) (I v) (r v)) u = 0 ↔ X u = 0 ∧ r u = 0) := by
  by_cases h : X u ≠ 0 ∨ r u ≠ 0
  · have hlt := p.V_strict sys hr hI hX hL hm hT h
    refine ⟨hlt.le, ?_, ?_⟩
    · exact fun e => (hlt.ne e).elim
    · intro he
      rcases h with h|h
      · exact (h he.1).elim
      · exact (h he.2).elim
  push Not at h
  rw [(p.V_deriv sys hr hI hX).deriv]
  simp [slope, loss, h.1, h.2, A, t, U]

end Rates

/-- The original parameters, with the hypotheses specific to Section 3.
p = β_A, q = β_I, g = γ, da = δ_A, di = δ_I. -/
structure Model where
  μ : ℝ
  ν : ℝ
  α : ℝ
  g : ℝ
  da : ℝ
  di : ℝ
  p : ℝ
  q : ℝ
  hμ : 0 < μ
  hν : 0 ≤ ν
  hα : 0 < α
  hg : 0 ≤ g
  hda : 0 ≤ da
  hdi : 0 ≤ di
  hp : 0 ≤ p
  hq : 0 < q
  /-- The condition h ≥ k. -/
  higher : p ≤ q
  /-- The condition h > M. -/
  high : p * max (α + da + μ) (di + μ) < (di + μ)*p + α*q
  /-- The condition g < M. -/
  slow : g < max (α + da + μ) (di + μ)

namespace Model
variable (b : Model)

def a := b.α + b.da + b.μ
def B := b.di + b.μ
def m := b.μ + b.ν + b.g
def P := b.B * b.p + b.α*b.q
def L := b.P*((b.μ+b.g)/b.m) - b.a*b.B
def κ := b.P / b.α
def force (A I : ℝ) := b.p*A + b.q*I
def growth (A I : ℝ) := b.α*A/I - b.B
def X (S : ℝ) := b.P*S - b.a*b.B

theorem a_pos : 0 < b.a := by unfold a; linarith [b.hα,b.hda,b.hμ]
theorem B_pos : 0 < b.B := by unfold B; linarith [b.hdi,b.hμ]
theorem m_pos : 0 < b.m := by unfold m; linarith [b.hμ,b.hν,b.hg]
theorem P_pos : 0 < b.P :=
  add_pos_of_nonneg_of_pos (mul_nonneg b.B_pos.le b.hp) (mul_pos b.hα b.hq)

def rates : Rates where
  M := max b.a b.B
  n := min b.a b.B
  k := b.B + b.α
  d := b.p / b.P
  g := b.g
  hn := lt_min b.a_pos b.B_pos
  hnM := (min_le_left _ _).trans (le_max_left _ _)
  hnk := (min_le_right _ _).trans (le_add_of_nonneg_right b.hα.le)
  hk := by
    have h : b.α ≤ b.a := by unfold a; linarith [b.hμ,b.hda]
    rcases le_total b.a b.B with h'|h'
    · rw [min_eq_left h', max_eq_right h']; linarith
    · rw [min_eq_right h', max_eq_left h']; linarith
  hd := div_nonneg b.hp b.P_pos.le
  hdM := by rw [div_mul_eq_mul_div, div_lt_one b.P_pos]; exact b.high
  hdk := by
    rw [div_mul_eq_mul_div, div_le_one b.P_pos]
    unfold P
    linarith only [mul_le_mul_of_nonneg_left b.higher b.hα.le]
  hg := b.hg
  hgM := b.slow

theorem prod_eq : b.rates.M * b.rates.n = b.a*b.B := by
  change max b.a b.B * min b.a b.B = _
  rcases le_total b.a b.B with h|h
  · rw [min_eq_left h, max_eq_right h, mul_comm]
  · rw [min_eq_right h, max_eq_left h]

theorem sum_eq : b.rates.M + b.rates.n = b.a+b.B := by
  change max b.a b.B + min b.a b.B = _
  rcases le_total b.a b.B with h|h
  · rw [min_eq_left h, max_eq_right h, add_comm]
  · rw [min_eq_right h, max_eq_left h]

theorem W_eq (r : ℝ) : b.rates.W r =
    b.a*b.B*b.rates.H r + b.g*(r+b.B+b.α) := by
  unfold Rates.W Rates.D Rates.σ Rates.H
  rw [b.prod_eq]
  change b.a*b.B + b.g*(b.B+b.α) + (b.a*b.B*b.rates.d + b.g)*r = _
  ring

theorem scaled_force {A I : ℝ} (hI : 0 < I) :
    b.P * I * b.rates.H (b.growth A I) = b.α * b.force A I := by
  change b.P * I * (1 + b.p / b.P * (b.α*A/I - b.B)) = _
  have hP := b.P_pos
  field_simp
  unfold P force
  ring


theorem QT_eq {r : ℝ} (hr : -b.rates.n < r) :
    b.rates.H r * b.rates.Q r = b.a*b.B*b.rates.H r + b.g*(r+b.B+b.α) ∧
    b.rates.H r * (b.rates.T r + b.a*b.B) = (r+b.a)*(r+b.B) := by
  have hh := b.rates.H_pos hr
  constructor
  · unfold Rates.Q
    rw [mul_div_cancel₀ _ hh.ne', b.W_eq]
  · rw [mul_add]
    unfold Rates.T
    rw [mul_div_cancel₀ _ hh.ne']
    unfold Rates.U Rates.ℓ Rates.σ Rates.H
    rw [b.sum_eq, b.prod_eq]
    ring

theorem shifted_pos {S A I : ℝ} (hS : 0 < S) (hA : 0 ≤ A) (hI : 0 < I)
    (hr : -b.rates.n < b.growth A I) : 0 < b.X S + b.rates.Q (b.growth A I) := by
  have hH := b.rates.H_pos hr
  have h1 : 0 ≤ b.growth A I + b.B + b.α := by
    unfold growth
    rw [sub_add_cancel]
    exact add_nonneg (div_nonneg (mul_nonneg b.hα.le hA) hI.le) b.hα.le
  apply pos_of_mul_pos_right _ hH.le
  rw [mul_add, (b.QT_eq hr).1]
  unfold X
  linarith only [mul_pos hH (mul_pos b.P_pos hS), mul_nonneg b.hg h1]

theorem growth_rhs {S A I : ℝ} (hI : 0 < I) (hr : -b.rates.n < b.growth A I) :
    (b.α*(b.force A I*S-b.a*A)*I - b.α*A*(b.α*A-b.B*I))/I^2 =
    b.rates.H (b.growth A I) * (b.X S - b.rates.T (b.growth A I)) := by
  have h1 := (b.QT_eq hr).2
  rw [mul_add] at h1
  have h2 : b.rates.H (b.growth A I) * (b.X S - b.rates.T (b.growth A I)) =
      b.α * b.force A I * S / I - (b.growth A I + b.a)*(b.growth A I + b.B) := by
    rw [← b.scaled_force hI, ← h1]
    unfold X
    field_simp
    ring
  rw [h2]
  unfold growth
  field_simp
  ring

theorem susceptible_rhs {S A I R : ℝ} (hI : 0 < I)
    (hsum : S + A + I + R = 1) (hr : -b.rates.n < b.growth A I) :
    b.P * (b.μ + b.g*R - (b.μ + b.ν + b.force A I)*S) =
      b.m * (b.L - b.X S) - b.κ * I * b.rates.H (b.growth A I) *
        (b.X S + b.rates.Q (b.growth A I)) := by
  have h1 : b.m * (b.L - b.X S) = b.P * (b.μ+b.g-b.m*S) := by
    have hm := b.m_pos
    unfold L X
    field_simp
    ring
  have h2 : b.κ * I * b.rates.H (b.growth A I) *
      (b.X S + b.rates.Q (b.growth A I)) =
      b.P * (b.force A I*S + b.g*(A+I)) := by
    rw [mul_assoc (b.κ*I), mul_add (b.rates.H _), (b.QT_eq hr).1]
    have h3 : b.growth A I + b.B + b.α = b.α*A/I + b.α := by
      unfold growth
      ring
    rw [h3]
    have ha := b.hα
    unfold X κ
    field_simp
    linear_combination b.P * S * b.scaled_force (A := A) hI
  rw [h1,h2]
  unfold m
  linear_combination b.P * b.g * hsum

/-- The four equations and the unit-simplex identity at time u. -/
structure SolvesAt (S A I R : ℝ → ℝ) (u : ℝ) : Prop where
  total : S u + A u + I u + R u = 1
  dS : HasDerivAt S (b.μ + b.g * R u - (b.μ + b.ν + b.force (A u) (I u)) * S u) u
  dA : HasDerivAt A (b.force (A u) (I u) * S u - b.a * A u) u
  dI : HasDerivAt I (b.α * A u - b.B * I u) u
  dR : HasDerivAt R (b.da * A u + b.di * I u + b.ν * S u - (b.g + b.μ) * R u) u

variable {S A I R : ℝ → ℝ} {u : ℝ}

theorem reduction (sys : b.SolvesAt S A I R u)
    (hI : 0 < I u) (hr : -b.rates.n < b.growth (A u) (I u)) :
    b.rates.SystemAt b.L b.m b.κ (fun s => b.X (S s)) I
      (fun s => b.growth (A s) (I s)) u := by
  constructor
  · refine sys.dI.congr_deriv ?_
    unfold growth
    field_simp
  · exact ((((sys.dA.const_mul b.α).div sys.dI hI.ne').sub_const b.B)).congr_deriv
      (b.growth_rhs hI hr)
  · exact ((sys.dS.const_mul b.P).sub_const (b.a*b.B)).congr_deriv
      (b.susceptible_rhs hI sys.total hr)

def R₀ := b.P*((b.μ+b.g)/b.m)/(b.a*b.B)

def energy (S A I : ℝ) := b.rates.V b.L b.m b.κ (b.X S) I (b.growth A I)

/-- Pointwise derivative and equality case from Section 3, starting with the original ODE.
On the stated domain the derivative is nonpositive and can vanish only if
S is at its endemic value and I is instantaneously stationary. -/
theorem section_three (sys : b.SolvesAt S A I R u) (hR : 1 < b.R₀)
    (hS : 0 < S u) (hA : 0 ≤ A u) (hI : 0 < I u)
    (hr : -b.rates.n < b.growth (A u) (I u))
    (hT : b.rates.T (b.growth (A u) (I u)) ≤ b.L) :
    deriv (fun s => b.energy (S s) (A s) (I s)) u ≤ 0 ∧
    (deriv (fun s => b.energy (S s) (A s) (I s)) u = 0 ↔
      S u = b.a*b.B/b.P ∧ deriv I u = 0) := by
  have hL : 0 < b.L := sub_pos.mpr ((one_lt_div (mul_pos b.a_pos b.B_pos)).mp hR)
  have hm : b.rates.g < b.m := by
    change b.g < b.μ + b.ν + b.g
    linarith only [b.hμ,b.hν]
  have hX := b.shifted_pos hS hA hI hr
  obtain ⟨hneg, heq⟩ := b.rates.V_nonpos (b.reduction sys hI hr) hr hI hX hL hm hT
  refine ⟨hneg, heq.trans ?_⟩
  rw [sys.dI.deriv]
  unfold X growth
  rw [sub_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff b.P_pos.ne',
      div_eq_iff hI.ne', mul_comm b.P]

end Model
end SAIRS
end

noncomputable section
namespace SAIRS

private theorem peak {f : ℝ → ℝ} {τ : ℝ} (hp : Function.Periodic f τ)
    (ht : 0 < τ) (hc : Continuous f) :
    ∃ u, (∀ v, f v ≤ f u) ∧ deriv f u = 0 := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 0+τ by linarith)) hc.continuousOn
  have h : ∀ v, f v ≤ f u := by
    intro v
    obtain ⟨w,hw,he⟩ := hp.exists_mem_Ico ht v 0
    rw [he]
    exact hu ⟨hw.1,hw.2.le⟩
  exact ⟨u,h, IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall h)⟩

private theorem trough {f : ℝ → ℝ} {τ : ℝ} (hp : Function.Periodic f τ)
    (ht : 0 < τ) (hc : Continuous f) :
    ∃ u, (∀ v, f u ≤ f v) ∧ deriv f u = 0 := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 0+τ by linarith)) hc.continuousOn
  have h : ∀ v, f u ≤ f v := by
    intro v
    obtain ⟨w,hw,he⟩ := hp.exists_mem_Ico ht v 0
    rw [he]
    exact hu ⟨hw.1,hw.2.le⟩
  exact ⟨u,h, IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall h)⟩

private theorem periodic_antitone {f : ℝ → ℝ} {τ : ℝ} (hp : Function.Periodic f τ)
    (ht : 0 < τ) (ha : Antitone f) (u : ℝ) : deriv f u = 0 := by
  have hm : IsLocalMax f u := by
    apply Filter.Eventually.of_forall
    intro v
    obtain ⟨w,hw,he⟩ := hp.exists_mem_Ico ht v u
    exact he.trans_le (ha hw.1)
  exact hm.deriv_eq_zero

theorem Rates.T_compare (p : Rates) {r s L : ℝ} (hr : -p.n < r) (hrs : r ≤ s)
    (hL : 0 < L) (hs : p.T s ≤ L) : p.T r ≤ L := by
  by_cases h : r ≤ 0
  · have hplus : 0 < p.ℓ + r := by
      unfold ℓ
      linarith only [hr,p.σ_lt,p.hnM]
    exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hplus.le)
      (p.H_pos hr).le).trans hL.le
  have hr0 := le_of_not_ge h
  have hs0 := hr0.trans hrs
  have hdiff := mul_nonneg (sub_nonneg.mpr hrs)
    (add_nonneg (add_nonneg (add_nonneg hr0 hs0) p.ℓ_pos.le)
      (mul_nonneg (mul_nonneg p.hd hr0) hs0))
  refine le_trans ((div_le_div_iff₀ (p.H_pos hr) (p.H_pos (hr.trans_le hrs))).mpr ?_) hs
  unfold U H
  linarith only [hdiff]

namespace Model
variable (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ}

private theorem peak_S (sys : ∀ u, b.SolvesAt S A I R u)
    (hS : Function.Periodic S τ) (ht : 0 < τ)
    (hs : ∀ u, 0 ≤ S u) (ha : ∀ u, 0 ≤ A u) (hi : ∀ u, 0 ≤ I u) (v : ℝ) :
    b.X (S v) ≤ b.L := by
  obtain ⟨u,hu,du⟩ := peak hS ht (continuous_iff_continuousAt.mpr
    fun u => (sys u).dS.continuousAt)
  rw [(sys u).dS.deriv] at du
  have hforce : 0 ≤ b.force (A u) (I u) :=
    add_nonneg (mul_nonneg b.hp (ha u)) (mul_nonneg b.hq.le (hi u))
  have hR : R u ≤ 1-S u := by linarith only [(sys u).total,ha u,hi u]
  have hsu : S u ≤ (b.μ+b.g)/b.m := by
    apply (le_div_iff₀ b.m_pos).mpr
    unfold m
    linarith only [du, mul_le_mul_of_nonneg_left hR b.hg, mul_nonneg hforce (hs u)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left ((hu v).trans hsu) b.P_pos.le) le_rfl

private theorem growth_min (sys : ∀ u, b.SolvesAt S A I R u)
    (ht : 0 < τ) (hA : Function.Periodic A τ) (hI : Function.Periodic I τ)
    (hs : ∀ u, 0 < S u) (ha : ∀ u, 0 < A u) (hi : ∀ u, 0 < I u) (v : ℝ) :
    -b.rates.n < b.growth (A v) (I v) := by
  let f := fun z => b.growth (A z) (I z)
  have hper : Function.Periodic f τ := by intro z; unfold f; rw [hA z,hI z]
  have hder (z : ℝ) := ((((sys z).dA.const_mul b.α).div (sys z).dI
    (hi z).ne').sub_const b.B)
  obtain ⟨u,hu,du⟩ := trough hper ht
    (continuous_iff_continuousAt.mpr fun z => (hder z).continuousAt)
  have c : (b.α*(b.force (A u) (I u)*S u-b.a*A u)*I u -
      b.α*A u*(b.α*A u-b.B*I u))/(I u)^2 = 0 :=
    (hder u).deriv.symm.trans du
  have h0 := (div_eq_zero_iff.mp c).resolve_right (pow_ne_zero _ (hi u).ne')
  have hf : 0 < b.force (A u) (I u) :=
    add_pos_of_nonneg_of_pos (mul_nonneg b.hp (ha u).le) (mul_pos b.hq (hi u))
  have hx : 0 < b.a * I u + b.α * A u - b.B * I u := by
    apply pos_of_mul_pos_right _ (mul_pos b.hα (ha u)).le
    linarith only [h0, mul_pos (mul_pos (mul_pos b.hα hf) (hs u)) (hi u)]
  have h1 : -b.a < f u := by
    unfold f growth
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (hi u)]
    linarith only [hx]
  have h2 : -b.B < f u := by
    unfold f growth
    linarith only [div_pos (mul_pos b.hα (ha u)) (hi u)]
  refine lt_of_lt_of_le ?_ (hu v)
  change -min b.a b.B < f u
  rcases le_total b.a b.B with hab|hab
  · rw [min_eq_left hab]; exact h1
  · rw [min_eq_right hab]; exact h2


/-- Any positive periodic trajectory in this parameter sector is constant.
Periodicity itself is used to prove the two growth-domain inequalities. -/
theorem positive_periodic_constant (sys : ∀ u, b.SolvesAt S A I R u) (hR : 1 < b.R₀)
    (ht : 0 < τ) (hS : Function.Periodic S τ)
    (hA : Function.Periodic A τ) (hI : Function.Periodic I τ)
    (hs : ∀ u, 0 < S u) (ha : ∀ u, 0 < A u) (hi : ∀ u, 0 < I u)
    (x y : ℝ) : S x = S y ∧ A x = A y ∧ I x = I y ∧ R x = R y := by
  let f := fun u => b.growth (A u) (I u)
  let V := fun u => b.energy (S u) (A u) (I u)
  have hL : 0 < b.L := sub_pos.mpr ((one_lt_div (mul_pos b.a_pos b.B_pos)).mp hR)
  have hmin : ∀ u, -b.rates.n < f u := b.growth_min sys ht hA hI hs ha hi
  have hp : Function.Periodic f τ := by intro u; unfold f; rw [hA u,hI u]
  have hsys (u : ℝ) := b.reduction (sys u) (hi u) (hmin u)
  obtain ⟨u,hu,du⟩ := peak hp ht (continuous_iff_continuousAt.mpr
    fun z => (hsys z).dr.continuousAt)
  have hu0 : b.rates.H (f u) * (b.X (S u) - b.rates.T (f u)) = 0 :=
    (hsys u).dr.deriv.symm.trans du
  have hroot := sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left
    (b.rates.H_pos (hmin u)).ne')
  have hTu := hroot.symm.trans_le (b.peak_S sys hS ht
    (fun z => (hs z).le) (fun z => (ha z).le) (fun z => (hi z).le) u)
  have hT (z : ℝ) := b.rates.T_compare (hmin z) (hu z) hL hTu
  have hdec (z : ℝ) := b.section_three (sys z) hR (hs z) (ha z).le (hi z) (hmin z) (hT z)
  have hd : Differentiable ℝ V := fun z =>
    (b.rates.V_deriv (hsys z) (hmin z) (hi z)
      (b.shifted_pos (hs z) (ha z).le (hi z) (hmin z))).differentiableAt
  have hanti := antitone_of_deriv_nonpos hd (fun z => (hdec z).1)
  have hper : Function.Periodic V τ := by intro z; unfold V; rw [hS z,hA z,hI z]
  have heq (z : ℝ) := (hdec z).2.mp (periodic_antitone hper ht hanti z)
  have s := (heq x).1.trans (heq y).1.symm
  have i := is_const_of_deriv_eq_zero (f := I) (fun z => (sys z).dI.differentiableAt)
    (fun z => (heq z).2) x y
  have hz (z : ℝ) : b.α * A z = b.B * I z :=
    sub_eq_zero.mp ((sys z).dI.deriv.symm.trans (heq z).2)
  have a := mul_left_cancel₀ b.hα.ne' ((hz x).trans ((congrArg (b.B * ·) i).trans (hz y).symm))
  exact ⟨s,a,i, by linarith only [(sys x).total,(sys y).total,s,a,i]⟩


/-- If I vanishes at a time on a nonnegative periodic orbit, it vanishes everywhere.
The integrating factor exp(B u) makes I nondecreasing after rescaling. -/
private theorem zero_I (sys : ∀ u, b.SolvesAt S A I R u) (ht : 0 < τ)
    (hI : Function.Periodic I τ) (ha : ∀ u, 0 ≤ A u) (hi : ∀ u, 0 ≤ I u)
    {u : ℝ} (h0 : I u = 0) (v : ℝ) : I v = 0 := by
  let F := fun z => Real.exp (b.B*z) * I z
  have hder (z : ℝ) : HasDerivAt F (Real.exp (b.B*z) * b.α * A z) z := by
    refine ((((hasDerivAt_id' z).const_mul b.B).exp).mul (sys z).dI).congr_deriv ?_
    ring
  have hmon : Monotone F := monotone_of_deriv_nonneg (fun z => (hder z).differentiableAt)
    (fun z => (mul_nonneg (mul_pos (Real.exp_pos _) b.hα).le (ha z)).trans_eq (hder z).deriv.symm)
  obtain ⟨w,hw,hvw⟩ := hI.exists_mem_Ico ht v (u-τ)
  have hw0 := hmon (show w ≤ u by linarith only [hw.2])
  unfold F at hw0
  rw [h0,mul_zero] at hw0
  have he : Real.exp (b.B*w) * I w = 0 :=
    le_antisymm hw0 (mul_nonneg (Real.exp_pos _).le (hi w))
  exact hvw.trans ((mul_eq_zero.mp he).resolve_left (Real.exp_pos _).ne')

private theorem disease_free (sys : ∀ u, b.SolvesAt S A I R u)
    (ht : 0 < τ) (hS : Function.Periodic S τ)
    (hi : ∀ u, I u = 0) (x y : ℝ) :
    S x = S y ∧ A x = A y ∧ I x = I y ∧ R x = R y := by
  have ha (v : ℝ) : A v = 0 := by
    have h : deriv I v = 0 := by
      have hfun : I = fun _ => (0:ℝ) := funext hi
      rw [hfun]
      simp
    rw [(sys v).dI.deriv, hi v,mul_zero, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left b.hα.ne'
  have hrest (v : ℝ) (hd : deriv S v = 0) : S v = (b.μ+b.g)/b.m := by
    rw [(sys v).dS.deriv,ha v,hi v] at hd
    have hr : R v = 1 - S v := by linarith only [(sys v).total, ha v,hi v]
    rw [hr] at hd
    unfold force at hd
    apply (eq_div_iff b.m_pos.ne').mpr
    unfold m
    linarith only [hd]
  have hc : Continuous S := continuous_iff_continuousAt.mpr fun z => (sys z).dS.continuousAt
  obtain ⟨l,hl,dl⟩ := trough hS ht hc
  obtain ⟨u,hu,du⟩ := peak hS ht hc
  have hs (v : ℝ) : S v = (b.μ+b.g)/b.m :=
    le_antisymm ((hu v).trans_eq (hrest u du)) ((hrest l dl).symm.trans_le (hl v))
  have s := (hs x).trans (hs y).symm
  exact ⟨s,(ha x).trans (ha y).symm,(hi x).trans (hi y).symm,
    by linarith only [s,(sys x).total,(sys y).total,ha x,ha y,hi x,hi y]⟩

/-- No nonconstant periodic solutions on the entire closed simplex in the Section 3
parameter sector. A periodic solution is a function of real time with period τ > 0.
Periodicity of R follows from the simplex identity. -/
theorem periodic_constant (sys : ∀ u, b.SolvesAt S A I R u) (hR : 1 < b.R₀)
    (ht : 0 < τ) (hS : Function.Periodic S τ)
    (hA : Function.Periodic A τ) (hI : Function.Periodic I τ)
    (hs : ∀ u, 0 ≤ S u) (ha : ∀ u, 0 ≤ A u) (hi : ∀ u, 0 ≤ I u) (hr : ∀ u, 0 ≤ R u)
    (x y : ℝ) : S x = S y ∧ A x = A y ∧ I x = I y ∧ R x = R y := by
  by_cases h : ∃ u, I u = 0
  · obtain ⟨u,hu⟩ := h
    exact b.disease_free sys ht hS (b.zero_I sys ht hI ha hi hu) x y
  have hip (u : ℝ) : 0 < I u := lt_of_le_of_ne (hi u) (fun he => h ⟨u,he.symm⟩)
  have hsp (u : ℝ) : 0 < S u := by
    by_contra! hbad
    have hz := le_antisymm hbad (hs u)
    have hmin : IsLocalMin S u := Filter.Eventually.of_forall
      (fun v => hz.trans_le (hs v))
    have hd := hmin.deriv_eq_zero
    rw [(sys u).dS.deriv,hz,mul_zero,sub_zero] at hd
    exact (add_pos_of_pos_of_nonneg b.hμ (mul_nonneg b.hg (hr u))).ne' hd
  have hap (u : ℝ) : 0 < A u := by
    by_contra! hbad
    have hz := le_antisymm hbad (ha u)
    have hmin : IsLocalMin A u := Filter.Eventually.of_forall
      (fun v => hz.trans_le (ha v))
    have hd := hmin.deriv_eq_zero
    rw [(sys u).dA.deriv,hz] at hd
    simp only [force, mul_zero, zero_add, sub_zero] at hd
    exact (mul_pos (mul_pos b.hq (hip u)) (hsp u)).ne' hd
  exact b.positive_periodic_constant sys hR ht hS hA hI hsp hap hip x y

end Model
end SAIRS
end


/- Check that the parameter sector includes a concrete point of the Wide box. -/
namespace SAIRS
noncomputable def wideExample : Model where
  μ := 1/10
  ν := 1/10
  α := 4
  g := 1
  da := 1/4
  di := 3
  p := 7
  q := 128
  hμ := by norm_num
  hν := by norm_num
  hα := by norm_num
  hg := by norm_num
  hda := by norm_num
  hdi := by norm_num
  hp := by norm_num
  hq := by norm_num
  higher := by norm_num
  high := by norm_num [max_def]
  slow := by norm_num [max_def]

theorem wideExample_threshold : 1 < wideExample.R₀ := by
  norm_num [Model.R₀, Model.P, Model.m, Model.a, Model.B, wideExample]
end SAIRS

#print axioms SAIRS.Model.section_three
#print axioms SAIRS.Model.periodic_constant
#print axioms SAIRS.wideExample_threshold
```
