# A Lean proof of global asymptotic stability for constant-rate SAIRS

This note accompanies [PR 769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769). It contains the complete source for a proposed resolution of [Ottaviano, Sensi and Sottile, Conjecture 15](https://arxiv.org/abs/2109.05122). The certified computation in this PR still claims only the volume of the two boxes. Its script plays no role in the Lean verification.

## What to review

The last theorem, [`SAIRS.global_result`](https://github.com/CaseyRDolan/left-to-solve-biology/blob/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs/SAIRSExtended.lean#L4533), lists all scalar assumptions. Compare `SAIRS.equations`, `SAIRS.solves`, `SAIRS.admissible`, `SAIRS.domain` and `SAIRS.interior₄` with the paper. The four components are ordered $(S,A,I,R)$. In the supporting lemmas `p`, `q`, `g`, `da` and `di` denote $\beta_A,\beta_I,\gamma,\delta_A,\delta_I$.

Assume nonnegative constant rates, $\alpha>0$, $\delta_I+\mu>0$ and

$$
1<\left(\beta_A+\frac{\alpha\beta_I}{\delta_I+\mu}\right)
\frac{\gamma+\mu}{(\alpha+\delta_A+\mu)(\nu+\gamma+\mu)}.
$$

Start in the nonnegative unit simplex with $A+I>0$. If $\beta_I=0$, also require $A>0$ because the face $A=0$ is then invariant. This covers all strictly positive initial states. The threshold forces $\gamma+\mu>0$ and at least one positive transmission rate. The proof allows $\mu=0$ and imposes no comparison between $\beta_A$ and $\delta_I$.

`SAIRS.solves` requires continuity for $t\ge 0$ and the four equations for $t>0$. The theorem proves the following conclusions.

1. The specified endemic equilibrium belongs to the domain, is stationary and is the only stationary point there.
2. Every admissible initial condition has a forward solution. Two forward solutions with the same initial state agree for all nonnegative times. The separate theorem `SAIRS.Params.continuation` extends finite solution segments.
3. Every such solution stays in the domain and tends to the endemic equilibrium. Strictly positive initial coordinates stay strictly positive at every finite time. The limiting $R$ coordinate is positive exactly when $\delta_A+\delta_I+\nu>0$.
4. For every $\varepsilon>0$ there is a $\delta>0$ that keeps the entire forward trajectory within $\varepsilon$ of equilibrium whenever its initial distance is below $\delta$. This uses the maximum distance on all four coordinates.

## Two proposed formal statements

The [verification package](https://github.com/CaseyRDolan/left-to-solve-biology/tree/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs) supplies the same argument as a standalone file and as two one-file proofs. Both exact-type checks passed locally under the unmodified `tools/guard.py` at repository commit `40df138e`. The checks use the respective authors’ statement files unchanged. These are proposed translations for maintainer review.

| Proposed statement | Main domain choice | Local verification |
|---|---|---|
| [#989](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989) by bigdog69-lab | Positive $\mu$, with a boundary equilibrium allowed when the incoming rates to $R$ vanish | [Proof](https://github.com/CaseyRDolan/left-to-solve-biology/blob/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs/pr989/proofs/sairs-global-stability-conjecture.lean) and [guard verdict](https://github.com/CaseyRDolan/left-to-solve-biology/blob/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs/logs/pr989.json) |
| [#1133](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133) by 0thomas | Allows $\mu=0$, requires positive total inflow coefficient for $R$ and asks for uniqueness of solutions | [Proof](https://github.com/CaseyRDolan/left-to-solve-biology/blob/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs/pr1133/proofs/sairs-global-stability-conjecture.lean) and [guard verdict](https://github.com/CaseyRDolan/left-to-solve-biology/blob/dd18a783ef0d49030efef85484fa84c05d275b4b/verification/sairs/logs/pr1133.json) |

Both proposals cite the earlier argument in #769. The proof below extends that argument. The two submitted statement files supplied the target types. The respective checks elaborate a proof against each type and then inspect its axioms. The statements' required placeholders do not occur in the dependencies of either proof.

## Proof outline

The [manuscript](../../evidence/sairs-global-stability-conjecture/CaseyRDolan-1/README.md) describes the strategy. The formalization makes the following choices.

- When $\beta_I>0$, the derivative of $(A+\theta I)\exp(-c(S-S_0)^2/2)$ is positive whenever this quantity is sufficiently small along a trajectory. For $\beta_I=0$, `Flow.persistA` instead uses $A\exp(cS-dI)$ with $cm=\beta_A$ and $d(\delta_I+\mu)=c\gamma$. On $A=0$, the coefficient of this quantity in its derivative reduces to $\beta_A S_0-a>0$.
- `Flow.interior_limit` uses extrema on the limit set to show positivity of $I$, then $S$ and $A$. When $\mu=0$, positivity of $I$ and $\delta_I>0$ first force positivity of $R$. In the logarithmic case, `mixed_bound` gives a strict inequality away from zero loss, including when $m=\gamma$.
- `LongTime.Orbit.stationary` uses a speed bound and the mean value theorem at extrema on the limit set. `LongTime.Orbit.lyapunov` shows that a nonincreasing energy has zero derivative on that set. For these equations, $I'=0$ throughout the limit set already forces convergence.
- `Params.stability` proves the local assertion using a quadratic Lyapunov function built from the cubic Hurwitz inequality. It controls the nonlinear remainder on a compact sphere and uses a first-exit argument.
- `Params.global_stability` combines the rate cases. The extra restrictions in `SAIRS.Model` are local to Section 3. Section 4 uses the state itself to represent the auxiliary filter, with a separate quadratic storage function at the singular parameter value. The lemma `storage_B` handles $\beta_I=0$. Section 5 includes $mC=D$.
- In Section 6 the formal proof uses the kinetic correction $j_6 r^2/(2H)$ in unscaled coordinates, where $H=1+\beta_A r/P$. `Last.form_sign` verifies the resulting inequality by completing a square. This differs from the correction in the manuscript.
- For Section 7, `Certificate.four_forms` checks the matrices directly. Each of 16 endpoint families uses four cubic Bernstein coefficient matrices. Lean verifies all four variants of each of these 64 matrices, the polynomial identities, interpolation and model bounds. No external numerical result is assumed.
- `Params.extended_solution` uses Picard–Lindelöf on finite intervals for a bounded Lipschitz extension. `Params.invariant` proves that valid starting points stay in the simplex, where the extension agrees with the equations. `Params.unique_segment` gives uniqueness for the original equations independently of any bound on the trajectory.

## Replay

From a checkout with the repository's Lean 4.33.1 and Mathlib dependencies available, extract and check the single Lean block.

```sh
sed -n '/^```lean$/,/^```$/p' notes/sairs-global-stability-conjecture/CaseyRDolan-1.md | sed '1d;$d' > SAIRSExtended.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SAIRSExtended.olean SAIRSExtended.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v SAIRSExtended'
```

The clean local compile and replay passed. The main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The extracted source has SHA-256 `9bcdcc28b504a26a9474bfa985ecb0acae53af8798e26dccb6b2ad0e0b27ce02`. The problem currently uses the `certified` route. This note supplies the formalization for review and does not assert an upstream Lean verdict.

```lean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Global asymptotic stability for the constant-rate SAIRS model

Formal companion to Left to Solve Biology PR 769
https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769

In a matching Mathlib project with Lean 4.33.1 run
    lake env lean SAIRSExtended.lean

SAIRS.Params has nonnegative constant rates, with α, δ_I + μ and γ + μ
strictly positive and at least one positive transmission rate. The extra restrictions in SAIRS.Model
are local to one case. The overall theorem is in SAIRS.Params.

SAIRS.Params.Flow encodes a forward solution on the simplex with A + I > 0
initially, also requiring A > 0 when β_I = 0.
SAIRS.Params.equilibrium and endemic_unique establish the equilibrium facts.
SAIRS.Params.Flow.interior_limit proves persistence when R₀ > 1.
SAIRS.Params.stability proves Lyapunov stability.
SAIRS.Params.global_stability covers all rate orderings above threshold.
SAIRS.Params.four_limits gives all four limits from the original equations.

SAIRS.Params.continuation shows every admissible solution segment extends.
SAIRS.Params.conjecture15 proves stability using the four original equations.
SAIRS.Params.strict_forward proves strict positivity for interior starts.
SAIRS.global_result near the end is the combined theorem with all scalar
hypotheses visible. See equations, solves, admissible, domain and interior₄.
The definition of a solution does not assume invariance or convergence.

All arithmetic certificates used in the argument are checked here in Lean.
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
    (hA : 0 ≤ A) (hAt : 0 < t → K t ≤ A) (hpos : 0 < loss L Q A x t) :
    Q * (t - x) * K x < loss L Q A x t := by
  obtain ⟨hk, hku⟩ := K_bounds hx
  by_cases he : x = 0
  · simpa [he,K] using hpos
  have hD : 0 < x^2 / (1 + x) := div_pos (sq_pos_of_ne_zero he) hx
  have hB : 0 ≤ (x-t)^2 / ((1+x)*(1+t)^2) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.le (sq_nonneg _))
  unfold loss
  by_cases hxt : t ≤ x
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hQ.le (sub_nonpos.mpr hxt)) hk).trans_lt
      hpos
  have hxt' : x < t := lt_of_not_ge hxt
  by_cases ht0 : t ≤ 0
  · have h1 : Q * (t - x) < Q := by nlinarith [mul_pos hQ hx]
    have h2 := mul_le_mul_of_nonneg_left hku (mul_nonneg hQ.le (sub_nonneg.mpr hxt'.le))
    exact (h2.trans_lt (mul_lt_mul_of_pos_right h1 hD)).trans_le
      (le_add_of_nonneg_left (mul_nonneg hL.le (add_nonneg hA hB)))
  have htpos : 0 < t := lt_of_not_ge ht0
  by_cases hx0 : 0 ≤ x
  · have h1 : Q * (t - x) ≤ L := by nlinarith [mul_nonneg hQ.le hx0]
    have h2 : K x ≤ A := (K_mono hx0 hxt'.le).trans (hAt htpos)
    exact (mul_le_mul h1 (h2.trans (le_add_of_nonneg_right hB)) hk hL.le).trans_lt
      (lt_add_of_pos_right _ (mul_pos hQ hD))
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
    _ ≤ Q * (t-x) * (x^2 / (1+x)) :=
      mul_le_mul_of_nonneg_left hku (mul_nonneg hQ.le (sub_nonneg.mpr hxt'.le))
    _ < (L + Q) * (x^2 / (1+x)) := by
      apply mul_lt_mul_of_pos_right _ hD
      nlinarith [mul_pos hQ hx]
    _ = L * (x^2 / (1+x)) + Q * (x^2 / (1+x)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      (hd.trans (le_add_of_nonneg_left hA)) hL.le) le_rfl

/-- A strict derivative estimate once the two scalar bounds on A hold. -/
theorem decay {m L Q j A x t : ℝ} (hL : 0 < L) (hQ : 0 < Q)
    (hx : 0 < 1 + x) (ht : 0 < 1 + t) (hT : Q * t ≤ L)
    (hA : 0 ≤ A) (hAt : 0 < t → K t ≤ A) (hj : 0 ≤ j) (hjm : j ≤ m) (hm : 0 < m)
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
  rcases hj.eq_or_lt with he|he
  · rw [← he,zero_mul,add_zero]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hm) hpos
  have h := mul_lt_mul_of_pos_left (mixed_bound hL hQ hx ht hT hA hAt hpos) he
  linarith only [h,mul_le_mul_of_nonneg_right hjm hpos.le]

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

def σ (p : Rates) := p.M * p.n * p.d
def ℓ (p : Rates) := p.M + p.n - p.σ
def C (p : Rates) := p.M + p.n + p.g
def D (p : Rates) := p.M * p.n + p.g * p.k
def H (p : Rates) (r : ℝ) := 1 + p.d*r
def J (p : Rates) := p.g * (1 - p.d*p.k)
def W (p : Rates) (r : ℝ) := p.D + (p.σ + p.g)*r
def U (p : Rates) (r : ℝ) := r * (p.ℓ + r)
def Q (p : Rates) (r : ℝ) := p.W r / p.H r
def T (p : Rates) (r : ℝ) := p.U r / p.H r
def t (p : Rates) (r : ℝ) := p.U r / p.W r
def A (p : Rates) (r : ℝ) := p.ℓ*r/p.D - p.t r/(1+p.t r)

theorem hM (p : Rates) : 0 < p.M := p.hn.trans_le p.hnM
theorem k_pos (p : Rates) : 0 < p.k := p.hn.trans_le p.hnk
theorem D_pos (p : Rates) : 0 < p.D :=
  add_pos_of_pos_of_nonneg (mul_pos p.hM p.hn) (mul_nonneg p.hg p.k_pos.le)
theorem σ_nonneg (p : Rates) : 0 ≤ p.σ := mul_nonneg (mul_pos p.hM p.hn).le p.hd
theorem σ_lt (p : Rates) : p.σ < p.n := by
  unfold σ
  linarith only [mul_lt_mul_of_pos_right p.hdM p.hn]
theorem ℓ_pos (p : Rates) : 0 < p.ℓ := by unfold ℓ; linarith [p.σ_lt, p.hM]

/-- A short proof using (k-n)(2M-k) ≥ 0 avoids a case split at σ=M/2. -/
theorem gap (p : Rates) : p.k - p.ℓ ≤ p.M - p.σ := by
  have h1 := mul_nonneg (sub_nonneg.mpr p.hnk)
    (show 0 ≤ 2*p.M-p.k by linarith only [p.hk, p.hnM])
  have h2 := mul_le_mul_of_nonneg_left p.hdk (mul_pos p.hM p.hn).le
  apply le_of_mul_le_mul_right _ p.k_pos
  unfold ℓ σ
  linarith only [h1,h2]

theorem linear_margin (p : Rates) : 0 < p.ℓ * (p.C - p.n) - p.D := by
  have h1 := mul_le_mul_of_nonneg_left p.gap p.hg
  have h2 := mul_pos (sub_pos.mpr p.hgM)
    (sub_pos.mpr (p.σ_lt.trans_le p.hnM))
  unfold ℓ at h1
  unfold ℓ C D
  linarith only [h1,h2]

theorem quadratic_margin (p : Rates) : 0 < p.ℓ^2 + 2*p.ℓ*(p.σ+p.g) - 2*p.D := by
  have h3 : 2*(p.k - p.ℓ) ≤ p.M := by
    have h4 : p.k - p.ℓ ≤ p.σ := by unfold ℓ; linarith only [p.hk]
    linarith only [p.gap, h4]
  have h1 := mul_le_mul_of_nonneg_left h3 p.hg
  have h2 := mul_pos (sub_pos.mpr p.hgM) p.hM
  have h4 := (sq_le_sq₀ p.σ_nonneg p.hn.le).mpr p.σ_lt.le
  unfold ℓ at h1
  unfold ℓ D
  linarith only [h1,h2,h4]

theorem H_pos (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 < p.H r := by
  unfold H
  linarith only [p.hdM, mul_le_mul_of_nonneg_left
    (show -p.M ≤ r by linarith only [p.hnM,hr]) p.hd]

theorem W_pos (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 < p.W r := by
  have h1 := mul_nonneg p.hg (show 0 ≤ p.k+r by linarith only [p.hnk,hr])
  have h2 := mul_pos (mul_pos p.hM p.hn) (p.H_pos hr)
  unfold H at h2
  unfold W D σ
  linarith only [h1,h2]

theorem t_domain (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 < 1 + p.t r := by
  have h1 := mul_nonneg p.hg (show 0 ≤ p.k+r by linarith only [p.hnk,hr])
  have h2 := mul_pos (show 0 < p.M+r by linarith only [p.hnM,hr])
    (show 0 < p.n+r by linarith only [hr])
  unfold t
  have hW := p.W_pos hr
  field_simp
  unfold W D U ℓ
  linarith only [h1,h2]

theorem gain (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 ≤ p.J / p.H r ∧ p.J / p.H r ≤ p.g := by
  constructor
  · exact div_nonneg (mul_nonneg p.hg (sub_nonneg.mpr p.hdk)) (p.H_pos hr).le
  · apply (div_le_iff₀ (p.H_pos hr)).mpr
    unfold J H
    apply mul_le_mul_of_nonneg_left _ p.hg
    linarith only [mul_nonneg p.hd (show 0 ≤ p.k+r by linarith only [p.hnk,hr])]

theorem A_pos_of_ne (p : Rates) {r : ℝ} (hr : -p.n < r) (hr0 : r ≠ 0) : 0 < p.A r := by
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

theorem A_nonneg (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 ≤ p.A r := by
  by_cases hr0 : r = 0
  · simp [A,t,U,hr0]
  exact (p.A_pos_of_ne hr hr0).le

theorem K_le_A (p : Rates) {r : ℝ} (hr : -p.n < r) (ht : 0 < p.t r) : K (p.t r) ≤ p.A r := by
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
def slope (p : Rates) (L m X r : ℝ) : ℝ :=
  -m * loss L (p.Q r) (p.A r) (X/p.Q r) (p.t r) +
    (p.J / p.H r) * (p.Q r * (p.t r - X/p.Q r) * K (X/p.Q r))

theorem slope_neg (p : Rates) {r : ℝ} (hr : -p.n < r) {L m X : ℝ} (hL : 0 < L) (hm : p.g ≤ m) (hm0 : 0 < m)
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
    (p.K_le_A hr) (p.gain hr).1 ((p.gain hr).2.trans hm) hm0
  exact off.imp (fun h => div_ne_zero h hQ.ne') (p.A_pos_of_ne hr)

/-- The sum is the positive denominator H(T+Q). -/
theorem F_pos (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 < p.W r + p.U r := by
  have hw := p.W_pos hr
  have h := mul_pos (p.t_domain hr) hw
  unfold t at h
  rw [add_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at h
  exact h

theorem Q_pos (p : Rates) {r : ℝ} (hr : -p.n < r) : 0 < p.Q r := div_pos (p.W_pos hr) (p.H_pos hr)

theorem Q_mul_t (p : Rates) {r : ℝ} (hr : -p.n < r) : p.Q r * p.t r = p.T r := by
  unfold Q T t
  rw [div_mul_div_comm, mul_comm (p.H r), mul_div_mul_left _ _ (p.W_pos hr).ne']

theorem Q_deriv (p : Rates) {r : ℝ} (hr : -p.n < r) : HasDerivAt p.Q (p.J/(p.H r)^2) r := by
  have hw : HasDerivAt p.W (p.σ + p.g) r := by
    exact ((((hasDerivAt_id' r).const_mul (p.σ+p.g)).const_add p.D)).congr_deriv (mul_one _)
  have hh : HasDerivAt p.H p.d r := by
    exact ((((hasDerivAt_id' r).const_mul p.d).const_add 1)).congr_deriv (mul_one _)
  refine (hw.div hh (p.H_pos hr).ne').congr_deriv ?_
  congr 1
  unfold H W J D σ
  ring

/-- Q / (H (T + Q)²) in a form without nested quotients. -/
def density (p : Rates) (r : ℝ) := p.W r / (p.W r + p.U r)^2

def G (p : Rates) (r : ℝ) := ∫ u in (0 : ℝ)..r, p.density u

theorem G_deriv (p : Rates) {r : ℝ} (hr : -p.n < r) : HasDerivAt p.G (p.density r) r := by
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

theorem density_eq (p : Rates) {r : ℝ} (hr : -p.n < r) (X : ℝ) :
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

/-- The logarithmic Lyapunov function of Section 3. Replacing log(I/I*) by
log I only changes the value by a constant on each fixed model. -/
def V (p : Rates) (L m κ X I r : ℝ) :=
  X - p.Q r * log (1 + X / p.Q r) + κ * (I * (r + p.ℓ)) -
    m * L * (p.ℓ/p.D * log I + p.G r)

/-- The reduced equations at one time u. The hypotheses are on the three state
derivatives. No derivative or sign hypothesis about V is included. -/
structure SystemAt (p : Rates) (L m κ : ℝ) (X I r : ℝ → ℝ) (u : ℝ) : Prop where
  dI : HasDerivAt I (r u * I u) u
  dr : HasDerivAt r (p.H (r u) * (X u - p.T (r u))) u
  dX : HasDerivAt X (m * (L-X u) - κ * I u * p.H (r u) * (X u + p.Q (r u))) u

theorem V_deriv (p : Rates) {L m κ : ℝ} {X I r : ℝ → ℝ} {u : ℝ} (sys : p.SystemAt L m κ X I r u)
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
theorem V_strict (p : Rates) {L m κ : ℝ} {X I r : ℝ → ℝ} {u : ℝ} (sys : p.SystemAt L m κ X I r u)
    (hr : -p.n < r u) (hI : 0 < I u) (hX : 0 < X u + p.Q (r u))
    (hL : 0 < L) (hm : p.g ≤ m) (hm0 : 0 < m) (hT : p.T (r u) ≤ L)
    (off : X u ≠ 0 ∨ r u ≠ 0) :
    deriv (fun v => p.V L m κ (X v) (I v) (r v)) u < 0 := by
  rw [(p.V_deriv sys hr hI hX).deriv]
  exact p.slope_neg hr hL hm hm0 hX hT off

theorem V_nonpos (p : Rates) {L m κ : ℝ} {X I r : ℝ → ℝ} {u : ℝ} (sys : p.SystemAt L m κ X I r u)
    (hr : -p.n < r u) (hI : 0 < I u) (hX : 0 < X u + p.Q (r u))
    (hL : 0 < L) (hm : p.g ≤ m) (hm0 : 0 < m) (hT : p.T (r u) ≤ L) :
    deriv (fun v => p.V L m κ (X v) (I v) (r v)) u ≤ 0 ∧
    (deriv (fun v => p.V L m κ (X v) (I v) (r v)) u = 0 ↔ X u = 0 ∧ r u = 0) := by
  by_cases h : X u ≠ 0 ∨ r u ≠ 0
  · have hlt := p.V_strict sys hr hI hX hL hm hm0 hT h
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

/-- The original parameters, without sector restrictions.
p = β_A, q = β_I, g = γ, da = δ_A, di = δ_I. -/
structure Params where
  μ : ℝ
  ν : ℝ
  α : ℝ
  g : ℝ
  da : ℝ
  di : ℝ
  p : ℝ
  q : ℝ
  hμ : 0 ≤ μ
  hν : 0 ≤ ν
  hα : 0 < α
  hg : 0 ≤ g
  hda : 0 ≤ da
  hdi : 0 ≤ di
  hp : 0 ≤ p
  hq : 0 ≤ q
  hpq : 0 < p ∨ 0 < q
  hB : 0 < di + μ
  hgm : 0 < g + μ

/-- The extra assumptions used for the logarithmic Lyapunov function. -/
structure Model extends Params where
  /-- The condition h ≥ k. -/
  higher : p ≤ q
  /-- The condition h > M. -/
  high : p * max (α + da + μ) (di + μ) < (di + μ)*p + α*q
  /-- The condition g < M. -/
  slow : g < max (α + da + μ) (di + μ)

namespace Params

def a (b : Params) := b.α + b.da + b.μ
def B (b : Params) := b.di + b.μ
def m (b : Params) := b.μ + b.ν + b.g
def P (b : Params) := b.B * b.p + b.α*b.q
def L (b : Params) := b.P*((b.μ+b.g)/b.m) - b.a*b.B
def κ (b : Params) := b.P / b.α
def force (b : Params) (A I : ℝ) := b.p*A + b.q*I
def growth (b : Params) (A I : ℝ) := b.α*A/I - b.B
def X (b : Params) (S : ℝ) := b.P*S - b.a*b.B

theorem a_pos (b : Params) : 0 < b.a := by unfold a; linarith [b.hα,b.hda,b.hμ]
theorem B_pos (b : Params) : 0 < b.B := b.hB
theorem m_pos (b : Params) : 0 < b.m := by unfold m; linarith [b.hgm,b.hν]
theorem P_pos (b : Params) : 0 < b.P :=
  by
    rcases b.hpq with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos b.B_pos h) (mul_nonneg b.hα.le b.hq)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg b.B_pos.le b.hp) (mul_pos b.hα h)

def R₀ (b : Params) := b.P*((b.μ+b.g)/b.m)/(b.a*b.B)

/-- The four equations and the unit-simplex identity at time u. -/
structure SolvesAt (b : Params) (S A I R : ℝ → ℝ) (u : ℝ) : Prop where
  total : S u + A u + I u + R u = 1
  dS : HasDerivAt S (b.μ + b.g * R u - (b.μ + b.ν + b.force (A u) (I u)) * S u) u
  dA : HasDerivAt A (b.force (A u) (I u) * S u - b.a * A u) u
  dI : HasDerivAt I (b.α * A u - b.B * I u) u
  dR : HasDerivAt R (b.da * A u + b.di * I u + b.ν * S u - (b.g + b.μ) * R u) u

end Params
open Params
namespace Model
theorem q_pos (b : Model) : 0 < b.q := b.hpq.elim (fun h => h.trans_le b.higher) id

def rates (b : Model) : Rates where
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

theorem prod_eq (b : Model) : b.rates.M * b.rates.n = b.a*b.B := by
  change max b.a b.B * min b.a b.B = _
  rcases le_total b.a b.B with h|h
  · rw [min_eq_left h, max_eq_right h, mul_comm]
  · rw [min_eq_right h, max_eq_left h]

theorem sum_eq (b : Model) : b.rates.M + b.rates.n = b.a+b.B := by
  change max b.a b.B + min b.a b.B = _
  rcases le_total b.a b.B with h|h
  · rw [min_eq_left h, max_eq_right h, add_comm]
  · rw [min_eq_right h, max_eq_left h]

theorem W_eq (b : Model) (r : ℝ) : b.rates.W r =
    b.a*b.B*b.rates.H r + b.g*(r+b.B+b.α) := by
  unfold Rates.W Rates.D Rates.σ Rates.H
  rw [b.prod_eq]
  change b.a*b.B + b.g*(b.B+b.α) + (b.a*b.B*b.rates.d + b.g)*r = _
  ring

theorem scaled_force (b : Model) {A I : ℝ} (hI : 0 < I) :
    b.P * I * b.rates.H (b.growth A I) = b.α * b.force A I := by
  change b.P * I * (1 + b.p / b.P * (b.α*A/I - b.B)) = _
  have hP := b.P_pos
  field_simp
  unfold P force
  ring

theorem QT_eq (b : Model) {r : ℝ} (hr : -b.rates.n < r) :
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

theorem shifted_pos (b : Model) {S A I : ℝ} (hS : 0 < S) (hA : 0 ≤ A) (hI : 0 < I)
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

theorem growth_rhs (b : Model) {S A I : ℝ} (hI : 0 < I) (hr : -b.rates.n < b.growth A I) :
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

theorem susceptible_rhs (b : Model) {S A I R : ℝ} (hI : 0 < I)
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

theorem reduction (b : Model) {S A I R : ℝ → ℝ} {u : ℝ} (sys : b.SolvesAt S A I R u)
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

def energy (b : Model) (S A I : ℝ) := b.rates.V b.L b.m b.κ (b.X S) I (b.growth A I)

/-- Pointwise derivative and equality case from Section 3, starting with the original ODE.
On the stated domain the derivative is nonpositive and can vanish only if
S is at its endemic value and I is instantaneously stationary. -/
theorem section_three (b : Model) {S A I R : ℝ → ℝ} {u : ℝ} (sys : b.SolvesAt S A I R u) (hR : 1 < b.R₀)
    (hS : 0 < S u) (hA : 0 ≤ A u) (hI : 0 < I u)
    (hr : -b.rates.n < b.growth (A u) (I u))
    (hT : b.rates.T (b.growth (A u) (I u)) ≤ b.L) :
    deriv (fun s => b.energy (S s) (A s) (I s)) u ≤ 0 ∧
    (deriv (fun s => b.energy (S s) (A s) (I s)) u = 0 ↔
      S u = b.a*b.B/b.P ∧ deriv I u = 0) := by
  have hL : 0 < b.L := sub_pos.mpr ((one_lt_div (mul_pos b.a_pos b.B_pos)).mp hR)
  have hm : b.rates.g ≤ b.m := by
    change b.g ≤ b.μ + b.ν + b.g
    linarith only [b.hμ,b.hν]
  have hX := b.shifted_pos hS hA hI hr
  obtain ⟨hneg, heq⟩ := b.rates.V_nonpos (b.reduction sys hI hr) hr hI hX hL hm b.m_pos hT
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

open Params
namespace Model

private theorem peak_S (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u)
    (hS : Function.Periodic S τ) (ht : 0 < τ)
    (hs : ∀ u, 0 ≤ S u) (ha : ∀ u, 0 ≤ A u) (hi : ∀ u, 0 ≤ I u) (v : ℝ) :
    b.X (S v) ≤ b.L := by
  obtain ⟨u,hu,du⟩ := peak hS ht (continuous_iff_continuousAt.mpr
    fun u => (sys u).dS.continuousAt)
  rw [(sys u).dS.deriv] at du
  have hforce : 0 ≤ b.force (A u) (I u) :=
    add_nonneg (mul_nonneg b.hp (ha u)) (mul_nonneg b.hq (hi u))
  have hR : R u ≤ 1-S u := by linarith only [(sys u).total,ha u,hi u]
  have hsu : S u ≤ (b.μ+b.g)/b.m := by
    apply (le_div_iff₀ b.m_pos).mpr
    unfold m
    linarith only [du, mul_le_mul_of_nonneg_left hR b.hg, mul_nonneg hforce (hs u)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left ((hu v).trans hsu) b.P_pos.le) le_rfl

private theorem growth_min (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u)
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
    add_pos_of_nonneg_of_pos (mul_nonneg b.hp (ha u).le) (mul_pos b.q_pos (hi u))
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
theorem positive_periodic_constant (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u) (hR : 1 < b.R₀)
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
private theorem zero_I (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u) (ht : 0 < τ)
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

private theorem disease_free (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u)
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
theorem periodic_constant (b : Model) {S A I R : ℝ → ℝ} {τ : ℝ} (sys : ∀ u, b.SolvesAt S A I R u) (hR : 1 < b.R₀)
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
    rcases b.hμ.eq_or_lt with hμ|hμ
    · have hg : 0 < b.g := by linarith only [b.hgm,hμ]
      have hdi : 0 < b.di := by linarith only [b.hB,hμ]
      have hR0 : R u = 0 := (mul_eq_zero.mp (by linarith only [hd,hμ] :
        b.g*R u = 0)).resolve_left hg.ne'
      have hminR : IsLocalMin R u := Filter.Eventually.of_forall
        (fun v => hR0.trans_le (hr v))
      have hdR := hminR.deriv_eq_zero
      rw [(sys u).dR.deriv,hR0,mul_zero,sub_zero] at hdR
      linarith only [hdR,mul_nonneg b.hda (ha u),mul_nonneg b.hν (hs u),mul_pos hdi (hip u)]
    exact (add_pos_of_pos_of_nonneg hμ (mul_nonneg b.hg (hr u))).ne' hd
  have hap (u : ℝ) : 0 < A u := by
    by_contra! hbad
    have hz := le_antisymm hbad (ha u)
    have hmin : IsLocalMin A u := Filter.Eventually.of_forall
      (fun v => hz.trans_le (ha v))
    have hd := hmin.deriv_eq_zero
    rw [(sys u).dA.deriv,hz] at hd
    simp only [force, mul_zero, zero_add, sub_zero] at hd
    exact (mul_pos (mul_pos b.q_pos (hip u)) (hsp u)).ne' hd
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
  hpq := by norm_num
  hB := by norm_num
  hgm := by norm_num
  higher := by norm_num
  high := by norm_num [max_def]
  slow := by norm_num [max_def]

theorem wideExample_threshold : 1 < wideExample.R₀ := by
  norm_num [Params.R₀, Params.P, Params.m, Params.a, Params.B, wideExample]
end SAIRS

noncomputable section
open Set Filter Topology
namespace LongTime

/-- A bounded trajectory with a bounded velocity on its forward tail. -/
structure Orbit {E : Type} [NormedAddCommGroup E] (x : ℝ → E) : Prop where
  bounded : ∃ K : Set E, IsCompact K ∧ ∀ᶠ t in atTop, x t ∈ K
  speed : ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s ≥ t₀, dist (x s) (x t) ≤ c * |s-t|

def omega {E : Type} [NormedAddCommGroup E] (x : ℝ → E) := {z | MapClusterPt z atTop x}

theorem closed_mem {E : Type} [NormedAddCommGroup E] {x : ℝ → E} {s : Set E} (hs : IsClosed s) (h : ∀ᶠ t in atTop, x t ∈ s)
    {z : E} (hz : z ∈ omega x) : z ∈ s := by
  obtain ⟨u,hu,hut⟩ := MapClusterPt.exists_seq_tendsto hz
  exact hs.mem_of_frequently_of_tendsto (hut.eventually h).frequently hu

namespace Orbit

theorem compact {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) : IsCompact (omega x) := by
  obtain ⟨K,hK,h⟩ := o.bounded
  exact hK.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hz => closed_mem hK.isClosed h hz)

theorem nonempty {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) : (omega x).Nonempty := by
  obtain ⟨K,hK,h⟩ := o.bounded
  obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt_of_frequently h.frequently
  exact ⟨p,hp⟩

theorem near {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {P : E → Prop} (h : ∀ z ∈ omega x, ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ t in atTop, P (x t) := by
  obtain ⟨K,hK,hx⟩ := o.bounded
  by_contra bad
  have freq : ∃ᶠ t in atTop, ¬ P (x t) := by simpa [Filter.Frequently] using bad
  have hfreq : ∃ᶠ t in atTop, x t ∈ K ∩ (interior {y | P y})ᶜ :=
    (freq.and_eventually hx).mono fun _ h' => ⟨h'.2, fun h'' => h'.1 (interior_subset h'')⟩
  obtain ⟨z,hz,hc⟩ := (hK.inter_right isOpen_interior.isClosed_compl).exists_mapClusterPt_of_frequently hfreq
  exact hz.2 (mem_interior_iff_mem_nhds.mpr (h z hc))

theorem converge {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {p : E} (h : ∀ z ∈ omega x, z = p) : Tendsto x atTop (𝓝 p) := by
  obtain ⟨K,hK,hx⟩ := o.bounded
  exact hK.tendsto_nhds_of_unique_mapClusterPt hx fun z _ hz => h z hz

/-- A scalar observable attains its maximum on the limit set only where its
time derivative vanishes. The same assertion for minima follows by negation. -/
theorem stationary {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {f d : E → ℝ} {p : E} (hp : p ∈ omega x)
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ContinuousAt d p)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t)
    (hm : ∀ z ∈ omega x, f z ≤ f p) : d p = 0 := by
  by_contra hn
  have ha := abs_pos.mpr hn
  let b := |d p|/2
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨c,hc0,t₀,hc1⟩ := o.speed
  obtain ⟨ε,hε,heps⟩ := Metric.eventually_nhds_iff.mp
    (hd.eventually (Metric.ball_mem_nhds (d p) hb))
  let δ := ε / (2*c)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : c*δ = ε/2 := by unfold δ; field_simp
  let a := b*δ/3
  have hapos : 0 < a := by unfold a; positivity
  have hub : ∀ᶠ s in atTop, f (x s) < f p + a :=
    o.near (P := fun z => f z < f p + a) fun z hz =>
      (hc z hz).eventually (gt_mem_nhds (by linarith [hm z hz]))
  obtain ⟨T,hT⟩ := eventually_atTop.1 (he.and (hub.and (eventually_ge_atTop t₀)))
  have hf : ∀ᶠ z in 𝓝 p, dist z p < ε/2 ∧ f p - a < f z :=
    Filter.Eventually.and (p := fun z => dist z p < ε/2) (Metric.ball_mem_nhds p (half_pos hε))
      ((hc p hp).eventually (lt_mem_nhds (by linarith)))
  obtain ⟨u,⟨hu,hfu⟩,htu⟩ := ((MapClusterPt.frequently hp hf).and_eventually
    (eventually_ge_atTop (T+δ))).exists
  have hnear (s : ℝ) (hl : u-δ ≤ s) (hr : s ≤ u+δ) :
      |d (x s) - d p| < b := by
    have hd1 := hc1 u (hT u (by linarith)).2.2 s (hT s (by linarith)).2.2
    have hd2 := mul_le_mul_of_nonneg_left (show |s-u| ≤ δ by rw [abs_le]; constructor <;> linarith) hc0.le
    rw [← Real.dist_eq]
    apply heps
    linarith only [hd1,hd2,hsmall,hu,dist_triangle (x s) (x u) p]
  have slope (l r : ℝ) (hl : u-δ ≤ l) (hr : r ≤ u+δ) (hlr : l < r) :
      |(f (x r) - f (x l))/(r-l) - d p| < b := by
    obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_slope (fun s => f (x s)) hlr
      (fun s hs => (hT s (by linarith [hs.1])).1.continuousAt.continuousWithinAt)
      (fun s hs => (hT s (by linarith [hs.1])).1.differentiableAt.differentiableWithinAt)
    rw [← hs', (hT s (by linarith [hs.1])).1.deriv]
    exact hnear s (by linarith [hs.1]) (by linarith [hs.2])
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have hh := (abs_lt.mp (slope (u-δ) u le_rfl (by linarith) (by linarith))).2
    have hb' : d p = -(2*b) := by unfold b; rw [abs_of_neg hneg]; ring
    have hh' := (div_lt_iff₀ (show 0 < u-(u-δ) by linarith)).mp
      (show (f (x u)-f (x (u-δ)))/(u-(u-δ)) < -b by linarith)
    have hu' := (hT (u-δ) (by linarith)).2.1
    unfold a at hu' hfu
    linarith only [hu',hfu,hh',mul_pos hb hδ]
  · have hh := (abs_lt.mp (slope u (u+δ) (by linarith) le_rfl (by linarith))).1
    have hb' : d p = 2*b := by unfold b; rw [abs_of_pos hpos]; ring
    have hh' := (lt_div_iff₀ (show 0 < u+δ-u by linarith)).mp
      (show b < (f (x (u+δ))-f (x u))/(u+δ-u) by linarith)
    have hu' := (hT (u+δ) (by linarith)).2.1
    unfold a at hu' hfu
    linarith only [hu',hfu,hh',mul_pos hb hδ]

theorem maximum {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {f d : E → ℝ}
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ∀ z ∈ omega x, ContinuousAt d z)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t) :
    ∃ p ∈ omega x, (∀ z ∈ omega x, f z ≤ f p) ∧ d p = 0 := by
  obtain ⟨p,hp,hm⟩ := o.compact.exists_isMaxOn o.nonempty
    (show ContinuousOn f (omega x) from fun z hz => (hc z hz).continuousWithinAt)
  exact ⟨p,hp,fun _ hz => hm hz,o.stationary hp hc (hd p hp) he (fun _ hz => hm hz)⟩

theorem minimum {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {f d : E → ℝ}
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ∀ z ∈ omega x, ContinuousAt d z)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t) :
    ∃ p ∈ omega x, (∀ z ∈ omega x, f p ≤ f z) ∧ d p = 0 := by
  obtain ⟨p,hp,hm,hdp⟩ := o.maximum (f := fun z => -f z) (d := fun z => -d z)
    (fun z hz => (hc z hz).neg) (fun z hz => (hd z hz).neg)
    (he.mono fun _ h => h.neg)
  exact ⟨p,hp,fun z hz => neg_le_neg_iff.mp (hm z hz),neg_eq_zero.mp hdp⟩

theorem lyapunov {E : Type} [NormedAddCommGroup E] {x : ℝ → E} (o : Orbit x) {f d : E → ℝ}
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ∀ z ∈ omega x, ContinuousAt d z)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t)
    (hs : ∀ᶠ t in atTop, d (x t) ≤ 0) : ∀ z ∈ omega x, d z = 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (he.and hs)
  have ha : AntitoneOn (fun s => f (x s)) (Ici T) :=
    antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun s h => (hT s h).1.continuousAt.continuousWithinAt)
      (fun s h => (hT s (interior_subset h)).1.differentiableAt.differentiableWithinAt)
      (fun s h => by
        rw [(hT s (interior_subset h)).1.deriv]
        exact (hT s (interior_subset h)).2)
  intro p hp
  apply o.stationary hp hc (hd p hp) he
  intro z hz
  by_contra! hlt
  obtain ⟨a,hpa,haz⟩ := exists_between hlt
  obtain ⟨t,ht,hTt⟩ := ((MapClusterPt.frequently hp
    ((hc p hp).eventually (gt_mem_nhds hpa))).and_eventually (eventually_ge_atTop T)).exists
  obtain ⟨s,hsa,hts⟩ := ((MapClusterPt.frequently hz
    ((hc z hz).eventually (lt_mem_nhds haz))).and_eventually (eventually_ge_atTop t)).exists
  exact (not_lt.mpr (ha hTt (hTt.trans hts) hts)) (lt_trans ht hsa)

theorem of_ode {E : Type} [NormedAddCommGroup E] {x : ℝ → E} [NormedSpace ℝ E] {K : Set E} {F : E → E} (hK : IsCompact K)
    (hc : Continuous F) (h : ∀ᶠ t in atTop, x t ∈ K)
    (he : ∀ᶠ t in atTop, HasDerivAt x (F (x t)) t) : Orbit x := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨T,hT⟩ := eventually_atTop.1 (he.and h)
  refine ⟨⟨K,hK,h⟩,max 1 C,lt_max_of_lt_left one_pos,T,?_⟩
  intro t ht s hs
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun t => F (x t))
    (fun u hu => (hT u hu).1.hasDerivWithinAt)
    (fun u hu => le_max_of_le_right (hC _ (hT u hu).2)) (convex_Ici T) ht hs
end Orbit

theorem barrier {f d : ℝ → ℝ} {T ε : ℝ}
    (hd : ∀ t ≥ T, HasDerivAt f (d t) t)
    (hh : ∀ t ≥ T, f t < ε → 0 < d t) : ∀ t ≥ T, min (f T) ε ≤ f t := by
  intro t ht
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht)
    (show ContinuousOn f (Icc T t) from fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
  by_contra! hbad
  have h1 := (hmin (right_mem_Icc.mpr ht)).trans_lt hbad
  have hTu : T < u := hu.1.lt_of_ne (by
    intro eq
    exact (h1.trans_le (min_le_left _ _)).ne (congrArg f eq.symm))
  have h2 := (hasDerivAt_iff_tendsto_slope.mp (hd u hu.1)).eventually
    (lt_mem_nhds (hh u hu.1 (h1.trans_le (min_le_right _ _))))
  have h3 : ∀ᶠ v in 𝓝[<] u, T < v := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hTu)
  have h4 : ∀ᶠ v in 𝓝[<] u, v < u := self_mem_nhdsWithin
  obtain ⟨v,hv,hl,hr⟩ := ((h2.filter_mono (nhdsLT_le_nhdsNE u)).and (h3.and h4)).exists
  rw [slope_def_field] at hv
  exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin (show v ∈ Icc T t from ⟨hl.le,hr.le.trans hu.2⟩)))
    (sub_nonpos.mpr hr.le))) hv
end LongTime
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS

abbrev State := ℝ × ℝ × ℝ
def rest (z : State) := 1 - (z.1 + z.2.1 + z.2.2)
def simplex := {z : State | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧ 0 ≤ rest z}

theorem simplex_compact : IsCompact simplex := by
  have hc : IsClosed simplex := by
    unfold simplex rest
    simp only [Set.ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop
  apply (isCompact_Icc (a := ((0,0,0) : State)) (b := ((1,1,1) : State))).of_isClosed_subset hc
  intro z hz
  obtain ⟨hs,ha,hi,hr⟩ := hz
  unfold rest at hr
  exact ⟨⟨hs,ha,hi⟩,show z.1 ≤ 1 by linarith,show z.2.1 ≤ 1 by linarith,
    show z.2.2 ≤ 1 by linarith⟩

namespace Params
def S₀ (b : Params) := (b.μ+b.g)/b.m
def Se (b : Params) := b.a*b.B/b.P
def D (b : Params) := b.a*b.B+b.g*(b.α+b.B)
def Ae (b : Params) := b.B*b.m*b.L/(b.P*b.D)
def Ie (b : Params) := b.α*b.m*b.L/(b.P*b.D)
def eqm (b : Params) : State := (b.Se,b.Ae,b.Ie)
def forceAt (b : Params) (z : State) := b.force z.2.1 z.2.2
def dS (b : Params) (z : State) := b.μ+b.g*rest z-(b.μ+b.ν+b.forceAt z)*z.1
def dA (b : Params) (z : State) := b.forceAt z*z.1-b.a*z.2.1
def dI (b : Params) (z : State) := b.α*z.2.1-b.B*z.2.2
def field (b : Params) (z : State) : State := (b.dS z,b.dA z,b.dI z)

theorem dS_reduce (b : Params) (z : State) :
    b.dS z = b.m*(b.S₀-z.1)-b.forceAt z*z.1-b.g*(z.2.1+z.2.2) := by
  have h : b.m*b.S₀ = b.μ+b.g := mul_div_cancel₀ _ b.m_pos.ne'
  rw [mul_sub,h]
  unfold dS m rest
  ring

theorem L_pos (b : Params) (h : 1 < b.R₀) : 0 < b.L :=
  sub_pos.mpr ((one_lt_div (mul_pos b.a_pos b.B_pos)).mp h)
theorem D_pos (b : Params) : 0 < b.D :=
  add_pos_of_pos_of_nonneg (mul_pos b.a_pos b.B_pos)
    (mul_nonneg b.hg (add_pos b.hα b.B_pos).le)
theorem Se_pos (b : Params) : 0 < b.Se := div_pos (mul_pos b.a_pos b.B_pos) b.P_pos
theorem Ae_pos (b : Params) (h : 1 < b.R₀) : 0 < b.Ae :=
  div_pos (mul_pos (mul_pos b.B_pos b.m_pos) (b.L_pos h)) (mul_pos b.P_pos b.D_pos)
theorem Ie_pos (b : Params) (h : 1 < b.R₀) : 0 < b.Ie :=
  div_pos (mul_pos (mul_pos b.hα b.m_pos) (b.L_pos h)) (mul_pos b.P_pos b.D_pos)

theorem force_pos (b : Params) {z : State} (ha : 0 < z.2.1) (hi : 0 < z.2.2) : 0 < b.forceAt z :=
  by
    rcases b.hpq with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg b.hq hi.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg b.hp ha.le) (mul_pos h hi)

@[fun_prop] theorem contForce (b : Params) : Continuous b.forceAt := by unfold forceAt force; fun_prop
@[fun_prop] theorem contS (b : Params) : Continuous b.dS := by unfold dS rest; fun_prop
@[fun_prop] theorem contA (b : Params) : Continuous b.dA := by unfold dA; fun_prop
@[fun_prop] theorem contI (b : Params) : Continuous b.dI := by unfold dI; fun_prop
@[fun_prop] theorem contField (b : Params) : Continuous b.field := by unfold field; fun_prop

/-- A global forward solution. Only right continuity is required at time zero. -/
structure Flow (b : Params) (y : ℝ → State) : Prop where
  phy : ∀ t ≥ 0, y t ∈ simplex
  init : 0 < (y 0).2.1 + (y 0).2.2
  seed : b.q = 0 → 0 < (y 0).2.1
  cont : ContinuousWithinAt y (Ici 0) 0
  ds : ∀ t > 0, HasDerivAt (fun s => (y s).1) (b.dS (y t)) t
  da : ∀ t > 0, HasDerivAt (fun s => (y s).2.1) (b.dA (y t)) t
  di : ∀ t > 0, HasDerivAt (fun s => (y s).2.2) (b.dI (y t)) t

theorem flow_of_solves (b : Params) {S A I R : ℝ → ℝ} (h : ∀ t > 0, b.SolvesAt S A I R t)
    (hc : ContinuousWithinAt (fun t => (S t,A t,I t)) (Ici 0) 0)
    (hs : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ S t + A t + I t ≤ 1)
    (h0 : 0 < A 0 + I 0) (seed : b.q = 0 → 0 < A 0) : b.Flow (fun t => (S t,A t,I t)) := by
  refine ⟨fun t ht => ?_,h0,seed,hc,fun t ht => ?_,fun t ht => (h t ht).dA, fun t ht => (h t ht).dI⟩
  · exact ⟨(hs t ht).1,(hs t ht).2.1,(hs t ht).2.2.1,sub_nonneg.mpr (hs t ht).2.2.2⟩
  · have hr : R t = rest (S t,A t,I t) := by
      simp only [rest]
      linarith only [(h t ht).total]
    exact (h t ht).dS.congr_deriv (by rw [hr]; rfl)

namespace Flow

theorem solves {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    b.SolvesAt (fun s => (y s).1) (fun s => (y s).2.1) (fun s => (y s).2.2)
      (fun s => rest (y s)) t := by
  refine ⟨by unfold rest; ring,w.ds t ht,w.da t ht,w.di t ht,?_⟩
  apply ((((w.ds t ht).add (w.da t ht)).add (w.di t ht)).const_sub 1).congr_deriv
  unfold dS dA dI a B rest
  ring

theorem deriv {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) : HasDerivAt y (b.field (y t)) t :=
  (w.ds t ht).prodMk ((w.da t ht).prodMk (w.di t ht))

theorem continuous {b : Params} {y : ℝ → State} (w : b.Flow y) : ContinuousOn y (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with h|h
  · exact h ▸ w.cont
  · exact (w.deriv h).continuousAt.continuousWithinAt

theorem orbit {b : Params} {y : ℝ → State} (w : b.Flow y) : Orbit y := Orbit.of_ode simplex_compact b.contField
  ((eventually_ge_atTop _).mono w.phy) ((eventually_gt_atTop _).mono fun _ ht => w.deriv ht)

theorem limit_mem {b : Params} {y : ℝ → State} (w : b.Flow y) {z : State} (hz : z ∈ omega y) : z ∈ simplex :=
  closed_mem simplex_compact.isClosed ((eventually_ge_atTop _).mono w.phy) hz

theorem live {b : Params} {y : ℝ → State} (w : b.Flow y) (t : ℝ) (ht : 0 ≤ t) : 0 < (y t).2.1 + (y t).2.2 := by
  let F := fun u => exp ((b.a+b.B)*u)*((y u).2.1+(y u).2.2)
  have hd (u : ℝ) (hu : 0 < u) :=
    (((hasDerivAt_id' u).const_mul (b.a+b.B)).exp).mul ((w.da u hu).add (w.di u hu))
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have hc := w.continuous
      unfold F
      fun_prop
    · rw [interior_Ici]
      exact fun u hu => (hd u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro u hu
      have h0 : 0 < u := hu
      obtain ⟨hs,ha,hi,_⟩ := w.phy u h0.le
      have hf : 0 ≤ b.forceAt (y u) :=
        add_nonneg (mul_nonneg b.hp ha) (mul_nonneg b.hq hi)
      unfold F
      refine le_of_le_of_eq ?_ (hd u h0).deriv.symm
      simp only [dA,dI,mul_one,Pi.add_apply]
      rw [mul_assoc, ← mul_add]
      apply mul_nonneg (exp_pos _).le
      linarith only [mul_nonneg hf hs,mul_nonneg b.a_pos.le hi,
        mul_nonneg b.B_pos.le ha,mul_nonneg b.hα.le ha]
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) w.init).trans_le
    (hm (self_mem_Ici) ht ht)) (exp_pos _).le
end Flow
end Params
end SAIRS
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params
/-- Preserve strict positivity by an integrating factor. -/
theorem stays_positive {f d : ℝ → ℝ} (c : ℝ) (hc : ContinuousOn f (Ici 0))
    (h0 : 0 < f 0) (hd : ∀ t > 0, HasDerivAt f (d t) t)
    (hb : ∀ t > 0, 0 ≤ c*f t + d t) (t : ℝ) (ht : 0 ≤ t) : 0 < f t := by
  let F := fun s => exp (c*s)*f s
  have he (u : ℝ) (hu : 0 < u) :=
    (((hasDerivAt_id' u).const_mul c).exp).mul (hd u hu)
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · unfold F
      fun_prop
    · rw [interior_Ici]
      exact fun u hu => (he u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro u hu
      unfold F
      refine le_of_le_of_eq ?_ (he u hu).deriv.symm
      simp only [mul_one, mul_assoc, ← mul_add]
      exact mul_nonneg (exp_pos _).le (hb u hu)
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) h0).trans_le
    (hm self_mem_Ici ht ht)) (exp_pos _).le

theorem Flow.positiveA {b : Params} {y : ℝ → State} (w : b.Flow y) (h : 0 < (y 0).2.1)
    (t : ℝ) (ht : 0 ≤ t) : 0 < (y t).2.1 := by
  refine stays_positive (f := fun s => (y s).2.1) (d := fun s => b.dA (y s)) b.a
    w.continuous.snd.fst h w.da ?_ t ht
  intro u hu
  obtain ⟨hs,ha,hi,_⟩ := w.phy u hu.le
  have hf : 0 ≤ b.forceAt (y u) :=
    add_nonneg (mul_nonneg b.hp ha) (mul_nonneg b.hq hi)
  unfold dA
  linarith only [mul_nonneg hf hs]

/-- At β_I = 0 use A exp(cS - dI). The choices c m = β_A and
d B = c γ make its logarithmic growth constant along A = 0. -/
theorem Flow.persistA {b : Params} {y : ℝ → State} (w : b.Flow y)
    (hr : 1 < b.R₀) (hq : b.q = 0) {z : State} (hz : z ∈ omega y) :
    0 < z.2.1 := by
  let c := b.p/b.m
  let d := c*b.g/b.B
  let V := fun x : State => x.2.1 * exp (c*x.1-d*x.2.2)
  let G := fun x : State => b.p*x.1-b.a+c*b.dS x-d*b.dI x
  let F := fun x => max (V x) (G x)
  have cv : Continuous V := by unfold V; fun_prop
  have cf : Continuous F := by unfold F G; fun_prop
  have he : (0,0,0) ∈ simplex := by norm_num [simplex,rest]
  obtain ⟨u,hu,hmin⟩ := simplex_compact.exists_isMinOn ⟨_,he⟩ cf.continuousOn
  have hε : 0 < F u := by
    rcases hu.2.1.eq_or_lt with ha|ha
    · have h0 : 0 < b.p*b.S₀-b.a := by
        have hl := b.L_pos hr
        change 0 < b.P*b.S₀-b.a*b.B at hl
        simp only [P,hq,mul_zero,add_zero] at hl
        apply pos_of_mul_pos_left _ b.B_pos.le
        linarith only [hl]
      have hd : b.dS u = b.m*(b.S₀-u.1)-b.g*u.2.2 := by
        rw [b.dS_reduce]
        simp [forceAt,force,← ha,hq]
      have hc : c*b.m = b.p := div_mul_cancel₀ _ b.m_pos.ne'
      have hd' : d*b.B = c*b.g := div_mul_cancel₀ _ b.B_pos.ne'
      apply lt_max_of_lt_right
      unfold G dI
      rw [hd,← ha]
      refine h0.trans_eq ?_
      linear_combination (u.1-b.S₀)*hc - u.2.2*hd'
    · exact lt_max_of_lt_left (mul_pos ha (exp_pos _))
  have ha (t : ℝ) (ht : 0 ≤ t) : 0 < V (y t) :=
    mul_pos (w.positiveA (w.seed hq) t ht) (exp_pos _)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => V (y s)) (V (y t)*G (y t)) t := by
    refine ((w.da t ht).mul (((w.ds t ht).const_mul c).sub
      ((w.di t ht).const_mul d)).exp).congr_deriv ?_
    simp only [Pi.sub_apply,V,G,dA,forceAt,force,hq]
    ring
  have hh := barrier (T := 1) (ε := F u) (f := fun t => V (y t))
    (d := fun t => V (y t)*G (y t)) (fun t ht => hd t (zero_lt_one.trans_le ht))
    (fun t ht h => mul_pos (ha t (zero_le_one.trans ht))
      ((ha t (zero_le_one.trans ht)).trans ((lt_max_iff.mp
        (h.trans_le (hmin (w.phy t (zero_le_one.trans ht))))).resolve_left (lt_irrefl _))))
  have hl : min (V (y 1)) (F u) ≤ V z := closed_mem
    (isClosed_le continuous_const cv) ((eventually_ge_atTop _).mono hh) hz
  exact pos_of_mul_pos_left ((lt_min (ha 1 zero_le_one) hε).trans_le hl) (exp_pos _).le

/- A barrier for positive β_I. Choose a positive weight θ so that both
linear coefficients of (A + θ I)' are positive at S₀. Multiplying by a
Gaussian in S makes them positive on the entire edge where A = I = 0. -/
theorem weights (b : Params) (hr : 1 < b.R₀) (hq : 0 < b.q) :
    ∃ θ > 0, 0 < b.p*b.S₀ + b.α*θ - b.a ∧ 0 < b.q*b.S₀ - b.B*θ := by
  have h0 : 0 < b.S₀ := div_pos (by linarith only [b.hgm] : 0 < b.μ+b.g) b.m_pos
  have h1 : (b.a-b.p*b.S₀)/b.α < b.q*b.S₀/b.B := by
    rw [div_lt_div_iff₀ b.hα b.B_pos]
    have hl := b.L_pos hr
    change 0 < (b.B*b.p+b.α*b.q)*b.S₀-b.a*b.B at hl
    linarith only [hl]
  obtain ⟨θ,hθ,h⟩ := exists_between (max_lt (div_pos (mul_pos hq h0) b.B_pos) h1)
  obtain ⟨hθ0,hθa⟩ := max_lt_iff.mp hθ
  exact ⟨θ,hθ0,by linarith only [(div_lt_iff₀ b.hα).mp hθa],
    by linarith only [(lt_div_iff₀ b.B_pos).mp h]⟩

private theorem square_bound {u v k c : ℝ} (hu : 0 < u) (hk : 0 < k)
    (hc : v^2/(4*u*k) < c) (s : ℝ) : 0 < u+v*s+c*k*s^2 := by
  have h := (div_lt_iff₀ (by positivity : 0 < 4*u*k)).mp hc
  rcases eq_or_ne s 0 with he|he
  · simpa [he] using hu
  apply pos_of_mul_pos_right _ (show 0 ≤ 4*u by positivity)
  linarith only [sq_nonneg (2*u+v*s),mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero he)]

def protect (b : Params) (θ c : ℝ) (z : State) :=
  (z.2.1+θ*z.2.2)*exp ((-c/2)*(z.1-b.S₀)^2)
def ca (b : Params) (θ c : ℝ) (z : State) :=
  b.p*z.1+b.α*θ-b.a-c*(z.1-b.S₀)*b.dS z
def ci (b : Params) (θ c : ℝ) (z : State) :=
  b.q*z.1-b.B*θ-c*θ*(z.1-b.S₀)*b.dS z
def changeP (b : Params) (θ c : ℝ) (z : State) :=
  (z.2.1*b.ca θ c z+z.2.2*b.ci θ c z)*exp ((-c/2)*(z.1-b.S₀)^2)

@[fun_prop] theorem contP (b : Params) (θ c : ℝ) : Continuous (b.protect θ c) := by
  unfold protect; fun_prop

theorem protect_pos (b : Params) {θ c : ℝ} (hθ : 0 < θ) {z : State} (hz : z ∈ simplex)
    (h : 0 < z.2.1+z.2.2) : 0 < b.protect θ c z := by
  apply mul_pos _ (exp_pos _)
  rcases hz.2.2.1.eq_or_lt with e|e
  · rw [← e] at h ⊢
    simpa using h
  · exact add_pos_of_nonneg_of_pos hz.2.1 (mul_pos hθ e)

theorem buffer (b : Params) (hr : 1 < b.R₀) (hq : 0 < b.q) :
    ∃ θ > 0, ∃ c ε : ℝ, 0 < ε ∧ ∀ z ∈ simplex,
      0 < z.2.1+z.2.2 → b.protect θ c z < ε → 0 < b.changeP θ c z := by
  obtain ⟨θ,hθ,ha,hi⟩ := b.weights hr hq
  obtain ⟨c,hc⟩ := exists_gt (max (b.p^2/(4*(b.p*b.S₀+b.α*θ-b.a)*b.m))
    (b.q^2/(4*(b.q*b.S₀-b.B*θ)*(θ*b.m))))
  obtain ⟨hca,hci⟩ := max_lt_iff.mp hc
  let F := fun z => max (b.protect θ c z) (min (b.ca θ c z) (b.ci θ c z))
  have hcF : Continuous F := by unfold F ca ci; fun_prop
  have he : (0,0,0) ∈ simplex := by norm_num [simplex,rest]
  obtain ⟨u,hu,hmin⟩ := simplex_compact.exists_isMinOn ⟨_,he⟩ hcF.continuousOn
  refine ⟨θ,hθ,c,F u,?_,?_⟩
  · by_cases h : 0 < u.2.1+u.2.2
    · exact lt_max_of_lt_left (b.protect_pos hθ hu h)
    obtain ⟨_,hua,hui,_⟩ := hu
    have h0 : u.2.1 = 0 := by linarith
    have h1 : u.2.2 = 0 := by linarith
    have hd : b.dS u = b.m*(b.S₀-u.1) := by
      rw [b.dS_reduce]; simp [forceAt, force,h0,h1]
    apply lt_max_of_lt_right
    apply lt_min
    · unfold ca
      rw [hd]
      linarith only [square_bound ha b.m_pos hca (u.1-b.S₀)]
    · unfold ci
      rw [hd]
      linarith only [square_bound hi (mul_pos hθ b.m_pos) hci (u.1-b.S₀)]
  · intro z hz hl hsmall
    have hlt : b.protect θ c z < F z := hsmall.trans_le (hmin hz)
    have hmin' : F u ≤ min (b.ca θ c z) (b.ci θ c z) := by
      have hh : b.protect θ c z < min (b.ca θ c z) (b.ci θ c z) :=
        (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)
      simpa only [F,max_eq_right hh.le] using (show F u ≤ F z from hmin hz)
    have hf : 0 < b.protect θ c z := b.protect_pos hθ hz hl
    have hp := (hf.trans hsmall).trans_le hmin'
    apply mul_pos _ (exp_pos _)
    rcases hz.2.1.eq_or_lt with h0|h0
    · rw [← h0] at hl ⊢
      simp only [zero_add,zero_mul] at hl ⊢
      exact mul_pos hl (hp.trans_le (min_le_right _ _))
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hp.trans_le (min_le_left _ _)))
        (mul_nonneg hz.2.2.1 (hp.le.trans (min_le_right _ _)))

namespace Flow

theorem protect_deriv {b : Params} {y : ℝ → State} (w : b.Flow y) (θ c t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => b.protect θ c (y s)) (b.changeP θ c (y t)) t := by
  refine (((w.da t ht).add ((w.di t ht).const_mul θ)).mul
    ((((w.ds t ht).sub_const b.S₀).pow 2).const_mul (-c/2)).exp).congr_deriv ?_
  simp only [Pi.add_apply,Pi.pow_apply,changeP,ca,ci,dA,dI,forceAt,force]
  ring

theorem persistent {b : Params} {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀) {z : State} (hz : z ∈ omega y) :
    0 < z.2.1+z.2.2 := by
  rcases b.hq.eq_or_lt with hq|hq
  · exact add_pos_of_pos_of_nonneg (w.persistA hr hq.symm hz) (w.limit_mem hz).2.2.1
  obtain ⟨θ,hθ,c,ε,hε,hh⟩ := b.buffer hr hq
  have h := barrier (T := 1) (ε := ε) (f := fun t => b.protect θ c (y t))
    (d := fun t => b.changeP θ c (y t))
    (fun t ht => w.protect_deriv θ c t (zero_lt_one.trans_le ht))
    (fun t ht => hh (y t) (w.phy t (by linarith)) (w.live t (by linarith)))
  have hl : min (b.protect θ c (y 1)) ε ≤ b.protect θ c z :=
    closed_mem (isClosed_le continuous_const (b.contP θ c))
      ((eventually_ge_atTop _).mono h) hz
  have hp := (lt_min (b.protect_pos hθ (w.phy 1 zero_le_one)
    (w.live 1 zero_le_one)) hε).trans_le hl
  obtain ⟨_,ha,hi,_⟩ := w.limit_mem hz
  by_contra! hn
  have h0 : z.2.1 = 0 := by linarith
  have h1 : z.2.2 = 0 := by linarith
  simp [protect,h0,h1] at hp
end Flow
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def inside (z : State) := 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2

theorem identify (b : Params) {z : State} (hs : z.1 = b.Se) (hd : b.dI z = 0) (hf : b.dS z = 0) :
    z = b.eqm := by
  have ha : b.α*z.2.1 = b.B*z.2.2 := sub_eq_zero.mp hd
  have h1 : b.α*b.forceAt z = b.P*z.2.2 := by
    unfold forceAt force P
    linear_combination b.p*ha
  rw [b.dS_reduce,hs] at hf
  have h2 : b.P*b.Se = b.a*b.B := mul_div_cancel₀ _ b.P_pos.ne'
  have h3 : b.P*b.S₀ - b.a*b.B = b.L := rfl
  have hi : z.2.2 = b.Ie := by
    apply (eq_div_iff (mul_pos b.P_pos b.D_pos).ne').mpr
    unfold D
    linear_combination -b.α*b.P*hf - b.P*b.Se*h1 -
      (b.α*b.m+b.P*z.2.2)*h2 + b.α*b.m*h3 - b.g*b.P*ha
  have hy : z.2.1 = b.Ae := by
    rw [hi] at ha
    apply mul_left_cancel₀ b.hα.ne'
    rw [ha]
    unfold Ie Ae
    ring
  exact Prod.ext hs (Prod.ext hy hi)

theorem eqm_stat (b : Params) : b.dS b.eqm = 0 ∧ b.dA b.eqm = 0 ∧ b.dI b.eqm = 0 := by
  have hP := b.P_pos
  have hD := b.D_pos
  have hh : b.forceAt b.eqm = b.m*b.L/b.D := by
    change b.p*b.Ae+b.q*b.Ie = _
    unfold Ae Ie
    field_simp
    unfold P
    ring
  rw [b.dS_reduce]
  unfold dA dI
  rw [hh]
  change b.m*(b.S₀-b.Se)-b.m*b.L/b.D*b.Se-b.g*(b.Ae+b.Ie) = 0 ∧
    b.m*b.L/b.D*b.Se-b.a*b.Ae = 0 ∧ b.α*b.Ae - b.B*b.Ie = 0
  unfold Ae Ie Se
  refine ⟨?_,?_,?_⟩
  · field_simp
    unfold L S₀ D
    ring
  · ring
  · ring

theorem equilibrium (b : Params) (hr : 1 < b.R₀) : b.eqm ∈ simplex ∧ inside b.eqm := by
  have hs := b.Se_pos
  have ha := b.Ae_pos hr
  have hi := b.Ie_pos hr
  have h : 0 ≤ rest b.eqm := by
    obtain ⟨h1,h2,h3⟩ := b.eqm_stat
    have hh : (b.g+b.μ)*rest b.eqm = b.da*b.Ae+b.di*b.Ie+b.ν*b.Se := by
      simp only [dS,dA,dI,a,B,rest,eqm] at h1 h2 h3 ⊢
      linear_combination h1+h2+h3
    apply nonneg_of_mul_nonneg_right _ b.hgm
    rw [hh]
    exact add_nonneg (add_nonneg (mul_nonneg b.hda ha.le) (mul_nonneg b.hdi hi.le))
      (mul_nonneg b.hν hs.le)
  exact ⟨⟨hs.le,ha.le,hi.le,h⟩,hs,ha,hi⟩

theorem endemic_unique (b : Params) {z : State} (hi : 0 < z.2.2) (h : b.field z = 0) :
    z = b.eqm := by
  have hs : b.dS z = 0 := congrArg Prod.fst h
  have ha : b.dA z = 0 := congrArg (fun v : State => v.2.1) h
  have hd : b.dI z = 0 := congrArg (fun v : State => v.2.2) h
  apply b.identify _ hd hs
  rw [Se,eq_div_iff b.P_pos.ne']
  apply mul_right_cancel₀ hi.ne'
  unfold dA forceAt force at ha
  unfold P
  unfold dI at hd
  linear_combination b.α*ha+(b.a-b.p*z.1)*hd

namespace Flow

theorem evtS {b : Params} {y : ℝ → State} (w : b.Flow y) : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).1) (b.dS (y t)) t :=
  (eventually_gt_atTop _).mono w.ds
theorem evtA {b : Params} {y : ℝ → State} (w : b.Flow y) : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).2.1) (b.dA (y t)) t :=
  (eventually_gt_atTop _).mono w.da
theorem evtI {b : Params} {y : ℝ → State} (w : b.Flow y) : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).2.2) (b.dI (y t)) t :=
  (eventually_gt_atTop _).mono w.di

theorem interior_limit {b : Params} {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀) : ∀ z ∈ omega y, inside z := by
  have hi : ∀ z ∈ omega y, 0 < z.2.2 := by
    obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := fun z => z.2.2) (d := b.dI)
      (fun _ _ => by fun_prop) (fun _ _ => b.contI.continuousAt) w.evtI
    have h : 0 < u.2.2 := by
      apply (w.limit_mem hu).2.2.1.lt_of_ne
      intro h
      have hl := w.persistent hr hu
      simp only [dI,← h,mul_zero,sub_zero,add_zero] at hd hl
      exact (mul_pos b.hα hl).ne' hd
    exact fun z hz => h.trans_le (hm z hz)
  have hs : ∀ z ∈ omega y, 0 < z.1 := by
    obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := fun z => z.1) (d := b.dS)
      (fun _ _ => by fun_prop) (fun _ _ => b.contS.continuousAt) w.evtS
    obtain ⟨hu0,_,_,hur⟩ := w.limit_mem hu
    have h : 0 < u.1 := by
      apply hu0.lt_of_ne
      intro h
      simp only [dS,← h,mul_zero,sub_zero] at hd
      rcases b.hμ.eq_or_lt with hμ|hμ
      · have hg : 0 < b.g := by linarith only [b.hgm,hμ]
        have hdi : 0 < b.di := by linarith only [b.hB,hμ]
        have hR : rest u = 0 := (mul_eq_zero.mp (by linarith only [hd,hμ] :
          b.g*rest u = 0)).resolve_left hg.ne'
        let dr := fun z : State => b.da*z.2.1+b.di*z.2.2+b.ν*z.1-(b.g+b.μ)*rest z
        have evt : ∀ᶠ t in atTop, HasDerivAt (fun s => rest (y s)) (dr (y t)) t :=
          (eventually_gt_atTop _).mono (fun _ ht => (w.solves ht).dR)
        obtain ⟨v,hv,hmin,hdv⟩ := w.orbit.minimum (f := rest) (d := dr)
          (fun _ _ => by unfold rest; fun_prop) (fun _ _ => by unfold dr rest; fun_prop) evt
        have hzero := le_antisymm ((hmin u hu).trans_eq hR) (w.limit_mem hv).2.2.2
        unfold dr at hdv
        rw [hzero,mul_zero,sub_zero] at hdv
        linarith only [hdv,mul_nonneg b.hda (w.limit_mem hv).2.1,
          mul_nonneg b.hν (w.limit_mem hv).1,mul_pos hdi (hi v hv)]
      exact (add_pos_of_pos_of_nonneg hμ (mul_nonneg b.hg hur)).ne' hd
    exact fun z hz => h.trans_le (hm z hz)
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := fun z => z.2.1) (d := b.dA)
    (fun _ _ => by fun_prop) (fun _ _ => b.contA.continuousAt) w.evtA
  have ha : 0 < u.2.1 := by
    apply (w.limit_mem hu).2.1.lt_of_ne
    intro h
    rcases b.hq.eq_or_lt with hq|hq
    · exact (w.persistA hr hq.symm hu).ne h
    have hf : 0 < b.forceAt u := add_pos_of_nonneg_of_pos
      (mul_nonneg b.hp (w.limit_mem hu).2.1) (mul_pos hq (hi u hu))
    unfold dA at hd
    rw [← h,mul_zero,sub_zero] at hd
    exact (mul_pos hf (hs u hu)).ne' hd
  exact fun z hz => ⟨hs z hz,ha.trans_le (hm z hz),hi z hz⟩

theorem evt_inside {b : Params} {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀) : ∀ᶠ t in atTop, inside (y t) := by
  apply w.orbit.near (P := inside)
  intro z hz
  obtain ⟨a,c,d⟩ := w.interior_limit hr z hz
  exact ((continuous_fst.continuousAt).eventually (lt_mem_nhds a)).and
    (((continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds c)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds d)))

theorem upper_limit {b : Params} {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀) : ∀ z ∈ omega y, b.X z.1 < b.L := by
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.maximum (f := fun z => z.1) (d := b.dS)
    (fun _ _ => by fun_prop) (fun _ _ => b.contS.continuousAt) w.evtS
  obtain ⟨hs,ha,hi⟩ := w.interior_limit hr u hu
  rw [b.dS_reduce] at hd
  have h : 0 < b.m*(b.S₀-u.1) := by
    linarith only [hd,mul_pos (b.force_pos ha hi) hs,
      mul_nonneg b.hg (add_pos ha hi).le]
  have h0 := sub_pos.mp (pos_of_mul_pos_right h b.m_pos.le)
  intro z hz
  have hv := mul_lt_mul_of_pos_left ((hm z hz).trans_lt h0) b.P_pos
  change b.P*z.1 - b.a*b.B < b.P*b.S₀ - b.a*b.B
  linarith only [hv]

theorem converge {b : Params} {y : ℝ → State} (w : b.Flow y) (h : ∀ z ∈ omega y, z.1 = b.Se ∧ b.dI z = 0) :
    Tendsto y atTop (𝓝 b.eqm) := by
  apply w.orbit.converge
  intro z hz
  apply b.identify (h z hz).1 (h z hz).2
  apply w.orbit.stationary (f := fun u => u.1) (d := b.dS) hz
    (fun _ _ => by fun_prop) b.contS.continuousAt w.evtS
  intro u hu
  exact ((h u hu).1.trans (h z hz).1.symm).le
end Flow
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS
namespace Params
def ratio (b : Params) (z : State) := b.growth z.2.1 z.2.2
def dr (b : Params) (z : State) := (b.α*b.dA z*z.2.2 - b.α*z.2.1*b.dI z)/z.2.2^2

theorem ratio_cont (b : Params) {z : State} (h : 0 < z.2.2) : ContinuousAt b.ratio z := by
  unfold ratio growth
  fun_prop (disch := positivity)
theorem dr_cont (b : Params) {z : State} (h : 0 < z.2.2) : ContinuousAt b.dr z := by
  unfold dr
  fun_prop (disch := positivity)

theorem ratio_min (b : Params) {z : State} (h : inside z) (hd : b.dr z = 0) :
    -min b.a b.B < b.ratio z := by
  obtain ⟨hs,ha,hi⟩ := h
  have h0 := (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero _ hi.ne')
  unfold dA dI at h0
  have hf := b.force_pos ha hi
  have hx : 0 < b.a*z.2.2 + b.α*z.2.1 - b.B*z.2.2 := by
    apply pos_of_mul_pos_right _ (mul_pos b.hα ha).le
    linarith only [h0,mul_pos (mul_pos (mul_pos b.hα hf) hs) hi]
  unfold ratio growth
  rcases le_total b.a b.B with hab|hab
  · rw [min_eq_left hab,lt_sub_iff_add_lt,lt_div_iff₀ hi]
    linarith only [hx]
  · rw [min_eq_right hab]
    linarith only [div_pos (mul_pos b.hα ha) hi]

namespace Flow

theorem evt_ratio {b : Params} {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) :
    ∀ᶠ t in atTop, HasDerivAt (fun s => b.ratio (y s)) (b.dr (y t)) t := by
  filter_upwards [w.evt_inside h,w.evtA,w.evtI] with t hi ha hd
  exact (((ha.const_mul b.α).div hd hi.2.2.ne').sub_const b.B)

theorem lower_ratio {b : Params} {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) : ∀ z ∈ omega y, -min b.a b.B < b.ratio z := by
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := b.ratio) (d := b.dr)
    (fun z hz => b.ratio_cont (w.interior_limit h z hz).2.2)
    (fun z hz => b.dr_cont (w.interior_limit h z hz).2.2) (w.evt_ratio h)
  exact fun z hz => (b.ratio_min (w.interior_limit h u hu) hd).trans_le (hm z hz)
end Flow
end Params

namespace Model
open Params

def good (b : Model) (z : State) := inside z ∧ -b.rates.n < b.ratio z ∧ b.rates.T (b.ratio z) < b.L

theorem limit_good (b : Model) {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) : ∀ z ∈ omega y, b.good z := by
  have hlow : ∀ z ∈ omega y, -b.rates.n < b.ratio z := w.lower_ratio h
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.maximum (f := b.ratio) (d := b.dr)
    (fun z hz => b.ratio_cont (w.interior_limit h z hz).2.2)
    (fun z hz => b.dr_cont (w.interior_limit h z hz).2.2) (w.evt_ratio h)
  have hu' := (w.interior_limit h u hu).2.2
  have he : b.rates.H (b.ratio u) * (b.X u.1 - b.rates.T (b.ratio u)) = 0 :=
    (b.growth_rhs (S := u.1) hu' (hlow u hu)).symm.trans hd
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (b.rates.H_pos (hlow u hu)).ne')
  obtain ⟨k,hk,hkl⟩ := exists_between (max_lt (b.L_pos h) (w.upper_limit h u hu))
  obtain ⟨hk0,hk1⟩ := max_lt_iff.mp hk
  intro z hz
  exact ⟨w.interior_limit h z hz,hlow z hz,
    (b.rates.T_compare (hlow z hz) (hm z hz) hk0 (heq.symm.trans_le hk1.le)).trans_lt hkl⟩

theorem evt_good (b : Model) {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) : ∀ᶠ t in atTop, b.good (y t) := by
  have e : ∀ᶠ t in atTop, -b.rates.n < b.ratio (y t) ∧ b.rates.T (b.ratio (y t)) < b.L := by
    apply w.orbit.near (P := fun z => -b.rates.n < b.ratio z ∧ b.rates.T (b.ratio z) < b.L)
    intro z hz
    obtain ⟨hi,hr,ht⟩ := b.limit_good w h z hz
    have hc := b.ratio_cont hi.2.2
    have hcT : ContinuousAt b.rates.T (b.ratio z) := by
      have hn := (b.rates.H_pos hr).ne'
      unfold Rates.T
      exact ContinuousAt.div (by unfold Rates.U; fun_prop) (by unfold Rates.H; fun_prop) hn
    exact (hc.eventually (lt_mem_nhds hr)).and (hc.eventually (hcT.eventually (gt_mem_nhds ht)))
  exact (w.evt_inside h).and e
end Model
end SAIRS
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS
namespace Rates

theorem energy_cont (p : Rates) {E : Type} [TopologicalSpace E] {z : E} {X r I : E → ℝ} (L m κ : ℝ)
    (cx : ContinuousAt X z) (cr : ContinuousAt r z) (ci : ContinuousAt I z)
    (hr : -p.n < r z) (hi : 0 < I z) (hx : 0 < X z + p.Q (r z)) :
    ContinuousAt (fun v => p.V L m κ (X v) (I v) (r v)) z ∧
    ContinuousAt (fun v => p.slope L m (X v) (r v)) z := by
  have cq : ContinuousAt (fun v => p.Q (r v)) z :=
    (p.Q_deriv hr).continuousAt.comp cr
  have cg : ContinuousAt (fun v => p.G (r v)) z :=
    (p.G_deriv hr).continuousAt.comp cr
  have ct : ContinuousAt (fun v => p.t (r v)) z := by
    exact ContinuousAt.div (by unfold U; fun_prop) (by unfold W; fun_prop) (p.W_pos hr).ne'
  have hq := p.Q_pos hr
  have hxp : 0 < 1 + X z/p.Q (r z) := by
    rw [← div_self hq.ne', ← add_div]
    exact div_pos (by linarith only [hx]) hq
  have ht := p.t_domain hr
  have hh := p.H_pos hr
  have hd := p.D_pos
  have ch : ContinuousAt (fun v => p.H (r v)) z := by unfold H; fun_prop
  have ca : ContinuousAt (fun v => p.A (r v)) z := by
    unfold A
    fun_prop (disch := positivity)
  constructor
  · unfold V
    fun_prop (disch := positivity)
  · unfold slope loss K
    fun_prop (disch := positivity)

end Rates

namespace Model
open Params

def value (b : Model) (z : State) := b.energy z.1 z.2.1 z.2.2
def diss (b : Model) (z : State) := b.rates.slope b.L b.m (b.X z.1) (b.ratio z)

theorem good_cont (b : Model) {z : State} (hg : b.good z) :
    ContinuousAt b.value z ∧ ContinuousAt b.diss z := by
  obtain ⟨⟨hs,ha,hi⟩,hr,_⟩ := hg
  exact b.rates.energy_cont (X := fun v : State => b.X v.1) (I := fun v => v.2.2)
    b.L b.m b.κ (by unfold X; fun_prop) (b.ratio_cont hi) (by fun_prop)
    hr hi (b.shifted_pos hs ha.le hi hr)

theorem good_deriv (b : Model) {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) (hg : b.good (y t)) :
    HasDerivAt (fun s => b.value (y s)) (b.diss (y t)) t := by
  obtain ⟨⟨hs,ha,hi⟩,hr,_⟩ := hg
  exact b.rates.V_deriv (b.reduction (w.solves ht) hi hr) hr hi (b.shifted_pos hs ha.le hi hr)

theorem good_sign (b : Model) (h : 1 < b.R₀) {z : State} (hg : b.good z) :
    b.diss z ≤ 0 ∧ (b.diss z = 0 → z.1 = b.Se ∧ b.dI z = 0) := by
  obtain ⟨⟨hs,ha,hi⟩,hr,hT⟩ := hg
  have hm : b.rates.g ≤ b.m := by
    change b.g ≤ b.μ + b.ν + b.g
    linarith only [b.hμ,b.hν]
  by_cases off : b.X z.1 ≠ 0 ∨ b.ratio z ≠ 0
  · have hn : b.diss z < 0 := b.rates.slope_neg hr (b.L_pos h) hm b.m_pos
      (b.shifted_pos hs ha.le hi hr) hT.le off
    exact ⟨hn.le,fun e => (hn.ne e).elim⟩
  push Not at off
  constructor
  · simp [diss,Rates.slope,loss,off.1,off.2,Rates.A,Rates.t,Rates.U]
  · intro _
    obtain ⟨hx,hg⟩ := off
    unfold X at hx
    unfold ratio growth at hg
    rw [sub_eq_zero, div_eq_iff hi.ne'] at hg
    exact ⟨(eq_div_iff b.P_pos.ne').mpr ((mul_comm _ _).trans (sub_eq_zero.mp hx)),
      sub_eq_zero.mpr hg⟩

/-- Every forward simplex solution with either infected compartment initially
nonzero tends to the endemic equilibrium under the Section 3 rate assumptions. -/
theorem attraction (b : Model) {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) : Tendsto y atTop (𝓝 b.eqm) := by
  have hl := b.limit_good w h
  have he := b.evt_good w h
  have hd := w.orbit.lyapunov (f := b.value) (d := b.diss)
    (fun z hz => (b.good_cont (hl z hz)).1)
    (fun z hz => (b.good_cont (hl z hz)).2)
    ((he.and (eventually_gt_atTop 0)).mono fun _ h' => b.good_deriv w h'.2 h'.1)
    (he.mono fun _ hg => (b.good_sign h hg).1)
  exact w.converge fun z hz => (b.good_sign h (hl z hz)).2 (hd z hz)

/-- The original four compartments, including the case R = 0. -/
theorem four_limits (b : Model) {S A I R : ℝ → ℝ} (h : 1 < b.R₀)
    (sys : ∀ t > 0, b.SolvesAt S A I R t)
    (hc : ContinuousWithinAt (fun t => (S t,A t,I t)) (Ici 0) 0)
    (hs : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ 0 ≤ R t ∧ S t+A t+I t+R t = 1)
    (h0 : 0 < A 0 + I 0) :
    Tendsto S atTop (𝓝 b.Se) ∧ Tendsto A atTop (𝓝 b.Ae) ∧
    Tendsto I atTop (𝓝 b.Ie) ∧ Tendsto R atTop (𝓝 (1-(b.Se+b.Ae+b.Ie))) := by
  have hmem : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ S t + A t + I t ≤ 1 := by
    intro t ht
    obtain ⟨hs',ha,hi,hr,htot⟩ := hs t ht
    exact ⟨hs',ha,hi,by linarith only [hr,htot]⟩
  have hl := b.attraction (b.flow_of_solves sys hc hmem h0 (fun e => (b.q_pos.ne' e).elim)) h
  refine ⟨hl.fst_nhds,hl.snd_nhds.fst_nhds,hl.snd_nhds.snd_nhds,?_⟩
  have hr : Tendsto (fun t => 1-(S t+A t+I t)) atTop (𝓝 (1-(b.Se+b.Ae+b.Ie))) :=
    tendsto_const_nhds.sub ((hl.fst_nhds.add hl.snd_nhds.fst_nhds).add hl.snd_nhds.snd_nhds)
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  linarith only [(sys t ht).total]
end Model
end SAIRS
end

noncomputable section
open Set Filter Topology LongTime Real Metric
namespace SAIRS

/-- Positivity of a continuously varying quadratic form is an open condition.
Reduce to a compact sphere before applying the tube lemma. -/
theorem positive_near (F : ℝ → State → ℝ)
    (hc : Continuous (fun x : ℝ × State => F x.1 x.2))
    (hh : ∀ (a r : ℝ) x, F a (r • x) = r^2 * F a x)
    (hp : ∀ x, x ≠ 0 → 0 < F 0 x) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ x, x ≠ 0 → 0 < F a x := by
  have hs : ({0} : Set ℝ) ×ˢ sphere (0 : State) 1 ⊆
      {x : ℝ × State | 0 < F x.1 x.2} := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change a = 0 at ha
    subst a
    exact hp x (fun h => by simp [h] at hx)
  obtain ⟨U,V,hu,_,hu0,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const hc) hs
  filter_upwards [hu.mem_nhds (hu0 (mem_singleton (0 : ℝ)))] with a ha
  intro x hx
  have hx1 : ‖x‖⁻¹ • x ∈ sphere (0 : State) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hf : 0 < F a (‖x‖⁻¹ • x) := h (show (a,‖x‖⁻¹ • x) ∈ U ×ˢ V from ⟨ha,hv hx1⟩)
  rw [hh] at hf
  exact pos_of_mul_pos_right hf (sq_nonneg _)

/-- Hurwitz data for the monic polynomial X³ + a X² + b X + c. -/
structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  gap : c < a*b

namespace Cubic

def V (p : Cubic) (t e : ℝ) (x : State) :=
  x.2.2^2 + 2*t*x.2.1*x.2.2 + (p.b+p.a*t-e)*x.2.1^2 +
  2*(p.c+p.a*e)*x.1*x.2.1 + 2*e*x.1*x.2.2 + (t*p.c+p.b*e)*x.1^2

def decay (p : Cubic) (t e β l r : ℝ) (x : State) :=
  (p.a-t)*x.2.2^2 + (p.b*t-p.c-p.a*e)*x.2.1^2 + e*p.c*x.1^2 -
  r*(x.2.2+l*x.2.1)*((t-β)*x.2.2 + (p.b+p.a*t-e-β*t)*x.2.1 +
    (p.c+p.a*e-β*e)*x.1)

theorem Vpos (p : Cubic) {t : ℝ} (ht : t < p.a) (ht' : p.c < t*p.b) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, x ≠ 0 → 0 < p.V t e x := by
  apply positive_near (p.V t) (by unfold V; fun_prop)
  · intro a r x
    simp only [V,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  intro x hx
  have ht0 := pos_of_mul_pos_left (p.hc.trans ht') p.hb.le
  have he : t*p.V t 0 x = t*(x.2.2+t*x.2.1)^2 +
      (t*t*(p.a-t)+(t*p.b-p.c))*x.2.1^2 + p.c*(x.2.1+t*x.1)^2 := by
    unfold V; ring
  apply pos_of_mul_pos_right _ ht0.le
  rw [he]
  have hmid := add_pos (mul_pos (mul_pos ht0 ht0) (sub_pos.mpr ht)) (sub_pos.mpr ht')
  have hc := p.hc
  by_cases hy : x.2.1 = 0
  · rw [hy]
    by_cases hz : x.2.2 = 0
    · have h0 : x.1 ≠ 0 := fun h => hx (Prod.ext h (Prod.ext hy hz))
      rw [zero_add]
      exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hc (sq_pos_of_ne_zero (mul_ne_zero ht0.ne' h0)))
    · simp only [mul_zero,add_zero]; positivity
  · positivity

theorem certificate (p : Cubic) (β l : ℝ) :
    ∃ t e : ℝ, (∀ x, x ≠ 0 → 0 < p.V t e x) ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x, 0 ≤ p.decay t e β l r x := by
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ p.hb).mpr p.gap)
  have hp := (div_lt_iff₀ p.hb).mp ht
  have hh : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hh' : (0 : ℝ) < (t*p.b-p.c)/p.a := div_pos (sub_pos.mpr hp) p.ha
  obtain ⟨e,he,h₁,h₂⟩ := (hh.and (((p.Vpos ht' hp).and (gt_mem_nhds hh')).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨t,e,h₁,?_⟩
  have hf : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x, x ≠ 0 → 0 < p.decay t e β l r x := by
    apply positive_near _ (by unfold decay; fun_prop)
    · intro a r x
      simp only [decay,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    intro x hx
    have h3 : 0 < p.b*t-p.c-p.a*e := by linarith only [(lt_div_iff₀ p.ha).mp h₂]
    have h4 := sub_pos.mpr ht'
    have hc := p.hc
    simp only [decay,zero_mul,sub_zero]
    by_cases h : x.1 = 0
    · by_cases h' : x.2.1 = 0
      · have h'' : x.2.2 ≠ 0 := fun h'' => hx (Prod.ext h (Prod.ext h' h''))
        positivity
      · positivity
    · positivity
  filter_upwards [hf] with r hr
  intro x
  rcases eq_or_ne x 0 with h|h
  · simp [decay,h]
  · exact (hr x h).le

theorem derivative (p : Cubic) {z v w : ℝ → ℝ} {t e β l r u : ℝ}
    (hz : HasDerivAt z (v u) u)
    (hv : HasDerivAt v (w u + r*(w u+l*v u)) u)
    (hw : HasDerivAt w (-p.a*w u-p.b*v u-p.c*z u-β*(r*(w u+l*v u))) u) :
    HasDerivAt (fun s => p.V t e (z s,v s,w s))
      (-2*p.decay t e β l r (z u,v u,w u)) u := by
  refine ((((((hw.pow 2).add (((hv.const_mul (2*t))).mul hw)).add
    ((hv.pow 2).const_mul (p.b+p.a*t-e))).add
    ((hz.const_mul (2*(p.c+p.a*e))).mul hv)).add
    ((hz.const_mul (2*e)).mul hw)).add
    ((hz.pow 2).const_mul (t*p.c+p.b*e))).congr_deriv ?_
  simp only [decay]
  ring
end Cubic
end SAIRS
end

noncomputable section
open Set Filter Topology LongTime Real Metric
namespace SAIRS.Params
def C (b : Params) := b.a+b.B+b.g
def ell (b : Params) := b.a+b.B-b.p*b.Se
def infectious (b : Params) := b.forceAt b.eqm
def beta (b : Params) := b.infectious+b.ell
def z (b : Params) (x : State) := x.2.2-b.Ie
def acc (b : Params) (x : State) := b.α*b.infectious*(x.1-b.Se)-b.ell*b.dI x
def coord (b : Params) (x : State) : State := (b.z x,b.dI x,b.acc x)
def varF (b : Params) (x : State) := (b.forceAt x-b.infectious)/b.infectious

theorem ellB (b : Params) : b.B ≤ b.ell := by
  have h : b.p*b.Se ≤ b.a := by
    unfold Se
    rw [← mul_div_assoc,div_le_iff₀ b.P_pos]
    unfold P
    linarith only [mul_nonneg b.a_pos.le (mul_nonneg b.hα.le b.hq)]
  unfold ell
  linarith
theorem ell_pos (b : Params) : 0 < b.ell := b.B_pos.trans_le b.ellB
theorem C_pos (b : Params) : 0 < b.C := add_pos_of_pos_of_nonneg (add_pos b.a_pos b.B_pos) b.hg
theorem infectious_pos (b : Params) (hr : 1 < b.R₀) : 0 < b.infectious :=
  b.force_pos (z := b.eqm) (b.Ae_pos hr) (b.Ie_pos hr)
theorem rate_gap (b : Params) : b.D < (b.m+b.ell)*b.C := by
  have h₁ : b.B+b.g ≤ b.m+b.ell := by unfold m; linarith [b.hμ,b.hν,b.ellB]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right h₁ b.C_pos.le)
  have h₂ : 0 ≤ b.a-b.α+b.B+b.g := by unfold a; linarith [b.hda,b.hμ,b.B_pos,b.hg]
  unfold D C
  linarith only [sq_pos_of_pos b.B_pos,mul_nonneg b.hg h₂]

def cubic (b : Params) (hr : 1 < b.R₀) : Cubic where
  a := b.m+b.beta
  b := b.m*b.ell+b.infectious*b.C
  c := b.infectious*b.D
  ha := add_pos b.m_pos (add_pos (b.infectious_pos hr) b.ell_pos)
  hb := add_pos (mul_pos b.m_pos b.ell_pos) (mul_pos (b.infectious_pos hr) b.C_pos)
  hc := mul_pos (b.infectious_pos hr) b.D_pos
  gap := by
    have hl := b.infectious_pos hr
    have hm := b.m_pos
    have he := b.ell_pos
    have hc := b.C_pos
    unfold beta
    linarith only [mul_lt_mul_of_pos_left b.rate_gap hl,
      mul_pos (add_pos hm (add_pos hl he)) (mul_pos hm he),
      mul_pos (sq_pos_of_pos hl) hc]

theorem velocity (b : Params) (x : State) :
    b.α*b.dA x-b.B*b.dI x =
    b.α*b.forceAt x*(x.1-b.Se)-b.ell*b.dI x := by
  have hh : b.P*b.Se = b.a*b.B := mul_div_cancel₀ _ b.P_pos.ne'
  unfold P at hh
  unfold dA dI ell forceAt force
  linear_combination x.2.2 * hh

theorem feedback (b : Params) (x : State) :
    -b.α*b.dS x-(b.α*b.dA x-b.B*b.dI x) =
    b.m*b.α*(x.1-b.Se)+b.D*b.z x+b.C*b.dI x := by
  have h (u : State) : -b.α*b.dS u-(b.α*b.dA u-b.B*b.dI u) =
      b.m*b.α*(u.1-b.S₀)+b.D*u.2.2+b.C*b.dI u := by
    rw [b.dS_reduce]
    unfold dA dI D C
    ring
  have he := h b.eqm
  obtain ⟨hs,ha,hi⟩ := b.eqm_stat
  rw [hs,ha,hi] at he
  change -b.α*0-(b.α*0-b.B*0) = b.m*b.α*(b.Se-b.S₀)+b.D*b.Ie+b.C*0 at he
  rw [h]
  unfold z
  linear_combination -he

theorem v_formula (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.α*b.dA x-b.B*b.dI x =
      b.acc x+b.varF x*(b.acc x+b.ell*b.dI x) := by
  rw [b.velocity]
  unfold acc varF
  have hp := b.infectious_pos hr
  field_simp
  ring

theorem acc_formula (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.α*b.infectious*b.dS x-b.ell*(b.α*b.dA x-b.B*b.dI x) =
      -(b.cubic hr).a*b.acc x-(b.cubic hr).b*b.dI x-(b.cubic hr).c*b.z x-
        b.beta*(b.varF x*(b.acc x+b.ell*b.dI x)) := by
  have hf := b.feedback x
  have hv := b.v_formula hr x
  simp only [cubic,beta,acc] at hv ⊢
  linear_combination -b.infectious * hf - (b.infectious+b.ell)*hv

theorem coord_eq (b : Params) (hr : 1 < b.R₀) (x : State) : b.coord x = 0 ↔ x = b.eqm := by
  constructor
  · intro hx
    have hi : x.2.2 = b.Ie := sub_eq_zero.mp (congrArg Prod.fst hx)
    have hv : b.dI x = 0 := congrArg (fun y : State => y.2.1) hx
    have hw : b.acc x = 0 := congrArg (fun y : State => y.2.2) hx
    unfold acc at hw
    rw [hv,mul_zero,sub_zero] at hw
    have hs : x.1 = b.Se := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left
      (mul_pos b.hα (b.infectious_pos hr)).ne')
    have ha : x.2.1 = b.Ae := by
      apply mul_left_cancel₀ b.hα.ne'
      have h : b.α*b.Ae-b.B*b.Ie = 0 := b.eqm_stat.2.2
      unfold dI at hv
      rw [hi] at hv
      linarith only [hv,h]
    exact Prod.ext hs (Prod.ext ha hi)
  · rintro rfl
    simp only [coord,z,acc,b.eqm_stat.2.2]
    change (b.Ie-b.Ie, (0 : ℝ),b.α*b.infectious*(b.Se-b.Se)-b.ell*0) = 0
    simp

theorem local_deriv (b : Params) {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀)
    (t e : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s => (b.cubic hr).V t e (b.coord (y s)))
      (-2*(b.cubic hr).decay t e b.beta b.ell (b.varF (y u)) (b.coord (y u))) u := by
  have hv := ((w.da u hu).const_mul b.α).sub ((w.di u hu).const_mul b.B)
  exact (b.cubic hr).derivative (z := fun s => b.z (y s))
    (v := fun s => b.dI (y s)) (w := fun s => b.acc (y s))
    ((w.di u hu).sub_const b.Ie) (hv.congr_deriv (b.v_formula hr _))
    (((((w.ds u hu).sub_const b.Se).const_mul (b.α*b.infectious)).sub
      (hv.const_mul b.ell)).congr_deriv (b.acc_formula hr _))

end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real Metric
namespace SAIRS.Params

/-- Lyapunov stability relative to forward simplex solutions, in the max norm
on the three independent coordinates. R is recovered by conservation. -/
def Stable (b : Params) := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ y, b.Flow y → dist (y 0) b.eqm < δ → ∀ t ≥ 0, dist (y t) b.eqm < ε

def GAS (b : Params) := b.Stable ∧ ∀ y, b.Flow y → Tendsto y atTop (𝓝 b.eqm)

theorem stable_by (b : Params) {V : State → ℝ} (hc : Continuous V) (he : V b.eqm = 0)
    (hp : ∀ x, x ≠ b.eqm → 0 < V x)
    (hd : ∀ᶠ x in 𝓝 b.eqm, ∀ y, b.Flow y → ∀ u > 0, y u = x →
      ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun s => V (y s)) d u) : b.Stable := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hd
  intro ε hε
  let ρ := min ε r / 2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρr : ρ < r := (half_lt_self (lt_min hε hr)).trans_le (min_le_right _ _)
  have hρε : ρ < ε := (half_lt_self (lt_min hε hr)).trans_le (min_le_left _ _)
  obtain ⟨p,hp',hmin⟩ := (isCompact_sphere b.eqm ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le) hc.continuousOn
  have hpos : V b.eqm < V p := by
    rw [he]
    exact hp p (dist_pos.mp (hρ.trans_eq (mem_sphere.mp hp').symm))
  obtain ⟨δ,hδ,ha⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hpos))
  refine ⟨min ρ δ,lt_min hρ hδ,?_⟩
  intro y w hstart t ht
  obtain ⟨hstart',hs⟩ := lt_min_iff.mp hstart
  by_contra! hbad
  let f := fun u => dist (y u) b.eqm
  have hf : ContinuousOn f (Icc 0 t) := by
    have hcy : ContinuousOn y (Icc 0 t) := w.continuous.mono Icc_subset_Ici_self
    unfold f
    fun_prop
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc ht hf
    (show ρ ∈ Icc (f 0) (f t) from ⟨hstart'.le,hρε.le.trans hbad⟩)
  let K := Icc 0 t ∩ f ⁻¹' {ρ}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := hk.exists_isMinOn (show K.Nonempty from ⟨v,hv,hv'⟩) continuous_id.continuousOn
  have huρ : f u = ρ := hu.2
  have hsmall : ∀ s ∈ Ioo 0 u, f s < ρ := by
    intro s hsu
    by_contra! hbig
    have hst := hsu.2.le.trans hu.1.2
    obtain ⟨v',hv'',hv₁⟩ := intermediate_value_Icc hsu.1.le
      (hf.mono (Icc_subset_Icc le_rfl hst))
      (show ρ ∈ Icc (f 0) (f s) from ⟨hstart'.le,hbig⟩)
    have hle : u ≤ v' := hu' (show v' ∈ K from ⟨⟨hv''.1,hv''.2.trans hst⟩,hv₁⟩)
    exact (not_le.mpr hsu.2) (hle.trans hv''.2)
  have hdiff : ∀ s ∈ interior (Icc 0 u), ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt (fun q => V (y q)) d s := by
    rw [interior_Icc]
    exact fun s hsu => h ((hsmall s hsu).trans hρr) y w s hsu.1 rfl
  have hdec : AntitoneOn (fun s => V (y s)) (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
    · exact hc.comp_continuousOn (w.continuous.mono Icc_subset_Ici_self)
    · intro s hs'
      obtain ⟨d,_,hd'⟩ := hdiff s hs'
      exact hd'.differentiableAt.differentiableWithinAt
    · intro s hs'
      obtain ⟨d,hd',hder⟩ := hdiff s hs'
      exact hder.deriv.trans_le hd'
  have hu0 := hu.1.1
  have hle : V (y u) ≤ V (y 0) := hdec (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  have hl : V p ≤ V (y u) := hmin (mem_sphere.mpr huρ)
  exact (not_lt.mpr (hl.trans hle)) (ha hs)

/-- The local stability part of the conjecture, for the entire basic range of
parameters. No assumptions on the relative sizes of β_A, β_I and γ. -/
theorem stability (b : Params) (hr : 1 < b.R₀) : b.Stable := by
  obtain ⟨t,e,hpos,hn⟩ := (b.cubic hr).certificate b.beta b.ell
  let V := fun x => (b.cubic hr).V t e (b.coord x)
  have hc : Continuous V := by unfold V Cubic.V coord z acc; fun_prop
  have he : V b.eqm = 0 := by
    unfold V
    rw [(b.coord_eq hr b.eqm).mpr rfl]
    simp [Cubic.V]
  apply b.stable_by hc he (fun x hx => hpos _ (mt (b.coord_eq hr x).mp hx))
  have hv : Continuous b.varF := by unfold varF; fun_prop
  have h0 : b.varF b.eqm = 0 := by simp [varF,infectious]
  have ht : Tendsto b.varF (𝓝 b.eqm) (𝓝 0) := h0 ▸ hv.continuousAt.tendsto
  filter_upwards [ht.eventually hn] with x hx
  rintro y w u hu rfl
  exact ⟨_,mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2 : ℝ) ≤ 0) (hx _),
    b.local_deriv w hr t e hu⟩
end SAIRS.Params

namespace SAIRS.Model
/-- Global asymptotic stability relative to forward simplex solutions in
the Section 3 sector. -/
theorem global_stability (b : Model) (h : 1 < b.R₀) : b.GAS :=
  ⟨b.stability h, fun _ w => b.attraction w h⟩
end SAIRS.Model
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def j (b : Params) := b.C-b.m
def d (b : Params) := b.D-b.m*b.j
def U (b : Params) (x : State) := -b.α*(x.1-b.Se)-b.dI x
def dv (b : Params) (x : State) := b.α*b.dA x-b.B*b.dI x
def dU (b : Params) (x : State) := -b.m*b.U x + b.D*b.z x + b.j*b.dI x
def df (b : Params) (x : State) := b.p*b.dA x+b.q*b.dI x

@[fun_prop] theorem contZ (b : Params) : Continuous b.z := by unfold z; fun_prop
@[fun_prop] theorem contU (b : Params) : Continuous b.U := by unfold U; fun_prop
@[fun_prop] theorem contV' (b : Params) : Continuous b.dv := by unfold dv; fun_prop
@[fun_prop] theorem contU' (b : Params) : Continuous b.dU := by unfold dU; fun_prop
@[fun_prop] theorem contF' (b : Params) : Continuous b.df := by unfold df; fun_prop

theorem dv_eq (b : Params) (x : State) :
    b.dv x = -b.forceAt x*(b.U x + b.dI x)-b.ell*b.dI x := by
  unfold dv U
  rw [b.velocity]
  ring

theorem dU_eq (b : Params) (x : State) : -b.α*b.dS x-b.dv x = b.dU x := by
  unfold dv dU U j
  rw [b.feedback]
  ring

namespace Flow

theorem Dz {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b.z (y s)) (b.dI (y t)) t := (w.di t ht).sub_const b.Ie

theorem Dv {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b.dI (y s)) (b.dv (y t)) t :=
  ((w.da t ht).const_mul b.α).sub ((w.di t ht).const_mul b.B)

theorem DU {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b.U (y s)) (b.dU (y t)) t :=
  ((((w.ds t ht).sub_const b.Se).const_mul (-b.α)).sub (w.Dv ht)).congr_deriv (b.dU_eq _)

theorem Df {b : Params} {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b.forceAt (y s)) (b.df (y t)) t :=
  ((w.da t ht).const_mul b.p).add ((w.di t ht).const_mul b.q)

theorem from_velocity {b : Params} {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) (hv : ∀ x ∈ omega y, b.dI x = 0) :
    Tendsto y atTop (𝓝 b.eqm) := by
  apply w.converge
  intro x hx
  have hd : b.dv x = 0 := w.orbit.stationary (f := b.dI) (d := b.dv) hx
    (fun _ _ => b.contI.continuousAt) b.contV'.continuousAt
    ((eventually_gt_atTop 0).mono fun _ ht => w.Dv ht)
    (fun u hu => ((hv u hu).trans (hv x hx).symm).le)
  have hi := w.interior_limit h x hx
  have hf := mul_pos b.hα (b.force_pos hi.2.1 hi.2.2)
  unfold dv at hd
  rw [b.velocity,hv x hx,mul_zero,sub_zero] at hd
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hf.ne'),hv x hx⟩

theorem energy_test {b : Params} {y : ℝ → State} (w : b.Flow y) (h : 1 < b.R₀) (V D : State → ℝ)
    (hc : ∀ x, inside x → ContinuousAt V x ∧ ContinuousAt D x)
    (hd : ∀ t > 0, inside (y t) → HasDerivAt (fun s => V (y s)) (D (y t)) t)
    (hs : ∀ x, inside x → D x ≤ 0 ∧ (D x = 0 → b.dI x = 0)) :
    Tendsto y atTop (𝓝 b.eqm) := by
  have hl := w.interior_limit h
  have he := w.evt_inside h
  have hzero := w.orbit.lyapunov (f := V) (d := D)
    (fun x hx => (hc x (hl x hx)).1) (fun x hx => (hc x (hl x hx)).2)
    (((eventually_gt_atTop 0).and he).mono fun t ht => hd t ht.1 ht.2)
    (he.mono fun _ hx => (hs _ hx).1)
  exact w.from_velocity h fun x hx => (hs x (hl x hx)).2 (hzero x hx)
end Flow
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def Y (b : Params) (x : State) := b.U x-b.D/b.m*b.z x
def B₅ (b : Params) := 2*b.m^2-b.d
def V₅ (b : Params) (x : State) :=
  (b.dI x)^2/b.forceAt x + (b.D/b.m)*b.z x^2 + (b.m/b.B₅)*b.Y x^2

def loss₅ (b : Params) (x : State) :=
  (1-b.m^2/b.B₅)*b.dI x^2 + b.m^2/b.B₅*(b.Y x+b.dI x)^2 +
  (b.ell+b.df x/(2*b.forceAt x))*b.dI x^2/b.forceAt x

theorem B₅_bound (b : Params) (h : b.D ≤ b.m*b.C) : b.m^2 ≤ b.B₅ := by
  unfold B₅ d j
  linarith only [h]

theorem df_bound (b : Params) (ha : b.p*b.a ≤ b.P) {x : State} (hi : inside x) :
    0 ≤ b.df x+b.B*b.forceAt x := by
  have hf := b.force_pos hi.2.1 hi.2.2
  have hh := mul_nonneg (sub_nonneg.mpr ha) hi.2.1.le
  have hh' := mul_nonneg b.hp (mul_pos hf hi.1).le
  unfold df dA dI forceAt force
  unfold P at hh
  unfold forceAt force at hh'
  linarith only [hh,hh']

theorem sign₅ (b : Params) (ha : b.p*b.a ≤ b.P) (hm : b.D ≤ b.m*b.C) (x : State) (hi : inside x) :
    -2*b.loss₅ x ≤ 0 ∧ (-2*b.loss₅ x = 0 → b.dI x = 0) := by
  have hf := b.force_pos hi.2.1 hi.2.2
  have hb := b.B₅_bound hm
  have hm' := sq_pos_of_pos b.m_pos
  have hb' := hm'.trans_le hb
  have hh : 0 < b.ell+b.df x/(2*b.forceAt x) := by
    rw [add_comm,← neg_lt_iff_pos_add,lt_div_iff₀ (by positivity)]
    linarith only [b.df_bound ha hi,mul_le_mul_of_nonneg_right b.ellB hf.le,mul_pos b.B_pos hf]
  have h1 := sub_nonneg.mpr ((div_le_one hb').mpr hb)
  have h2 := div_pos hm' hb'
  unfold loss₅
  have h3 := add_nonneg (mul_nonneg h1 (sq_nonneg (b.dI x)))
    (mul_nonneg h2.le (sq_nonneg (b.Y x + b.dI x)))
  constructor
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg h3 (by positivity))
  · intro he
    by_contra hn
    have ht := div_pos (mul_pos hh (sq_pos_of_ne_zero hn)) hf
    exact (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
      (add_pos_of_nonneg_of_pos h3 ht)).ne he

private theorem five_balance (m D B d Y z v f fp l : ℝ)
    (hm : 0 < m) (hB : 0 < B) (hf : 0 < f) (hd : d = 2*m^2-B) :
    (2*v*(-f*(Y+D/m*z+v)-l*v)*f-v^2*fp)/f^2 +
    D/m*(2*z*v)+m/B*(2*Y*(-m*Y-d/m*v)) =
    -2*((1-m^2/B)*v^2+m^2/B*(Y+v)^2+(l+fp/(2*f))*v^2/f) := by
  rw [hd]
  field_simp
  ring

theorem deriv₅ (b : Params) (hm : b.D ≤ b.m*b.C) {y : ℝ → State} (w : b.Flow y)
    (t : ℝ) (ht : 0 < t) (hi : inside (y t)) :
    HasDerivAt (fun s => b.V₅ (y s)) (-2*b.loss₅ (y t)) t := by
  have hf := b.force_pos hi.2.1 hi.2.2
  have hd : HasDerivAt (fun s => b.Y (y s))
      (-b.m*b.Y (y t)-b.d/b.m*b.dI (y t)) t := by
    refine ((w.DU ht).sub ((w.Dz ht).const_mul (b.D/b.m))).congr_deriv ?_
    unfold Y dU d
    have hp := b.m_pos
    field_simp
    ring
  refine (((((w.Dv ht).pow 2).div (w.Df ht) hf.ne').add
    (((w.Dz ht).pow 2).const_mul (b.D/b.m))).add
    ((hd.pow 2).const_mul (b.m/b.B₅))).congr_deriv ?_
  have hv : b.dv (y t) =
      -b.forceAt (y t)*(b.Y (y t)+b.D/b.m*b.z (y t)+b.dI (y t))-b.ell*b.dI (y t) := by
    rw [b.dv_eq]
    unfold Y
    ring
  simp only [hv,Nat.cast_ofNat, Nat.reduceSub,pow_one,Pi.pow_apply]
  apply five_balance _ _ _ _ _ _ _ _ _ _ b.m_pos
    ((sq_pos_of_pos b.m_pos).trans_le (b.B₅_bound hm)) hf
  unfold B₅
  ring

theorem section_five (b : Params) (hr : 1 < b.R₀) (ha : b.p*b.a ≤ b.P) (hm : b.D ≤ b.m*b.C) :
    b.GAS := by
  refine ⟨b.stability hr,fun y w => w.energy_test hr b.V₅ (fun x => -2*b.loss₅ x)
    ?_ (b.deriv₅ hm w) (b.sign₅ ha hm)⟩
  intro x h
  have hf := b.force_pos h.2.1 h.2.2
  have hb := (sq_pos_of_pos b.m_pos).trans_le (b.B₅_bound hm)
  have hm' := b.m_pos
  unfold V₅ loss₅ Y
  constructor <;> fun_prop (disch := positivity)
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def Storage (b : Params) (h : ℝ) := ∃ Q L : State → ℝ, Continuous Q ∧ Continuous L ∧
  (∀ x, 0 ≤ L x ∧ (L x = 0 → b.dI x = 0)) ∧
  ∀ y, b.Flow y → ∀ t > 0, HasDerivAt (fun s => Q (y s))
    (2*((b.U (y t)+b.dI (y t))*(b.dI (y t)+h*b.z (y t))-L (y t))) t

def residue (b : Params) (x : State) := b.U x-b.j*b.z x

theorem Dres (b : Params) {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => b.residue (y s)) (-b.m*b.residue (y t) + b.d*b.z (y t)) t := by
  refine ((w.DU ht).sub ((w.Dz ht).const_mul b.j)).congr_deriv ?_
  unfold residue dU d
  ring

theorem storage_zero (b : Params) (h : ℝ) (hh : 0 < h) (hd : b.d = 0) : b.Storage h := by
  have hm := b.m_pos
  have hj : 0 < b.j := by
    unfold d at hd
    apply pos_of_mul_pos_right _ hm.le
    linarith only [hd,b.D_pos]
  let c := (h+b.m)/(2*b.j*h)
  let k := b.j*h*c^2/b.m
  let Q := fun x => (b.j+h)*b.z x^2+2*b.z x*b.residue x+k*b.residue x^2
  let L := fun x => b.dI x^2+b.j*h*(b.z x+c*b.residue x)^2
  refine ⟨Q,L,by unfold Q residue; fun_prop,by unfold L residue; fun_prop,?_,?_⟩
  · intro x
    unfold L
    refine ⟨by positivity,fun he => ?_⟩
    by_contra hn
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn)
      (mul_nonneg (mul_pos hj hh).le (sq_nonneg _))).ne' he
  · intro y w t ht
    have hr := b.Dres w ht
    rw [hd,zero_mul,add_zero] at hr
    refine (((((w.Dz ht).pow 2).const_mul (b.j+h)).add
      (((w.Dz ht).const_mul 2).mul hr)).add ((hr.pow 2).const_mul k)).congr_deriv ?_
    have he : b.U (y t) = b.residue (y t)+b.j*b.z (y t) := by unfold residue; ring
    simp only [L,he]
    have h1 : k*b.m = b.j*h*c^2 := div_mul_cancel₀ _ hm.ne'
    have h2 : c*(2*b.j*h) = h+b.m := div_mul_cancel₀ _ (by positivity)
    linear_combination (-2*b.residue (y t)^2)*h1 +
      (2*b.residue (y t)*b.z (y t))*h2

private theorem storage_identity (C D m h z v u x q a : ℝ)
    (e₁ : u+v = a+C*q+D*x) (e₂ : v+h*z = a+(m+h)*q+m*h*x) :
    (C+(m+h))*(2*q*a)+2*(D+m*h)*q*q+2*(D+m*h)*x*a+
      (C*(m*h)+(m+h)*D)*(2*x*q) =
    2*((u+v)*(v+h*z)-(a^2+(C*(m+h)-D-m*h)*q^2+D*(m*h)*x^2)) := by
  rw [e₁,e₂]
  ring

theorem storage_regular (b : Params) (h : ℝ) (hh : 0 < h) (hd : b.d ≠ 0)
    (hb : 0 < b.C*(b.m+h)-b.D-b.m*h) : b.Storage h := by
  let f := fun x => b.residue x/b.d
  let q := fun x => b.z x-b.m*f x
  let a := fun x => b.dI x-b.m*q x
  let Q := fun x => (b.C+(b.m+h))*q x^2 + 2*(b.D+b.m*h)*f x*q x +
    (b.C*(b.m*h)+(b.m+h)*b.D)*f x^2
  let L := fun x => a x^2+(b.C*(b.m+h)-b.D-b.m*h)*q x^2 + b.D*(b.m*h)*f x^2
  have hm := b.m_pos
  have hD := b.D_pos
  refine ⟨Q,L,by unfold Q q f residue; fun_prop,by unfold L a q f residue; fun_prop,?_,?_⟩
  · intro x
    unfold L
    refine ⟨by positivity,fun he => ?_⟩
    have h₁ : a x = 0 := by
      by_contra hn
      linarith only [he,sq_pos_of_ne_zero hn,mul_nonneg hb.le (sq_nonneg (q x)),
        mul_nonneg (mul_pos hD (mul_pos hm hh)).le (sq_nonneg (f x))]
    have h₂ : q x = 0 := by
      by_contra hn
      linarith only [he,sq_nonneg (a x),mul_pos hb (sq_pos_of_ne_zero hn),
        mul_nonneg (mul_pos hD (mul_pos hm hh)).le (sq_nonneg (f x))]
    unfold a at h₁
    simpa only [h₂,mul_zero,sub_zero] using h₁
  · intro y w t ht
    have hf : HasDerivAt (fun s => f (y s)) (q (y t)) t := by
      refine ((b.Dres w ht).div_const b.d).congr_deriv ?_
      unfold q f
      field_simp
      ring
    have hq : HasDerivAt (fun s => q (y s)) (a (y t)) t :=
      (w.Dz ht).sub (hf.const_mul b.m)
    refine ((((hq.pow 2).const_mul (b.C+(b.m+h))).add
      ((hf.const_mul (2*(b.D+b.m*h))).mul hq)).add
      ((hf.pow 2).const_mul (b.C*(b.m*h)+(b.m+h)*b.D))).congr_deriv ?_
    have he₁ : b.U (y t)+b.dI (y t) = a (y t)+b.C*q (y t)+b.D*f (y t) := by
      have he : f (y t)*b.d = b.residue (y t) := div_mul_cancel₀ _ hd
      unfold d residue j at he
      unfold a q
      linear_combination -he
    have he₂ : b.dI (y t)+h*b.z (y t) = a (y t)+(b.m+h)*q (y t)+b.m*h*f (y t) := by
      unfold a q
      ring
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,L]
    convert storage_identity _ _ _ _ _ _ _ _ _ _ he₁ he₂ using 1
    ring

theorem storage (b : Params) (h : ℝ) (hh : b.B < h) (ha : h ≤ b.a) : b.Storage h := by
  have h0 := b.B_pos.trans hh
  rcases eq_or_ne b.d 0 with hd|hd
  · exact b.storage_zero h h0 hd
  apply b.storage_regular h h0 hd
  have hg : b.g ≤ b.m := by unfold m; linarith [b.hμ,b.hν]
  have hα : b.α ≤ b.a := by unfold a; linarith [b.hda,b.hμ]
  unfold C D
  linarith only [sq_pos_of_pos b.B_pos,
    mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr (show h-b.B ≤ b.a by linarith [b.B_pos])),
    mul_nonneg b.hg (sub_nonneg.mpr hα),mul_nonneg b.hg b.m_pos.le,
    mul_nonneg (sub_nonneg.mpr hh.le) (add_pos b.a_pos b.B_pos).le]
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params
def eta (b : Params) := b.q*(b.p*b.a-b.P)/b.P
def ent (c u : ℝ) := u-c*log u
def E₄ (b : Params) (x : State) := ent b.infectious (b.forceAt x)+b.eta*ent b.Ie x.2.2
def diss₄ (b : Params) (x : State) := b.eta*b.p*b.Ae*b.dI x^2/(b.B*x.2.2*b.forceAt x)

theorem df₄ (b : Params) (x : State) :
    b.df x = b.p*(x.1-b.Se)*b.forceAt x-b.eta*b.dI x := by
  have hp := b.P_pos
  unfold df dA dI forceAt force Se eta
  field_simp
  unfold P
  ring

theorem force_diff (b : Params) (x : State) {h : ℝ} (hh : b.p*h = b.P) :
    b.α*(b.forceAt x-b.infectious) = b.p*(b.dI x+h*b.z x) := by
  have hs : b.α*b.Ae-b.B*b.Ie = 0 := b.eqm_stat.2.2
  change b.α*(b.p*x.2.1+b.q*x.2.2-(b.p*b.Ae+b.q*b.Ie)) =
    b.p*(b.α*x.2.1-b.B*x.2.2+h*(x.2.2-b.Ie))
  unfold P at hh
  linear_combination -b.p*hs - (x.2.2-b.Ie)*hh

theorem force_cross (b : Params) (x : State) :
    b.B*(b.Ie*b.forceAt x-b.infectious*x.2.2) = b.p*b.Ae*b.dI x := by
  have hs : b.α*b.Ae-b.B*b.Ie = 0 := b.eqm_stat.2.2
  change b.B*(b.Ie*(b.p*x.2.1+b.q*x.2.2)-(b.p*b.Ae+b.q*b.Ie)*x.2.2) =
    b.p*b.Ae*(b.α*x.2.1-b.B*x.2.2)
  linear_combination -b.p*x.2.1*hs

private theorem ent_deriv {f : ℝ → ℝ} {t d : ℝ} (c : ℝ)
    (hd : HasDerivAt f d t) (hf : 0 < f t) :
    HasDerivAt (fun s => ent c (f s)) ((1-c/f t)*d) t := by
  refine (hd.sub ((hd.log hf.ne').const_mul c)).congr_deriv ?_
  ring

private theorem ent_balance {p s f g i a e v B u : ℝ} (hf : 0 < f) (hi : 0 < i)
    (hb : 0 < B) (hh : B*(a*f-g*i) = p*u*v) :
    (1-g/f)*(p*s*f-e*v)+e*((1-a/i)*v) = p*s*(f-g)-e*p*u*v^2/(B*i*f) := by
  field_simp
  linear_combination -e*v*hh

theorem energy₄ (b : Params) {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t) (hi : inside (y t)) :
    HasDerivAt (fun s => b.E₄ (y s))
      (b.p*((y t).1-b.Se)*(b.forceAt (y t)-b.infectious)-b.diss₄ (y t)) t := by
  have hf := b.force_pos hi.2.1 hi.2.2
  refine ((ent_deriv b.infectious (w.Df ht) hf).add
    ((ent_deriv b.Ie (w.di t ht) hi.2.2).const_mul b.eta)).congr_deriv ?_
  rw [b.df₄]
  exact ent_balance hf hi.2.2 b.B_pos (b.force_cross _)

private theorem final_balance (α p s f U v q l d : ℝ)
    (hf : α*f=p*q) (hs : U+v = -α*s) :
    2*α^2*(p*s*f-d)+p^2*(2*((U+v)*q-l)) = -2*(α^2*d+p^2*l) := by
  rw [hs]
  linear_combination 2*α*p*s*hf

theorem storage_B (b : Params) : b.Storage b.B := by
  rcases eq_or_ne b.d 0 with hd|hd
  · exact b.storage_zero b.B b.B_pos hd
  apply b.storage_regular b.B b.B_pos hd
  have hg : b.g ≤ b.m := by unfold m; linarith [b.hμ,b.hν]
  have hα : b.α ≤ b.a := by unfold a; linarith [b.hda,b.hμ]
  unfold C D
  linarith only [sq_pos_of_pos b.B_pos,mul_nonneg b.hg b.m_pos.le,
    mul_nonneg (sub_nonneg.mpr hg) b.a_pos.le,mul_nonneg b.hg (sub_nonneg.mpr hα)]

theorem section_four (b : Params) (hr : 1 < b.R₀) (ha : b.P ≤ b.p*b.a ∨ b.q = 0) : b.GAS := by
  have hp : 0 < b.p := by
    rcases ha with h|h
    · exact pos_of_mul_pos_left (b.P_pos.trans_le h) b.a_pos.le
    · exact b.hpq.resolve_right (fun ht => ht.ne' h)
  let h := b.P/b.p
  have hh : b.p*h = b.P := mul_div_cancel₀ _ hp.ne'
  have hst : b.Storage h := by
    rcases b.hq.eq_or_lt with hq|hq
    · have he : h = b.B := by
        unfold h P
        rw [← hq,mul_zero,add_zero,mul_div_cancel_right₀ _ hp.ne']
      rw [he]
      exact b.storage_B
    have hh' : b.B < h := (lt_div_iff₀ hp).mpr (lt_add_of_pos_right _ (mul_pos b.hα hq))
    have hha : h ≤ b.a := (div_le_iff₀ hp).mpr (by
      rw [mul_comm b.a]; exact ha.resolve_right hq.ne')
    exact b.storage h hh' hha
  obtain ⟨Q,L,hQ,hL,hs,hd⟩ := hst
  let V := fun x => 2*b.α^2*b.E₄ x+b.p^2*Q x
  let D := fun x => -2*(b.α^2*b.diss₄ x+b.p^2*L x)
  refine ⟨b.stability hr,fun y w => w.energy_test hr V D ?_ ?_ ?_⟩
  · intro x hi
    have hf := b.force_pos hi.2.1 hi.2.2
    have hi' := hi.2.2
    have hb := b.B_pos
    unfold V D E₄ ent diss₄
    constructor <;> fun_prop (disch := positivity)
  · intro t ht hi
    refine (((b.energy₄ w ht hi).const_mul (2*b.α^2)).add
      ((hd y w t ht).const_mul (b.p^2))).congr_deriv ?_
    apply final_balance _ _ _ _ _ _ _ _ _ (b.force_diff _ hh)
    unfold U
    ring
  · intro x hi
    have he : 0 ≤ b.eta :=
      by
        rcases ha with h|h
        · exact div_nonneg (mul_nonneg b.hq (sub_nonneg.mpr h)) b.P_pos.le
        · simp [eta,h]
    have hf := b.force_pos hi.2.1 hi.2.2
    have hi' := hi.2.2
    have hb := b.B_pos
    have hae := b.Ae_pos hr
    have hl := (hs x).1
    have hdn : 0 ≤ b.diss₄ x := by unfold diss₄; positivity
    refine ⟨mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity),?_⟩
    intro h0
    apply (hs x).2
    by_contra hn
    exact (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0)
      (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg b.α) hdn)
        (mul_pos (sq_pos_of_pos hp) (hl.lt_of_ne (Ne.symm hn))))).ne h0

end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params
def M (b : Params) := max b.a b.B
def n (b : Params) := min b.a b.B
def k (b : Params) := b.B+b.α
def ι (b : Params) := b.p/b.P
def H (b : Params) (r : ℝ) := 1+b.ι*r
def T (b : Params) (r : ℝ) := r*(r+b.ell)/b.H r
def s₆ (b : Params) := 1-b.M*b.ι
def j₆ (b : Params) := b.g*(b.k*b.ι-1)
def rho (b : Params) := b.s₆/(b.M*b.ell)
def B₆ (b : Params) := 1-b.D*b.rho
def weight (b : Params) (X : ℝ) := 1+b.rho*X

theorem M_pos (b : Params) : 0 < b.M := lt_max_of_lt_left b.a_pos
theorem n_pos (b : Params) : 0 < b.n := lt_min b.a_pos b.B_pos
theorem nM (b : Params) : b.n ≤ b.M := min_le_max
theorem Mn (b : Params) : b.M*b.n = b.a*b.B := by
  unfold M n
  rcases le_total b.a b.B with h|h
  · rw [max_eq_right h,min_eq_left h,mul_comm]
  · rw [max_eq_left h,min_eq_right h]
theorem Mplus (b : Params) : b.M+b.n = b.a+b.B := by
  unfold M n
  rcases le_total b.a b.B with h|h
  · rw [max_eq_right h,min_eq_left h,add_comm]
  · rw [max_eq_left h,min_eq_right h]
theorem k_pos (b : Params) : 0 < b.k := add_pos b.B_pos b.hα
theorem k_upper (b : Params) : b.k ≤ b.M+b.n := by
  rw [b.Mplus]
  unfold k a
  linarith [b.hμ,b.hda]
theorem D_id (b : Params) : b.D = b.M*b.n+b.g*b.k := by rw [b.Mn]; unfold D k; ring
theorem ell_id (b : Params) : b.ell = b.M+b.n*b.s₆ := by
  unfold ell Se s₆ ι
  rw [mul_sub,mul_one,← add_sub_assoc, b.Mplus]
  rw [← mul_assoc,mul_comm b.n b.M,b.Mn]
  ring
theorem C_id (b : Params) : b.C = b.M+b.n+b.g := by rw [b.Mplus]; rfl

theorem high_M (b : Params) (hq : 0 < b.q) (h : b.p*b.a < b.P) : b.p*b.M < b.P := by
  unfold M
  rcases le_total b.a b.B with h'|h'
  · rw [max_eq_right h',mul_comm b.p]
    exact lt_add_of_pos_right _ (mul_pos b.hα hq)
  · rwa [max_eq_left h']

theorem g_small (b : Params) (h : b.m*b.C < b.D) : b.g^2 < b.M*b.n := by
  have hg : b.g ≤ b.m := by unfold m; linarith [b.hμ,b.hν]
  have h1 := (mul_le_mul_of_nonneg_right hg b.C_pos.le).trans_lt h
  rw [b.C_id,b.D_id] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left b.k_upper b.hg]

theorem gM (b : Params) (h : b.m*b.C < b.D) : b.g < b.M := by
  by_contra! hh
  linarith only [b.g_small h,mul_le_mul_of_nonneg_left b.nM b.M_pos.le,
    mul_self_le_mul_self b.M_pos.le hh]

structure Last (b : Params) : Prop where
  high : b.p*b.a < b.P
  small : b.m*b.C < b.D
  reverse : b.q < b.p
  qpos : 0 < b.q

namespace Last
theorem s_id (b : Params) : 1-b.ι*b.ell = b.s₆*(1-b.ι*b.n) := by
  rw [b.ell_id]; unfold s₆; ring

theorem ιpos {b : Params} (h : b.Last) : 0 < b.ι := div_pos (b.hq.trans_lt h.reverse) b.P_pos
theorem s_pos {b : Params} (h : b.Last) : 0 < b.s₆ := by
  unfold s₆ ι
  rw [sub_pos,← mul_div_assoc,div_lt_one b.P_pos,mul_comm]
  exact b.high_M h.qpos h.high
theorem kι {b : Params} (h : b.Last) : 1 < b.k*b.ι := by
  unfold ι
  rw [← mul_div_assoc,one_lt_div b.P_pos]
  unfold k P
  linarith only [mul_lt_mul_of_pos_left h.reverse b.hα]
theorem s_half {b : Params} (h : b.Last) : b.s₆ < 1/2 := by
  unfold s₆
  linarith only [h.kι,mul_le_mul_of_nonneg_right b.k_upper h.ιpos.le,
    mul_le_mul_of_nonneg_right b.nM h.ιpos.le]
theorem ell_bound {b : Params} (h : b.Last) : b.M < b.ell ∧ b.ell ≤ 3*b.M/2 := by
  rw [b.ell_id]
  exact ⟨lt_add_of_pos_right _ (mul_pos b.n_pos h.s_pos),
    by linarith only [mul_lt_mul_of_pos_left h.s_half b.n_pos,b.nM]⟩
theorem rho_pos {b : Params} (h : b.Last) : 0 < b.rho := div_pos h.s_pos (mul_pos b.M_pos b.ell_pos)
theorem rho_small {b : Params} (h : b.Last) : b.rho*b.ell ≤ b.ι := by
  unfold rho
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos b.M_pos b.ell_pos)]
  have hh : b.s₆ ≤ b.ι*b.M := by have h1 := h.s_half; unfold s₆ at *; linarith
  linarith only [mul_le_mul_of_nonneg_right hh b.ell_pos.le]
theorem H_pos {b : Params} (h : b.Last) {r : ℝ} (hr : -b.n < r) : 0 < b.H r := by
  unfold H
  have h1 := h.s_pos
  unfold s₆ at h1
  linarith only [h1,mul_le_mul_of_nonneg_left b.nM h.ιpos.le,mul_lt_mul_of_pos_left hr h.ιpos]
theorem weight_min {b : Params} (h : b.Last) {X : ℝ} (hx : -b.M*b.n < X) : 0 < b.weight X ∧
    1 / b.weight X ≤ 3/2 := by
  have hh : b.rho*(b.M*b.ell) = b.s₆ := div_mul_cancel₀ _ (mul_pos b.M_pos b.ell_pos).ne'
  have h2 : b.M < b.weight X*b.ell := by
    unfold weight
    linarith only [mul_lt_mul_of_pos_left hx (mul_pos h.rho_pos b.ell_pos),
      congrArg (fun v => v*b.n) hh,b.ell_id]
  have hw := pos_of_mul_pos_left (b.M_pos.trans h2) b.ell_pos.le
  refine ⟨hw,(div_le_iff₀ hw).mpr ?_⟩
  apply le_of_mul_le_mul_right _ b.ell_pos
  linarith only [h2,h.ell_bound.2]
theorem j_pos {b : Params} (h : b.Last) : 0 ≤ b.j₆ := mul_nonneg b.hg (sub_nonneg.mpr h.kι.le)
theorem Bpos_bound {b : Params} (h : b.Last) :
    0 < b.B₆ ∧ b.M^2*b.j₆ ≤ b.g*b.n*b.ell*b.B₆ := by
  have hm := b.M_pos
  have hn := b.n_pos
  have he := b.ell_pos
  have hk := b.k_pos
  have h1 : 0 < b.M^2-b.g*b.n := by
    have hg := b.gM h.small
    linarith only [mul_lt_mul_of_pos_right hg hn,mul_le_mul_of_nonneg_left b.nM hm.le]
  have h2 : b.M^3*(b.k*b.ι-1) < b.n*(b.M^2-b.g*b.k*b.s₆) := by
    have h3 : b.k*b.s₆ = b.k - b.M*(b.k*b.ι) := by unfold s₆; ring
    linarith only [mul_le_mul_of_nonneg_right b.k_upper (sq_nonneg b.M),
      mul_pos (mul_pos hk h.s_pos) h1, congrArg (fun x => b.M^2*x) h3]
  have hj : 0 < b.M^2-b.g*b.k*b.s₆ :=
    pos_of_mul_pos_right ((mul_pos (pow_pos hm 3) (sub_pos.mpr h.kι)).trans h2) hn.le
  have hid : b.B₆*(b.M*b.ell) = b.M^2-b.g*b.k*b.s₆ := by
    unfold B₆ rho
    rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ (mul_pos hm he).ne',b.D_id,b.ell_id]
    ring
  refine ⟨pos_of_mul_pos_left (hid.symm ▸ hj : 0 < b.B₆*(b.M*b.ell)) (mul_pos hm he).le,?_⟩
  apply le_of_mul_le_mul_right _ hm
  unfold j₆
  linarith only [mul_le_mul_of_nonneg_left h2.le b.hg,
    congrArg (fun x => b.g*b.n*x) hid]
end Last
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def R₆ (b : Params) (X r : ℝ) := b.ell+(1-b.ι*b.ell)*r/(2*b.H r)+b.ι*X/2
def form₆ (b : Params) (X r : ℝ) := b.B₆*b.H r*X^2-b.j₆*(1+b.weight X)*r*X+
  b.j₆*b.weight X*r^2/b.H r*b.R₆ X r

def f₆ (b : Params) (X : ℝ) := X*(1-X/b.L)/b.weight X
def fp₆ (b : Params) (X : ℝ) := (1-2*X/b.L-b.rho*X^2/b.L)/b.weight X^2
def gap₆ (b : Params) (X r : ℝ) := b.ell*r+b.fp₆ (b.T r)*(X-b.T r)-b.f₆ X

namespace Last

theorem RT {b : Params} (h : b.Last) {r : ℝ} (hr : -b.n < r) : -b.M*b.n < b.T r := by
  unfold T
  rw [lt_div_iff₀ (h.H_pos hr),b.ell_id]
  unfold H s₆
  linarith only [mul_pos (show 0 < r+b.M by linarith only [hr,b.nM])
    (show 0 < r+b.n by linarith only [hr])]

theorem Rlower {b : Params} (h : b.Last) {r X : ℝ} (hr : -b.n < r) :
    b.ell/2+b.ι*(X+b.M*b.n)/2 ≤ b.R₆ X r := by
  have hH := h.H_pos hr
  have h1 : -b.s₆*b.n/2 ≤ (1-b.ι*b.ell)*r/(2*b.H r) := by
    rw [le_div_iff₀ (by positivity),s_id b]
    unfold H
    linarith only [mul_lt_mul_of_pos_left hr h.s_pos]
  have hn := b.nM.trans h.ell_bound.1.le
  unfold R₆
  unfold s₆ at h1
  linarith only [h1,hn]

theorem form_sign {b : Params} (h : b.Last) (hg : 11*b.g*b.n ≤ 4*b.M^2)
    {r X : ℝ} (hr : -b.n < r) (hx : -b.M*b.n < X) : 0 ≤ b.form₆ X r := by
  have hB := h.Bpos_bound.1
  have hH := h.H_pos hr
  have hj := h.j_pos
  obtain ⟨hw,hw'⟩ := h.weight_min hx
  have hy : 0 ≤ X+b.M*b.n := by linarith only [hx]
  have hjb : 11*b.j₆ ≤ 4*b.ell*b.B₆ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos b.M_pos)
    linarith only [h.Bpos_bound.2,mul_le_mul_of_nonneg_right hg (mul_pos b.ell_pos hB).le]
  have hs : b.j₆*b.rho ≤ 2*b.B₆*b.ι := by
    linarith only [mul_le_mul_of_nonneg_right hjb h.rho_pos.le,
      mul_le_mul_of_nonneg_right h.rho_small hB.le,mul_pos hB h.ιpos]
  have hu : b.j₆*(9/2+b.rho*(X+b.M*b.n)) ≤ 4*b.B₆*b.R₆ X r := by
    linarith only [mul_le_mul_of_nonneg_right hs hy, mul_le_mul_of_nonneg_left
      (h.Rlower (X := X) hr) hB.le,hjb,hj]
  have hsq : (1+b.weight X)^2 ≤ b.weight X*(9/2+b.rho*(X+b.M*b.n)) := by
    have hw1 : b.weight X ≤ 1+b.rho*(X+b.M*b.n) := by
      unfold weight
      linarith only [mul_pos h.rho_pos (mul_pos b.M_pos b.n_pos)]
    linarith only [(div_le_iff₀ hw).mp hw',mul_le_mul_of_nonneg_right hw1 hw.le]
  have hd : 0 ≤ 4*b.B₆*b.weight X*b.R₆ X r-b.j₆*(1+b.weight X)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hsq hj,mul_le_mul_of_nonneg_left hu hw.le]
  have id : 4*b.B₆*b.H r*b.form₆ X r =
      (2*b.B₆*b.H r*X-b.j₆*(1+b.weight X)*r)^2 +
      b.j₆*r^2*(4*b.B₆*b.weight X*b.R₆ X r-b.j₆*(1+b.weight X)^2) := by
    unfold form₆
    field_simp
    ring
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*b.B₆*b.H r by positivity)
  rw [id]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hj (sq_nonneg _)) hd)

private theorem tangent (L u X T : ℝ)
    (hl : 0 < L) (hx : 0 < 1+u*X) (ht : 0 < 1+u*T) :
    T*(1-T/L)/(1+u*T)+(1-2*T/L-u*T^2/L)/(1+u*T)^2*(X-T)-
      X*(1-X/L)/(1+u*X) = (1/L+u)*(X-T)^2/((1+u*T)^2*(1+u*X)) := by
  generalize ex : 1+u*X = a at *
  generalize et : 1+u*T = b at *
  field_simp
  rw [← ex,← et]
  ring

theorem gap_sign {b : Params} (h : b.Last) (hl : 0 < b.L) {r X : ℝ}
    (hr : -b.n < r) (hx : -b.M*b.n < X) :
    0 ≤ b.gap₆ X r ∧ (b.gap₆ X r = 0 → r = 0) := by
  have ht := (h.weight_min (h.RT hr)).1
  have hw := (h.weight_min hx).1
  have hH := h.H_pos hr
  have hm := b.M_pos
  have he := b.ell_pos
  have hu := h.rho_pos
  have hlr : 0 < r+b.ell := by linarith only [hr,b.nM,h.ell_bound.1]
  have hk : 0 < b.rho*b.ell*(r+b.ell)-(1-b.ι*b.ell) := by
    rw [s_id b]
    have hm' : b.rho*b.ell = b.s₆/b.M := by unfold rho; field_simp
    rw [hm',b.ell_id]
    field_simp
    have hh := mul_pos h.s_pos (show 0 < r+b.n by linarith)
    have he' : b.M*b.ι=1-b.s₆ := by unfold s₆; ring
    linarith only [hh,congrArg (fun u => b.n*b.s₆*u) he']
  let K := b.H r*(b.rho*b.ell*(r+b.ell)-(1-b.ι*b.ell))+(r+b.ell)^2/b.L
  have hp : 0 < K := by unfold K; positivity
  have hid : b.weight (b.T r)*b.H r^2*(b.ell*r-b.f₆ (b.T r)) = r^2*K := by
    unfold f₆ K
    have hh := show b.weight (b.T r) * (b.T r*(1-b.T r/b.L)/b.weight (b.T r)) =
        b.T r*(1-b.T r/b.L) from mul_div_cancel₀ _ ht.ne'
    rw [mul_comm (b.weight _),mul_assoc,mul_sub,hh]
    unfold weight T H
    unfold H at hH
    field_simp
    ring
  have hc : b.f₆ (b.T r)+b.fp₆ (b.T r)*(X-b.T r)-b.f₆ X ≥ 0 := by
    have heq : b.f₆ (b.T r)+b.fp₆ (b.T r)*(X-b.T r)-b.f₆ X =
        (1/b.L+b.rho)*(X-b.T r)^2/((b.weight (b.T r))^2*b.weight X) :=
      tangent _ _ _ _ hl hw ht
    rw [heq]
    positivity
  have hne : 0 ≤ b.ell*r-b.f₆ (b.T r) :=
    nonneg_of_mul_nonneg_right (hid.symm ▸ mul_nonneg (sq_nonneg _) hp.le)
      (mul_pos ht (sq_pos_of_pos hH))
  unfold gap₆
  refine ⟨by linarith only [hc,hne],?_⟩
  intro heq
  by_contra hn
  have hh := pos_of_mul_pos_right ((mul_pos (sq_pos_of_ne_zero hn) hp).trans_eq hid.symm)
    (mul_pos ht (sq_pos_of_pos hH)).le
  linarith only [hh,hc,heq]
end Last
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

def kernel₆ (b : Params) (r : ℝ) := b.fp₆ (b.T r)/b.H r
def G₆ (b : Params) (r : ℝ) := ∫ a in (0 : ℝ)..r, b.kernel₆ a
def potential (b : Params) (X : ℝ) := ∫ a in (0 : ℝ)..X, a/b.weight a
def kinetic (b : Params) (r : ℝ) := b.D*(r+b.ell)+b.j₆*r^2/(2*b.H r)
def kinP (b : Params) (r : ℝ) := b.D+b.j₆*(2*r*b.H r-b.ι*r^2)/(2*b.H r^2)
def e₆ (b : Params) (X I r : ℝ) :=
  b.potential X + b.κ*I*b.kinetic r - b.m*b.L*(b.ell*log I+b.G₆ r)
def de₆ (b : Params) (X I r : ℝ) :=
  -b.m*b.L*b.gap₆ X r - b.κ*I/b.weight X*b.form₆ X r

theorem r_id (b : Params) {x : State} (hi : 0 < x.2.2) :
    b.dI x = b.ratio x*x.2.2 := by
  unfold dI ratio growth
  rw [sub_mul,div_mul_cancel₀ _ hi.ne']

theorem f_id (b : Params) {x : State} (hi : 0 < x.2.2) :
    b.α*b.forceAt x = b.P*x.2.2*b.H (b.ratio x) := by
  unfold H ι
  have hp := b.P_pos
  have hr := b.r_id hi
  unfold dI at hr
  field_simp
  unfold P forceAt force
  linear_combination b.p*hr

theorem dr_id (b : Params) {x : State} (hi : 0 < x.2.2) :
    b.dr x = b.H (b.ratio x)*b.X x.1-b.ratio x*(b.ratio x+b.ell) := by
  have hf := b.f_id hi
  have hr := b.r_id hi
  have hh : b.ell+b.a*b.B*b.ι = b.a+b.B := by unfold ell ι Se; ring
  have h₁ : b.α*x.2.1 = (b.ratio x+b.B)*x.2.2 := by
    unfold dI at hr
    linarith only [hr]
  unfold dr dA
  rw [mul_sub,← mul_assoc,hf,show b.α*(b.a*x.2.1)=b.a*(b.α*x.2.1) by ring,h₁,hr]
  rw [div_eq_iff (pow_ne_zero _ hi.ne')]
  unfold X H
  linear_combination b.ratio x*x.2.2^2*hh

theorem dx_id (b : Params) {x : State} (hi : 0 < x.2.2) :
    b.P*b.dS x = b.m*(b.L-b.X x.1) -
      b.κ*x.2.2*(b.H (b.ratio x)*(b.X x.1+b.D)-b.j₆*b.ratio x) := by
  have hf := b.f_id hi
  have hr := b.r_id hi
  unfold dI at hr
  have he : b.H (b.ratio x)*(b.X x.1+b.D)-b.j₆*b.ratio x =
      b.H (b.ratio x)*b.P*x.1+b.g*(b.ratio x+b.B+b.α) := by
    unfold X D j₆ H k
    ring
  have h0 : b.L-b.X x.1 = b.P*(b.S₀-x.1) := by unfold L X S₀; ring
  rw [b.dS_reduce,he,h0]
  unfold κ
  have ha := b.hα
  field_simp
  linear_combination -b.P*x.1*hf - b.P*b.g*hr

theorem Xlower (b : Params) {x : State} (hi : inside x) : -b.M*b.n < b.X x.1 := by
  rw [neg_mul,b.Mn]
  unfold X
  linarith only [mul_pos b.P_pos hi.1]

namespace Last

theorem G_deriv₆ {b : Params} (h : b.Last) {r : ℝ} (hr : -b.n < r) :
    HasDerivAt b.G₆ (b.kernel₆ r) r := by
  have hc : ContinuousOn b.kernel₆ (Ioi (-b.n)) := by
    intro v hv
    have hh := h.H_pos hv
    have ht := (h.weight_min (h.RT hv)).1
    have ct : ContinuousAt b.T v := by
      unfold T
      exact ContinuousAt.div (by fun_prop) (by unfold H; fun_prop) hh.ne'
    have cw : ContinuousAt (fun u => b.weight (b.T u)) v := by unfold weight; fun_prop
    have ch : ContinuousAt b.H v := by unfold H; fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold kernel₆ fp₆
    fun_prop (disch := positivity)
  have sub : uIcc 0 r ⊆ Ioi (-b.n) := fun _ hv =>
    lt_of_lt_of_le (lt_min (by linarith only [b.n_pos]) hr) hv.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono sub).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc r hr)
    (hc.continuousAt (Ioi_mem_nhds hr))

theorem pot_deriv {b : Params} (h : b.Last) {X : ℝ} (hx : -b.M*b.n < X) :
    HasDerivAt b.potential (X/b.weight X) X := by
  have hc : ContinuousOn (fun a => a/b.weight a) (Ioi (-b.M*b.n)) :=
    ContinuousOn.div (by fun_prop) (by unfold weight; fun_prop)
      (fun _ hv => (h.weight_min hv).1.ne')
  have sub : uIcc 0 X ⊆ Ioi (-b.M*b.n) := fun _ hv =>
    lt_of_lt_of_le (lt_min (by linarith only [mul_pos b.M_pos b.n_pos]) hx) hv.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono sub).intervalIntegrable
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc X hx)
    (hc.continuousAt (Ioi_mem_nhds hx))

theorem kin_deriv {b : Params} (h : b.Last) {r : ℝ} (hr : -b.n < r) :
    HasDerivAt b.kinetic (b.kinP r) r := by
  have hh := h.H_pos hr
  have hu : HasDerivAt b.H b.ι r :=
    (((hasDerivAt_id' r).const_mul b.ι).const_add 1).congr_deriv (by ring)
  refine ((((hasDerivAt_id' r).add_const b.ell).const_mul b.D).add
    ((((hasDerivAt_id' r).pow 2).const_mul b.j₆).div (hu.const_mul 2)
      (by positivity))).congr_deriv ?_
  unfold kinP
  simp only [Pi.pow_apply]
  field_simp
  ring
end Last
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real
namespace SAIRS.Params

private theorem kinetic_balance (H d D l j r X : ℝ) (hh : 0 < H) (he : H = 1+d*r) :
    r*(D*(r+l)+j*r^2/(2*H))+(D+j*(2*r*H-d*r^2)/(2*H^2))*(H*X-r*(r+l)) =
    D*H*X+j*(r*X-r^2/H*(l+(1-d*l)*r/(2*H)+d*X/2)) := by
  field_simp
  rw [he]
  ring

private theorem balance₆ (X I r m L K w H D j l T fp k kp G f F : ℝ)
    (hw : 0 < w) (hl : 0 < L)
    (hk : w*(r*k+kp*(H*X-r*(r+l)))-X*(H*(X+D)-j*r) = -F)
    (hg : G*(H*X-r*(r+l))=fp*(X-T)) (hf : f=X*(1-X/L)/w) :
    X/w*(m*(L-X)-K*I*(H*(X+D)-j*r))+
      (K*(r*I)*k+K*I*(kp*(H*X-r*(r+l)))) -
      m*L*(l*r+G*(H*X-r*(r+l))) =
      -m*L*(l*r+fp*(X-T)-f)-K*I/w*F := by
  rw [hg,hf]
  field_simp
  linear_combination K*I*hk

namespace Last
theorem balance {b : Params} (h : b.Last) (hl : 0 < b.L) {X r I : ℝ}
    (hx : -b.M*b.n < X) (hr : -b.n < r) :
    X/b.weight X*(b.m*(b.L-X)-b.κ*I*(b.H r*(X+b.D)-b.j₆*r))+
      (b.κ*(r*I)*b.kinetic r+b.κ*I*(b.kinP r*(b.H r*X-r*(r+b.ell)))) -
      b.m*b.L*(b.ell*r+b.kernel₆ r*(b.H r*X-r*(r+b.ell))) = b.de₆ X I r := by
  have hh := h.H_pos hr
  have hw := (h.weight_min hx).1
  apply balance₆ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hl _ _ rfl
  · have hk : r*b.kinetic r+b.kinP r*(b.H r*X-r*(r+b.ell)) =
        b.D*b.H r*X+b.j₆*(r*X-r^2/b.H r*b.R₆ X r) :=
      kinetic_balance _ _ _ _ _ _ _ hh rfl
    rw [hk]
    unfold form₆ B₆ weight
    ring
  · unfold kernel₆ T
    field_simp

theorem deriv₆ {b : Params} (h : b.Last) (hl : 0 < b.L) {y : ℝ → State} (w : b.Flow y) {t : ℝ} (ht : 0 < t)
    (hi : inside (y t)) (hr : -b.n < b.ratio (y t)) :
    HasDerivAt (fun s => b.e₆ (b.X (y s).1) (y s).2.2 (b.ratio (y s)))
      (b.de₆ (b.X (y t).1) (y t).2.2 (b.ratio (y t))) t := by
  have hi' := hi.2.2
  have hx := b.Xlower hi
  have dx : HasDerivAt (fun s => b.X (y s).1) _ t :=
    (((w.ds t ht).const_mul b.P).sub_const (b.a*b.B)).congr_deriv (b.dx_id hi')
  have dr' : HasDerivAt (fun s => b.ratio (y s)) _ t :=
    ((((w.da t ht).const_mul b.α).div (w.di t ht) hi'.ne').sub_const b.B).congr_deriv
      (b.dr_id hi')
  have di := (w.di t ht).congr_deriv (b.r_id hi')
  have dl : HasDerivAt (fun s => log (y s).2.2) (b.ratio (y t)) t :=
    (di.log hi'.ne').congr_deriv (mul_div_cancel_right₀ _ hi'.ne')
  exact ((((h.pot_deriv hx).comp t dx).add
    ((di.const_mul b.κ).mul ((h.kin_deriv hr).comp t dr'))).sub
    (((dl.const_mul b.ell).add ((h.G_deriv₆ hr).comp t dr')).const_mul (b.m*b.L))).congr_deriv
    (h.balance hl hx hr)

theorem cont₆ {b : Params} (h : b.Last) {x : State} (hi : inside x) (hr : -b.n < b.ratio x) :
    ContinuousAt (fun z : State => b.e₆ (b.X z.1) z.2.2 (b.ratio z)) x ∧
    ContinuousAt (fun z : State => b.de₆ (b.X z.1) z.2.2 (b.ratio z)) x := by
  have hx := b.Xlower hi
  have hi' := hi.2.2
  have hh := h.H_pos hr
  have hw := (h.weight_min hx).1
  have ht := (h.weight_min (h.RT hr)).1
  have cx : ContinuousAt (fun z : State => b.X z.1) x := by unfold X; fun_prop
  have cr := b.ratio_cont hi'
  have cg := (h.G_deriv₆ hr).continuousAt
  have cp := (h.pot_deriv hx).continuousAt
  have ck := (h.kin_deriv hr).continuousAt
  have ch : Continuous b.H := by unfold H; fun_prop
  have cw : Continuous b.weight := by unfold weight; fun_prop
  have ct : ContinuousAt b.T (b.ratio x) := by unfold T; fun_prop (disch := positivity)
  constructor
  · unfold e₆
    fun_prop (disch := positivity)
  · unfold de₆ gap₆ fp₆ f₆ form₆ R₆
    fun_prop (disch := positivity)

theorem sign₆ {b : Params} (h : b.Last) (hl : 0 < b.L) (hg : 11*b.g*b.n ≤ 4*b.M^2)
    {x : State} (hi : inside x) (hr : -b.n < b.ratio x) :
    b.de₆ (b.X x.1) x.2.2 (b.ratio x) ≤ 0 ∧
    (b.de₆ (b.X x.1) x.2.2 (b.ratio x) = 0 → b.dI x = 0) := by
  have hx := b.Xlower hi
  obtain ⟨hp,he⟩ := h.gap_sign hl hr hx
  have hq := h.form_sign hg hr hx
  have hw := (h.weight_min hx).1
  have hκ : 0 < b.κ := div_pos b.P_pos b.hα
  have h₁ := mul_pos b.m_pos hl
  have h₂ := mul_nonneg (div_pos (mul_pos hκ hi.2.2) hw).le hq
  unfold de₆
  constructor
  · linarith only [mul_nonneg h₁.le hp,h₂]
  · intro hzero
    have h0 : b.gap₆ (b.X x.1) (b.ratio x) = 0 := by
      by_contra hn
      linarith only [mul_pos h₁ (hp.lt_of_ne (Ne.symm hn)),h₂,hzero]
    rw [b.r_id hi.2.2,he h0,zero_mul]

theorem section_six {b : Params} (h : b.Last) (hr : 1 < b.R₀) (hg : 11*b.g*b.n ≤ 4*b.M^2) : b.GAS := by
  refine ⟨b.stability hr,?_⟩
  intro y w
  have hl := b.L_pos hr
  have hi := w.interior_limit hr
  have hlow : ∀ x ∈ omega y, -b.n < b.ratio x := w.lower_ratio hr
  have he : ∀ᶠ t in atTop, -b.n < b.ratio (y t) :=
    w.orbit.near (P := fun z => -b.n < b.ratio z) fun z hz =>
      (b.ratio_cont (hi z hz).2.2).eventually (lt_mem_nhds (hlow z hz))
  have hd := w.orbit.lyapunov
    (f := fun x => b.e₆ (b.X x.1) x.2.2 (b.ratio x))
    (d := fun x => b.de₆ (b.X x.1) x.2.2 (b.ratio x))
    (fun z hz => (h.cont₆ (hi z hz) (hlow z hz)).1)
    (fun z hz => (h.cont₆ (hi z hz) (hlow z hz)).2)
    (((eventually_gt_atTop 0).and ((w.evt_inside hr).and he)).mono
      fun _ ht => h.deriv₆ hl w ht.1 ht.2.1 ht.2.2)
    (((w.evt_inside hr).and he).mono fun _ ht => (h.sign₆ hl hg ht.1 ht.2).1)
  exact w.from_velocity hr fun x hx => (h.sign₆ hl hg (hi x hx) (hlow x hx)).2 (hd x hx)
end Last
end SAIRS.Params
end

noncomputable section
namespace SAIRS.Certificate

/-- A matrix of twice a quadratic form, with three additional versions
obtained by shifting the off-diagonal entries that involve W. -/
@[ext] structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  s : ℝ

namespace Mat

def form (m : Mat) (x y W z r : ℝ) :=
  m.a*W^2 + m.b*z^2 + m.c*r^2 + 2*m.d*z*r + 2*x*W*z + 2*y*W*r

def Good (m : Mat) := ∀ W z r : ℝ, W ≠ 0 ∨ z ≠ 0 ∨ r ≠ 0 →
  0 < m.form m.e m.f W z r ∧
  0 < m.form m.e (m.f-m.s) W z r ∧
  0 < m.form (m.e+m.s) m.f W z r ∧
  0 < m.form (m.e-m.s) (m.f-m.s) W z r

def det (m : Mat) (x y : ℝ) := m.a*(m.b*m.c-m.d^2)-x^2*m.c+2*x*y*m.d-y^2*m.b
def cert (m : Mat) := 0 < m.c ∧ 0 < m.b*m.c-m.d^2 ∧
  0 < m.det m.e m.f ∧ 0 < m.det m.e (m.f-m.s) ∧
  0 < m.det (m.e+m.s) m.f ∧ 0 < m.det (m.e-m.s) (m.f-m.s)

theorem diagonal (m : Mat) {x y W z r : ℝ} (hc : 0 < m.c) (hb : 0 < m.b*m.c-m.d^2)
    (hd : 0 < m.det x y) (hne : W ≠ 0 ∨ z ≠ 0 ∨ r ≠ 0) : 0 < m.form x y W z r := by
  let n := m.b*m.c-m.d^2
  have hn : 0 < n := hb
  have hid : n*m.c*m.form x y W z r =
      n*(m.c*r+m.d*z+y*W)^2+(n*z+(m.c*x-m.d*y)*W)^2+m.c*m.det x y*W^2 := by
    unfold form det n
    ring
  apply pos_of_mul_pos_right _ (mul_pos hn hc).le
  rw [hid]
  by_cases hw : W = 0
  · simp only [hw,mul_zero,add_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
    by_cases hz : z = 0
    · have hr := (hne.resolve_left (not_ne_iff.mpr hw)).resolve_left (not_ne_iff.mpr hz)
      rw [hz,mul_zero,add_zero]
      exact add_pos_of_pos_of_nonneg
        (mul_pos hn (sq_pos_of_ne_zero (mul_ne_zero hc.ne' hr))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hn.le (sq_nonneg _))
        (sq_pos_of_ne_zero (mul_ne_zero hn.ne' hz))
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hn.le (sq_nonneg _)) (sq_nonneg _))
      (mul_pos (mul_pos hc hd) (sq_pos_of_ne_zero hw))

theorem good (m : Mat) (h : m.cert) : m.Good := by
  obtain ⟨hc,hb,h1,h2,h3,h4⟩ := h
  exact fun _ _ _ hn => ⟨m.diagonal hc hb h1 hn,m.diagonal hc hb h2 hn,
    m.diagonal hc hb h3 hn,m.diagonal hc hb h4 hn⟩

def scale (m : Mat) (t : ℝ) : Mat := ⟨t*m.a,t*m.b,t*m.c,t*m.d,t*m.e,t*m.f,t*m.s⟩

def blend (x : ℝ) (u v : Mat) : Mat :=
  ⟨(1-x)*u.a+x*v.a,(1-x)*u.b+x*v.b,(1-x)*u.c+x*v.c,(1-x)*u.d+x*v.d,
   (1-x)*u.e+x*v.e,(1-x)*u.f+x*v.f,(1-x)*u.s+x*v.s⟩

theorem scaled (m : Mat) {t : ℝ} (ht : 0 < t) : (m.scale t).Good ↔ m.Good := by
  unfold Good form scale
  constructor
  · intro h W z r hn
    obtain ⟨h1,h2,h3,h4⟩ := h W z r hn
    refine ⟨?_,?_,?_,?_⟩ <;> apply pos_of_mul_pos_right _ ht.le
    · linarith only [h1]
    · linarith only [h2]
    · linarith only [h3]
    · linarith only [h4]
  · intro h W z r hn
    obtain ⟨h1,h2,h3,h4⟩ := h W z r hn
    exact ⟨by linarith only [mul_pos ht h1],by linarith only [mul_pos ht h2],
      by linarith only [mul_pos ht h3],by linarith only [mul_pos ht h4]⟩

theorem mixed {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {u v : Mat}
    (hu : u.Good) (hv : v.Good) : (blend x u v).Good := by
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < (1-x)*a+x*b := by
    rcases hx.eq_or_lt with he|he
    · simpa [← he] using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx') ha.le) (mul_pos he hb)
  intro W z r hn
  obtain ⟨a,b,c,d⟩ := hu W z r hn
  obtain ⟨e,f,g,k⟩ := hv W z r hn
  have h1 := h _ _ a e
  have h2 := h _ _ b f
  have h3 := h _ _ c g
  have h4 := h _ _ d k
  simp only [blend,form] at h1 h2 h3 h4 ⊢
  exact ⟨by linarith only [h1],by linarith only [h2],by linarith only [h3],by linarith only [h4]⟩

def cubic (x : ℝ) (a b c d : Mat) :=
  blend x (blend x (blend x a b) (blend x b c)) (blend x (blend x b c) (blend x c d))

theorem cubic_good {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {a b c d : Mat}
    (ha : a.Good) (hb : b.Good) (hc : c.Good) (hd : d.Good) :
    (cubic x a b c d).Good :=
  mixed hx hx' (mixed hx hx' (mixed hx hx' ha hb) (mixed hx hx' hb hc))
    (mixed hx hx' (mixed hx hx' hb hc) (mixed hx hx' hc hd))

theorem affine {f : ℝ → Mat} {a b t : ℝ} (h₁ : a ≤ t) (h₂ : t ≤ b)
    (h : ∀ x, f ((1-x)*a+x*b) = blend x (f a) (f b))
    (ha : (f a).Good) (hb : (f b).Good) : (f t).Good := by
  rcases (h₁.trans h₂).eq_or_lt with he|he
  · rwa [le_antisymm h₂ (he ▸ h₁)]
  have hu := sub_pos.mpr he
  have h0 := div_nonneg (sub_nonneg.mpr h₁) hu.le
  have h1 := (div_le_one hu).mpr (sub_le_sub_right h₂ a)
  have eq : (1-(t-a)/(b-a))*a+(t-a)/(b-a)*b=t := by field_simp; ring
  exact (eq ▸ h ((t-a)/(b-a)) : f t = _).symm ▸ mixed h0 h1 ha hb

end Mat
end SAIRS.Certificate
end

noncomputable section
namespace SAIRS.Certificate

/-- Matrices scaled by 4 h d N. The additional factor 36 below clears
denominators in the cubic Bernstein coefficients. Each of the four
coefficient matrices has four versions, as specified in Mat.Good. -/
def packet (n h b d l N : ℝ) : Mat :=
  let w := h*(1+n)-n
  ⟨8*h*d*N, 8*w*N, 8*b^2*l, 2*b*h*N,
   h*d*N+4*w*N, 4*b*l*d+4*b*h*N-3*b*d*N, 3*(h-b)*d*N⟩

theorem endpt0000 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 n (1+4*n) (n+1) (1+2*n)).Good := by
  let p0 : Mat := ⟨1728,576,108,72,504,144,324⟩
  let p1 : Mat := ⟨2400,672,192,108,636,198,342⟩
  let p2 : Mat := ⟨3264,768,336,156,792,246,270⟩
  let p3 : Mat := ⟨4320,864,576,216,972,252,0⟩
  have eq : (packet n 1 n (1+4*n) (n+1) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0001 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 n (1+4*n) 1 1).Good := by
  let p0 : Mat := ⟨864,288,72,36,252,126,162⟩
  let p1 : Mat := ⟨1056,288,120,48,276,180,144⟩
  let p2 : Mat := ⟨1248,288,192,60,300,246,90⟩
  let p3 : Mat := ⟨1440,288,288,72,324,324,0⟩
  have eq : (packet n 1 n (1+4*n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0010 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 n (4/3+n) (n+1) (1+2*n)).Good := by
  let p0 : Mat := ⟨1056,576,108,72,420,144,198⟩
  let p1 : Mat := ⟨1328,672,192,108,502,205,183⟩
  let p2 : Mat := ⟨1648,768,336,156,590,276,126⟩
  let p3 : Mat := ⟨2016,864,576,216,684,348,0⟩
  have eq : (packet n 1 n (4/3+n) (n+1) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0011 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 n (4/3+n) 1 1).Good := by
  let p0 : Mat := ⟨528,288,72,36,210,105,99⟩
  let p1 : Mat := ⟨576,288,120,48,216,143,75⟩
  let p2 : Mat := ⟨624,288,192,60,222,184,42⟩
  let p3 : Mat := ⟨672,288,288,72,228,228,0⟩
  have eq : (packet n 1 n (4/3+n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0100 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 1 (1+4*n) (n+1) (1+2*n)).Good := by
  let p0 : Mat := ⟨1728,576,432,144,504,288,0⟩
  let p1 : Mat := ⟨2400,672,480,168,636,300,0⟩
  let p2 : Mat := ⟨3264,768,528,192,792,288,0⟩
  let p3 : Mat := ⟨4320,864,576,216,972,252,0⟩
  have eq : (packet n 1 1 (1+4*n) (n+1) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0101 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 1 (1+4*n) 1 1).Good := by
  let p0 : Mat := ⟨864,288,288,72,252,252,0⟩
  let p1 : Mat := ⟨1056,288,288,72,276,276,0⟩
  let p2 : Mat := ⟨1248,288,288,72,300,300,0⟩
  let p3 : Mat := ⟨1440,288,288,72,324,324,0⟩
  have eq : (packet n 1 1 (1+4*n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0110 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 1 (4/3+n) (n+1) (1+2*n)).Good := by
  let p0 : Mat := ⟨1056,576,432,144,420,288,0⟩
  let p1 : Mat := ⟨1328,672,480,168,502,314,0⟩
  let p2 : Mat := ⟨1648,768,528,192,590,334,0⟩
  let p3 : Mat := ⟨2016,864,576,216,684,348,0⟩
  have eq : (packet n 1 1 (4/3+n) (n+1) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt0111 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n 1 1 (4/3+n) 1 1).Good := by
  let p0 : Mat := ⟨528,288,288,72,210,210,0⟩
  let p1 : Mat := ⟨576,288,288,72,216,216,0⟩
  let p2 : Mat := ⟨624,288,288,72,222,222,0⟩
  let p3 : Mat := ⟨672,288,288,72,228,228,0⟩
  have eq : (packet n 1 1 (4/3+n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1000 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) n (1+4*n) (n+(1+n)) (1+2*n)).Good := by
  let p0 : Mat := ⟨2592,1008,144,108,828,324,648⟩
  let p1 : Mat := ⟨3888,1368,264,174,1170,534,900⟩
  let p2 : Mat := ⟨5808,1872,480,276,1662,870,1224⟩
  let p3 : Mat := ⟨8640,2592,864,432,2376,1404,1620⟩
  have eq : (packet n (1+n) n (1+4*n) (n+(1+n)) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1001 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) n (1+4*n) 1 1).Good := by
  let p0 : Mat := ⟨1296,504,72,54,414,162,324⟩
  let p1 : Mat := ⟨1728,600,120,78,516,240,396⟩
  let p2 : Mat := ⟨2256,720,192,108,642,342,468⟩
  let p3 : Mat := ⟨2880,864,288,144,792,468,540⟩
  have eq : (packet n (1+n) n (1+4*n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1010 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) n (4/3+n) (n+(1+n)) (1+2*n)).Good := by
  let p0 : Mat := ⟨1584,1008,144,108,702,282,396⟩
  let p1 : Mat := ⟨2168,1368,264,174,955,453,498⟩
  let p2 : Mat := ⟨2960,1872,480,276,1306,716,618⟩
  let p3 : Mat := ⟨4032,2592,864,432,1800,1116,756⟩
  have eq : (packet n (1+n) n (4/3+n) (n+(1+n)) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1011 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) n (4/3+n) 1 1).Good := by
  let p0 : Mat := ⟨792,504,72,54,351,141,198⟩
  let p1 : Mat := ⟨952,600,120,78,419,203,216⟩
  let p2 : Mat := ⟨1136,720,192,108,502,280,234⟩
  let p3 : Mat := ⟨1344,864,288,144,600,372,252⟩
  have eq : (packet n (1+n) n (4/3+n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1100 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) 1 (1+4*n) (n+(1+n)) (1+2*n)).Good := by
  let p0 : Mat := ⟨2592,1008,576,216,828,648,324⟩
  let p1 : Mat := ⟨3888,1368,672,276,1170,852,558⟩
  let p2 : Mat := ⟨5808,1872,768,348,1662,1104,954⟩
  let p3 : Mat := ⟨8640,2592,864,432,2376,1404,1620⟩
  have eq : (packet n (1+n) 1 (1+4*n) (n+(1+n)) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1101 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) 1 (1+4*n) 1 1).Good := by
  let p0 : Mat := ⟨1296,504,288,108,414,324,162⟩
  let p1 : Mat := ⟨1728,600,288,120,516,372,252⟩
  let p2 : Mat := ⟨2256,720,288,132,642,420,378⟩
  let p3 : Mat := ⟨2880,864,288,144,792,468,540⟩
  have eq : (packet n (1+n) 1 (1+4*n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1110 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) 1 (4/3+n) (n+(1+n)) (1+2*n)).Good := by
  let p0 : Mat := ⟨1584,1008,576,216,702,564,198⟩
  let p1 : Mat := ⟨2168,1368,672,276,955,718,315⟩
  let p2 : Mat := ⟨2960,1872,768,348,1306,902,492⟩
  let p3 : Mat := ⟨4032,2592,864,432,1800,1116,756⟩
  have eq : (packet n (1+n) 1 (4/3+n) (n+(1+n)) (1+2*n)).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

theorem endpt1111 (n : ℝ) (hn : 1/2 ≤ n) (hn' : n ≤ 1) :
    (packet n (1+n) 1 (4/3+n) 1 1).Good := by
  let p0 : Mat := ⟨792,504,288,108,351,282,99⟩
  let p1 : Mat := ⟨952,600,288,120,419,312,141⟩
  let p2 : Mat := ⟨1136,720,288,132,502,342,192⟩
  let p3 : Mat := ⟨1344,864,288,144,600,372,252⟩
  have eq : (packet n (1+n) 1 (4/3+n) 1 1).scale 36 = Mat.cubic (2*n-1) p0 p1 p2 p3 := by
    ext <;> simp only [packet,Mat.scale,Mat.cubic,Mat.blend,p0,p1,p2,p3] <;> ring
  apply (Mat.scaled _ (by norm_num : (0 : ℝ) < 36)).mp
  rw [eq]
  apply Mat.cubic_good (by linarith only [hn]) (by linarith only [hn'])
  all_goals apply Mat.good
  all_goals norm_num [Mat.cert, Mat.det, p0, p1, p2, p3]

end SAIRS.Certificate
end

noncomputable section
namespace SAIRS.Certificate

def normal (σ H η q : ℝ) : Mat :=
  ⟨2,2*η,2*η*H*q,η*H/2,1/4+η,q+η*H-3*σ/4,3*(1-σ)/4⟩

theorem top_bottom {n b h : ℝ} (hn : 1/2 ≤ n) (hu : n ≤ 1) (hb : b = n ∨ b = 1)
    (h₁ : 1 ≤ h) (h₂ : h ≤ 1+n)
    {d : ℝ} (hd : d = 1+4*n ∨ d = 4/3+n) :
    (packet n h b d (n+h) (1+2*n)).Good ∧ (packet n h b d 1 1).Good := by
  constructor
  · apply Mat.affine (f := fun x => packet n x b d (n+x) (1+2*n)) h₁ h₂
    · intro x
      ext <;> simp only [packet,Mat.blend] <;> ring
    · rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
      · exact endpt0000 _ hn hu
      · exact endpt0010 _ hn hu
      · exact endpt0100 _ hn hu
      · exact endpt0110 _ hn hu
    · rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
      · exact endpt1000 _ hn hu
      · exact endpt1010 _ hn hu
      · exact endpt1100 _ hn hu
      · exact endpt1110 _ hn hu
  · apply Mat.affine (f := fun x => packet n x b d 1 1) h₁ h₂
    · intro x
      ext <;> simp only [packet,Mat.blend] <;> ring
    · rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
      · exact endpt0001 _ hn hu
      · exact endpt0011 _ hn hu
      · exact endpt0101 _ hn hu
      · exact endpt0111 _ hn hu
    · rcases hb with rfl|rfl <;> rcases hd with rfl|rfl
      · exact endpt1001 _ hn hu
      · exact endpt1011 _ hn hu
      · exact endpt1101 _ hn hu
      · exact endpt1111 _ hn hu

theorem unscale {n h b d l N u : ℝ} (hh : 0 < h) (hd : 0 < d) (hN : 0 < N)
    (hu : 0 < u) (hU : h*u = h*(1+n)-n) (ht : (packet n h b d l N).Good) :
    (normal (b/h) (b/u) (u/d) (b*l/(h*N))).Good := by
  apply (Mat.scaled _ (by positivity : 0 < 4*h*d*N)).mp
  have he : (normal (b/h) (b/u) (u/d) (b*l/(h*N))).scale (4*h*d*N) =
      packet n h b d l N := by
    ext <;> simp only [normal,Mat.scale,packet,← hU] <;> field_simp <;> ring
  rwa [he]

theorem four_forms {n h b u η q : ℝ}
    (hn : 1/2 ≤ n) (hu : n ≤ 1) (hb : b = n ∨ b = 1)
    (h₁ : 1 ≤ h) (h₂ : h ≤ 1+n)
    (hp : 0 < u) (hU : h*u = h*(1+n)-n)
    (hη : u/(1+4*n) ≤ η) (hη' : η ≤ u/(4/3+n))
    (hq : b*(n+h)/(h*(1+2*n)) ≤ q) (hq' : q ≤ b/h) :
    (normal (b/h) (b/u) η q).Good := by
  have hh : 0 < h := by linarith
  have hN : 0 < 1+2*n := by linarith
  have good (d : ℝ) (hd : d = 1+4*n ∨ d = 4/3+n) :
      (normal (b/h) (b/u) (u/d) q).Good := by
    have hd' : 0 < d := by rcases hd with rfl|rfl <;> linarith
    obtain ⟨hlo,hhi⟩ := top_bottom hn hu hb h₁ h₂ hd
    apply Mat.affine (f := normal (b/h) (b/u) (u/d)) hq hq'
    · intro x
      ext <;> simp only [normal,Mat.blend] <;> ring
    · exact unscale hh hd' hN hp hU hlo
    · simpa only [mul_one] using unscale hh hd' one_pos hp hU hhi
  apply Mat.affine (f := fun a => normal (b/h) (b/u) a q) hη hη'
  · intro x
    ext <;> simp only [normal,Mat.blend] <;> ring
  · exact good _ (.inl rfl)
  · exact good _ (.inr rfl)
end SAIRS.Certificate
end

noncomputable section
open SAIRS.Certificate
namespace SAIRS.Params
def h₇ (b : Params) := b.P/b.p
def σ₇ (b : Params) := b.B*b.ι
def q₇ (b : Params) := b.B*(b.a*b.B*b.ι+b.g)/b.D
def H₇ (b : Params) := b.B/b.ell
def η₇ (b : Params) := b.m*b.ell/b.D

namespace Last
theorem height {b : Params} (h : b.Last) : b.M < b.h₇ ∧ b.h₇ < b.k := by
  have hp := b.hq.trans_lt h.reverse
  unfold h₇
  constructor
  · rw [lt_div_iff₀ hp,mul_comm]
    exact b.high_M h.qpos h.high
  · rw [div_lt_iff₀ hp]
    unfold P k
    linarith only [mul_lt_mul_of_pos_left h.reverse b.hα]

theorem inv_height {b : Params} (h : b.Last) : b.h₇*b.ι = 1 := by
  have hp := b.hq.trans_lt h.reverse
  have hP := b.P_pos
  unfold h₇ ι
  field_simp

theorem large {b : Params} (h : b.Last) (hg : 4*b.M^2 < 11*b.g*b.n) :
    b.M/3 < b.g ∧ b.M/2 ≤ b.n := by
  have hm := b.M_pos
  have h₁ : b.M/3 < b.g := by
    apply lt_of_mul_lt_mul_right _ hm.le
    linarith only [hg,mul_le_mul_of_nonneg_left b.nM b.hg,sq_pos_of_pos hm]
  refine ⟨h₁,?_⟩
  by_contra! hh
  have hx : 8*b.M < 11*b.g := by
    apply lt_of_mul_lt_mul_right _ hm.le
    linarith only [hg,mul_le_mul_of_nonneg_left hh.le b.hg]
  linarith only [sq_lt_sq' (by linarith only [hm,b.hg] : -(11*b.g) < 8*b.M) hx,
    b.g_small h.small,mul_le_mul_of_nonneg_left hh.le hm.le,sq_pos_of_pos hm]

theorem eta_bounds {b : Params} (h : b.Last) (hg : 4*b.M^2 < 11*b.g*b.n) :
    (b.ell/b.M)/(1+4*(b.n/b.M)) ≤ b.η₇ ∧ b.η₇ ≤ (b.ell/b.M)/(4/3+b.n/b.M) := by
  have hm := b.M_pos
  have hd := b.D_pos
  have hn := b.n_pos
  have he := b.ell_pos
  have h₀ : b.g ≤ b.m := by unfold m; linarith only [b.hμ,b.hν]
  have h₁ := (h.large hg).1
  have h₂ : b.D ≤ b.m*(b.M+4*b.n) := by
    rw [b.D_id]
    linarith only [mul_le_mul_of_nonneg_left b.k_upper b.hg,
      mul_lt_mul_of_pos_right h₁ hn,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ b.M+4*b.n)]
  have h₃ : b.m*(4/3*b.M+b.n) ≤ b.D := by
    apply le_trans _ h.small.le
    rw [b.C_id]
    exact mul_le_mul_of_nonneg_left (by linarith) b.m_pos.le
  unfold η₇
  constructor
  · rw [div_le_div_iff₀ (by positivity) hd]
    field_simp
    linarith only [h₂]
  · rw [div_le_div_iff₀ hd (by positivity)]
    field_simp
    linarith only [h₃]

theorem q_bounds {b : Params} (h : b.Last) :
    (b.B/b.M)*(b.n/b.M+b.h₇/b.M)/((b.h₇/b.M)*(1+2*(b.n/b.M))) ≤ b.q₇ ∧
    b.q₇ ≤ b.B/b.M/(b.h₇/b.M) := by
  have hm := b.M_pos
  have hb := b.B_pos
  have hn := b.n_pos
  have hd := b.D_pos
  have hh := hm.trans h.height.1
  have he : b.q₇ = b.B*(b.M*b.n+b.g*b.h₇)/(b.h₇*b.D) := by
    unfold q₇
    rw [b.Mn,div_eq_div_iff hd.ne' (mul_pos hh hd).ne']
    linear_combination b.B*b.a*b.B*b.D*h.inv_height
  rw [he]
  have hsmall : (b.n+b.h₇)*b.D ≤ (b.M+2*b.n)*(b.M*b.n+b.g*b.h₇) := by
    rw [b.D_id]
    have hg := b.gM h.small
    linarith only [mul_pos (mul_pos hn (sub_pos.mpr hg))
      (sub_pos.mpr (h.height.2.trans_le b.k_upper)),
      mul_nonneg (mul_nonneg b.hg (sub_nonneg.mpr b.k_upper)) (add_pos hn hh).le]
  have hbig : b.M*b.n+b.g*b.h₇ ≤ b.D := by
    rw [b.D_id]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.height.2.le b.hg)
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    field_simp
    linarith only [hsmall]
  · field_simp
    linarith only [hbig]

theorem good₇ {b : Params} (h : b.Last) (hg : 4*b.M^2 < 11*b.g*b.n) :
    (normal b.σ₇ b.H₇ b.η₇ b.q₇).Good := by
  have hm := b.M_pos
  have he := b.ell_pos
  have hh := hm.trans h.height.1
  have hn : 1/2 ≤ b.n/b.M := (le_div_iff₀ hm).mpr (by linarith only [(h.large hg).2])
  have hu : b.n/b.M ≤ 1 := (div_le_one hm).mpr b.nM
  have hb : b.B/b.M = b.n/b.M ∨ b.B/b.M = 1 := by
    rcases le_total b.B b.a with h'|h'
    · left; unfold n; rw [min_eq_right h']
    · right; exact (div_eq_one_iff_eq hm.ne').mpr (max_eq_right h').symm
  have h₁ : 1 ≤ b.h₇/b.M := (one_le_div hm).mpr h.height.1.le
  have h₂ : b.h₇/b.M ≤ 1+b.n/b.M := by
    field_simp
    linarith only [h.height.2,b.k_upper]
  have hU : b.h₇/b.M*(b.ell/b.M) = b.h₇/b.M*(1+b.n/b.M)-b.n/b.M := by
    field_simp
    rw [b.ell_id]
    unfold s₆
    linear_combination -b.M*b.n*h.inv_height
  have hs : b.σ₇ = b.B/b.M/(b.h₇/b.M) := by
    unfold σ₇
    field_simp
    linear_combination b.B*h.inv_height
  have hH : b.H₇ = b.B/b.M/(b.ell/b.M) := by unfold H₇; field_simp
  rw [hs,hH]
  exact four_forms hn hu hb h₁ h₂ (div_pos he hm) hU
    (h.eta_bounds hg).1 (h.eta_bounds hg).2 h.q_bounds.1 h.q_bounds.2
end Last
end SAIRS.Params
end

noncomputable section
namespace SAIRS.Certificate

/-- Bound the nonquadratic remainder by one of four simple expressions. -/
theorem remainder (Y Z W u : ℝ) (hY : 0 < Y) (hZ : 0 < Z)
    (hu : 0 < u) (hw : -W ≤ u) :
    let e := Y-Z
    let z := Z-1
    let rem := u*e^2/(Y*Z)-W*e/Y
    0 ≤ rem ∨ -W*e ≤ rem ∨ W*z ≤ rem ∨ -W*(z+e) ≤ rem := by
  dsimp only
  have h0 : -W*(Y-Z)/Y ≤ u*(Y-Z)^2/(Y*Z)-W*(Y-Z)/Y := by
    rw [neg_mul,neg_div]
    linarith only [div_nonneg (mul_nonneg hu.le (sq_nonneg (Y-Z))) (mul_pos hY hZ).le]
  have h1 : -W*(Y-Z)/Z ≤ u*(Y-Z)^2/(Y*Z)-W*(Y-Z)/Y := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (Y-Z))]
  rcases le_or_gt (W*(Y-Z)) 0 with hn|hp
  · left
    apply le_trans _ h0
    rw [neg_mul]
    exact div_nonneg (neg_nonneg.mpr hn) hY.le
  right
  rcases le_total Z Y with h|h
  · have hw' : 0 < W := pos_of_mul_pos_left hp (sub_nonneg.mpr h)
    rcases le_total 1 Y with h'|h'
    · left
      apply le_trans _ h0
      rw [le_div_iff₀ hY,neg_mul]
      linarith only [mul_le_mul_of_nonneg_left h' hp.le]
    · right; left
      apply le_trans _ h0
      rw [le_div_iff₀ hY]
      linarith only [mul_nonneg (mul_pos hw' hZ).le (sub_nonneg.mpr h')]
  · have hw' : W < 0 := by
      by_contra! hh
      exact (not_le.mpr hp) (mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h))
    rcases le_total 1 Z with h'|h'
    · left
      apply le_trans _ h1
      rw [le_div_iff₀ hZ,neg_mul]
      linarith only [mul_le_mul_of_nonneg_left h' hp.le]
    · right; right
      apply le_trans _ h1
      rw [le_div_iff₀ hZ]
      linarith only [mul_nonneg (mul_pos (neg_pos.mpr hw') hY).le (sub_nonneg.mpr h')]

def quadratic (σ H η q W z e : ℝ) := W^2+η*z^2+η*H*q*e^2+
  (1+η-3/4)*W*z+(q+η*H-3*σ/4)*W*e+η*H/2*e*z
def decrease (σ H η q Y Z W u : ℝ) :=
  quadratic σ H η q W (Z-1) (Y-Z)+3*(1-σ)/4*(u*(Y-Z)^2/(Y*Z)-W*(Y-Z)/Y)

theorem decay_pos {σ H η q Y Z W u : ℝ} (h : (normal σ H η q).Good)
    (hs : 0 ≤ 1-σ) (hY : 0 < Y) (hZ : 0 < Z) (hu : 0 < u) (hw : -W ≤ u)
    (hoff : W ≠ 0 ∨ Z-1 ≠ 0 ∨ Y-Z ≠ 0) :
    0 < decrease σ H η q Y Z W u := by
  obtain ⟨h1,h2,h3,h4⟩ := h _ _ _ hoff
  simp only [normal,Mat.form] at h1 h2 h3 h4
  have hn : 0 ≤ 3*(1-σ)/4 := by positivity
  unfold decrease quadratic
  rcases remainder Y Z W u hY hZ hu hw with h0|h0|h0|h0
  · linarith only [h1,mul_le_mul_of_nonneg_left h0 hn]
  · linarith only [h2,mul_le_mul_of_nonneg_left h0 hn]
  · linarith only [h3,mul_le_mul_of_nonneg_left h0 hn]
  · linarith only [h4,mul_le_mul_of_nonneg_left h0 hn]

theorem decay_zero {σ H η q Y Z W u : ℝ} (h : (normal σ H η q).Good)
    (hs : 0 ≤ 1-σ) (hY : 0 < Y) (hZ : 0 < Z) (hu : 0 < u) (hw : -W ≤ u) :
    0 ≤ decrease σ H η q Y Z W u ∧ (decrease σ H η q Y Z W u = 0 → Y-Z = 0) := by
  by_cases hoff : W ≠ 0 ∨ Z-1 ≠ 0 ∨ Y-Z ≠ 0
  · have hp := decay_pos h hs hY hZ hu hw hoff
    exact ⟨hp.le,fun he => (hp.ne' he).elim⟩
  push Not at hoff
  exact ⟨by simp [decrease,quadratic,hoff.1,hoff.2.1,hoff.2.2],fun _ => hoff.2.2⟩

theorem change_balance {a B m σ H η q Y Z W u F : ℝ}
    (ha : 0 < a) (hb : 0 < B) (hm : 0 < m) (hy : 0 < Y) (hz : 0 < Z) (hu : 0 < u)
    (hf : F = W+η*((Z-1)+H*(Y-Z))) :
    3/4*u*((1-1/Y)*(a*(W/u*(Z+σ*(Y-Z))-(1-σ)*(Y-Z)))+
      a*(1-σ)/B*((1-1/Z)*(B*(Y-Z))))+
      a/(2*m)*(2*F*(-m*(W+(Z-1)+q*(Y-Z))))+
      a/(2*B)*η*(q+H/2)*(2*(Z-1)*(B*(Y-Z))) =
    -a*decrease σ H η q Y Z W u := by
  rw [hf]
  unfold decrease quadratic
  field_simp
  ring
end SAIRS.Certificate
end

noncomputable section
open Set Filter Topology LongTime Real SAIRS.Certificate
namespace SAIRS.Params

def u₇ (b : Params) := b.a*b.B/b.L
def y₇ (b : Params) (x : State) := x.2.1/b.Ae
def z₇ (b : Params) (x : State) := x.2.2/b.Ie
def w₇ (b : Params) (x : State) := b.P/b.L*(x.1-b.Se)
def F₇ (b : Params) (x : State) := -b.P/(b.α*b.L)*(b.U x-b.ell*b.z x)
def V₇ (b : Params) (x : State) :=
  3/4*b.u₇*(ent 1 (b.y₇ x)+b.a*(1-b.σ₇)/b.B*ent 1 (b.z₇ x))+
  b.a/(2*b.m)*b.F₇ x^2+b.a/(2*b.B)*b.η₇*(b.q₇+b.H₇/2)*(b.z₇ x-1)^2
def loss₇ (b : Params) (x : State) :=
  decrease b.σ₇ b.H₇ b.η₇ b.q₇ (b.y₇ x) (b.z₇ x) (b.w₇ x) b.u₇

theorem u₇_pos (b : Params) (hr : 1 < b.R₀) : 0 < b.u₇ := div_pos (mul_pos b.a_pos b.B_pos) (b.L_pos hr)

theorem velocity₇ (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.dI x/b.Ie = b.B*(b.y₇ x-b.z₇ x) := by
  have ha := b.Ae_pos hr
  have hi := b.Ie_pos hr
  have hs : b.α*b.Ae-b.B*b.Ie = 0 := b.eqm_stat.2.2
  unfold dI y₇ z₇
  field_simp
  linear_combination x.2.1*hs

theorem A_balance (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.dA x/b.Ae = b.a*(b.w₇ x/b.u₇*(b.z₇ x+b.σ₇*(b.y₇ x-b.z₇ x))-
      (1-b.σ₇)*(b.y₇ x-b.z₇ x)) := by
  have ha := b.Ae_pos hr
  have hi := b.Ie_pos hr
  have hs := b.Se_pos
  have hl := b.L_pos hr
  have hp := b.P_pos
  have h1 : b.w₇ x/b.u₇ = x.1/b.Se-1 := by
    unfold w₇ u₇ Se
    have hA := b.a_pos
    have hB := b.B_pos
    field_simp
  have h2 : b.p*b.Se = b.a*b.σ₇ := by unfold Se σ₇ ι; ring
  have h3 : b.q*b.Ie*b.Se = b.a*(1-b.σ₇)*b.Ae := by
    have h : (b.p*b.Ae+b.q*b.Ie)*b.Se-b.a*b.Ae = 0 := b.eqm_stat.2.1
    linear_combination h - b.Ae*h2
  rw [h1]
  unfold dA forceAt force z₇ y₇
  field_simp
  linear_combination x.1*x.2.1*b.Ie*h2+x.1*x.2.2*h3

theorem rewrite₇ (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.z₇ x-1 = b.z x/b.Ie ∧ b.y₇ x-b.z₇ x = b.dI x/(b.Ie*b.B) := by
  have hi := b.Ie_pos hr
  constructor
  · unfold z₇ z
    field_simp
  · have hv := b.velocity₇ hr x
    rw [eq_div_iff (mul_pos hi b.B_pos).ne']
    rw [div_eq_iff hi.ne'] at hv
    rw [hv]; ring

theorem bridge₇ (b : Params) (hr : 1 < b.R₀) (x : State) :
    b.F₇ x = b.w₇ x+b.η₇*((b.z₇ x-1)+b.H₇*(b.y₇ x-b.z₇ x)) := by
  rw [(b.rewrite₇ hr x).1,(b.rewrite₇ hr x).2]
  have hp := b.P_pos
  have hl := b.L_pos hr
  have ha := b.hα
  have hm := b.m_pos
  have hd := b.D_pos
  have he := b.ell_pos
  have hb := b.B_pos
  unfold F₇ U w₇ η₇ H₇ Ie
  field_simp
  ring

theorem F_balance (b : Params) (hr : 1 < b.R₀) (x : State) :
    -b.P/(b.α*b.L)*(b.dU x-b.ell*b.dI x) =
      -b.m*(b.w₇ x+(b.z₇ x-1)+b.q₇*(b.y₇ x-b.z₇ x)) := by
  rw [(b.rewrite₇ hr x).1,(b.rewrite₇ hr x).2]
  have hp := b.P_pos
  have hl := b.L_pos hr
  have ha := b.hα
  have hm := b.m_pos
  have hd := b.D_pos
  have hb := b.B_pos
  have he : b.C-b.ell = b.a*b.B*b.ι+b.g := by unfold C ell Se ι; ring
  unfold dU U j w₇ q₇ Ie
  field_simp
  linear_combination -b.dI x*he

private theorem entropy_deriv₇ {f : ℝ → ℝ} {t d : ℝ}
    (hd : HasDerivAt f d t) (hf : 0 < f t) :
    HasDerivAt (fun s => ent 1 (f s)) ((1-1/f t)*d) t := by
  refine (hd.sub ((hd.log hf.ne').const_mul 1)).congr_deriv ?_
  ring

theorem deriv₇ (b : Params) (hr : 1 < b.R₀) {y : ℝ → State} (w : b.Flow y)
    (t : ℝ) (ht : 0 < t) (hi : inside (y t)) :
    HasDerivAt (fun s => b.V₇ (y s)) (-b.a*b.loss₇ (y t)) t := by
  have hy : 0 < b.y₇ (y t) := div_pos hi.2.1 (b.Ae_pos hr)
  have hz : 0 < b.z₇ (y t) := div_pos hi.2.2 (b.Ie_pos hr)
  have dY : HasDerivAt (fun s => b.y₇ (y s)) _ t :=
    ((w.da t ht).div_const b.Ae).congr_deriv (b.A_balance hr _)
  have dZ : HasDerivAt (fun s => b.z₇ (y s)) _ t :=
    ((w.di t ht).div_const b.Ie).congr_deriv (b.velocity₇ hr _)
  have dF : HasDerivAt (fun s => b.F₇ (y s)) _ t :=
    (((w.DU ht).sub ((w.Dz ht).const_mul b.ell)).const_mul
      (-b.P/(b.α*b.L))).congr_deriv (b.F_balance hr _)
  refine (((((entropy_deriv₇ dY hy).add ((entropy_deriv₇ dZ hz).const_mul
    (b.a*(1-b.σ₇)/b.B))).const_mul (3/4*b.u₇)).add ((dF.pow 2).const_mul (b.a/(2*b.m)))).add
    (((dZ.sub_const 1).pow 2).const_mul (b.a/(2*b.B)*b.η₇*(b.q₇+b.H₇/2)))).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  exact change_balance b.a_pos b.B_pos b.m_pos hy hz (b.u₇_pos hr) (b.bridge₇ hr _)

theorem Last.section_seven {b : Params} (h : b.Last) (hr : 1 < b.R₀)
    (hg : 4*b.M^2 < 11*b.g*b.n) : b.GAS := by
  refine ⟨b.stability hr,fun y w =>
    w.energy_test hr b.V₇ (fun x => -b.a*b.loss₇ x) ?_ (b.deriv₇ hr w) ?_⟩
  · intro x hx
    have hy : 0 < b.y₇ x := div_pos hx.2.1 (b.Ae_pos hr)
    have hz : 0 < b.z₇ x := div_pos hx.2.2 (b.Ie_pos hr)
    have cy : Continuous b.y₇ := by unfold y₇; fun_prop
    have cz : Continuous b.z₇ := by unfold z₇; fun_prop
    have cw : Continuous b.w₇ := by unfold w₇; fun_prop
    have cf : Continuous b.F₇ := by unfold F₇; fun_prop
    unfold V₇ ent loss₇ decrease quadratic
    constructor <;> fun_prop (disch := positivity)
  · intro x hx
    have hy : 0 < b.y₇ x := div_pos hx.2.1 (b.Ae_pos hr)
    have hz : 0 < b.z₇ x := div_pos hx.2.2 (b.Ie_pos hr)
    have hw : -b.w₇ x ≤ b.u₇ := by
      unfold w₇ u₇ Se
      have hp := b.P_pos
      have hl := b.L_pos hr
      field_simp
      linarith only [mul_pos hp hx.1]
    have hs : 0 ≤ 1-b.σ₇ := by
      unfold σ₇ ι
      rw [sub_nonneg,← mul_div_assoc,div_le_one b.P_pos]
      exact le_add_of_nonneg_right (mul_nonneg b.hα.le b.hq)
    obtain ⟨hl,he⟩ := decay_zero (h.good₇ hg) hs hy hz (b.u₇_pos hr) hw
    refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.a_pos.le) hl,?_⟩
    intro h0
    have h1 := he ((mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr b.a_pos.ne'))
    rw [(b.rewrite₇ hr x).2] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right (mul_pos (b.Ie_pos hr) b.B_pos).ne'

end SAIRS.Params
end

noncomputable section
open Set Filter Topology
namespace SAIRS.Params

/-- Equivalence with the formula for R₀ in the question. -/
theorem threshold_formula (b : Params) :
    b.R₀ = (b.p+b.α*b.q/(b.di+b.μ))*(b.g+b.μ)/
      ((b.α+b.da+b.μ)*(b.ν+b.g+b.μ)) := by
  have hm : b.ν+b.g+b.μ = b.m := by unfold m; ring
  rw [hm]
  change b.P*((b.μ+b.g)/b.m)/(b.a*b.B) = (b.p+b.α*b.q/b.B)*(b.g+b.μ)/(b.a*b.m)
  have ha := b.a_pos
  have hb := b.B_pos
  have hm' := b.m_pos
  unfold P
  field_simp
  ring

/-- All rate cases. The proof has no hypotheses on the ordering of the
transmission rates or the sizes of any rates relative to the recovery rates. -/
theorem global_stability (b : Params) (hr : 1 < b.R₀) : b.GAS := by
  rcases b.hq.eq_or_lt with hq|hq
  · exact b.section_four hr (Or.inr hq.symm)
  rcases le_or_gt b.P (b.p*b.a) with ha|ha
  · exact b.section_four hr (Or.inl ha)
  rcases le_or_gt b.D (b.m*b.C) with hm|hm
  · exact b.section_five hr ha.le hm
  rcases le_or_gt b.p b.q with hp|hp
  · let model : Model := ⟨b,hp,b.high_M hq ha,b.gM hm⟩
    exact model.global_stability hr
  have h : b.Last := ⟨ha,hm,hp,hq⟩
  rcases le_or_gt (11*b.g*b.n) (4*b.M^2) with hg|hg
  · exact h.section_six hr hg
  · exact h.section_seven hr hg

/-- Limits for simplex trajectories in the four original coordinates. -/
theorem four_limits (b : Params) {S A I R : ℝ → ℝ} (h : 1 < b.R₀)
    (sys : ∀ t > 0, b.SolvesAt S A I R t)
    (hc : ContinuousWithinAt (fun t => (S t,A t,I t)) (Ici 0) 0)
    (hs : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ 0 ≤ R t ∧ S t+A t+I t+R t = 1)
    (h0 : 0 < A 0 + I 0) (seed : b.q = 0 → 0 < A 0) :
    Tendsto S atTop (𝓝 b.Se) ∧ Tendsto A atTop (𝓝 b.Ae) ∧
    Tendsto I atTop (𝓝 b.Ie) ∧ Tendsto R atTop (𝓝 (1-(b.Se+b.Ae+b.Ie))) := by
  have hmem : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ S t + A t + I t ≤ 1 := by
    intro t ht
    obtain ⟨hs',ha,hi,hr,htot⟩ := hs t ht
    exact ⟨hs',ha,hi,by linarith only [hr,htot]⟩
  have hl := (b.global_stability h).2 _ (b.flow_of_solves sys hc hmem h0 seed)
  refine ⟨hl.fst_nhds,hl.snd_nhds.fst_nhds,hl.snd_nhds.snd_nhds,?_⟩
  have hr : Tendsto (fun t => 1-(S t+A t+I t)) atTop (𝓝 (1-(b.Se+b.Ae+b.Ie))) :=
    tendsto_const_nhds.sub ((hl.fst_nhds.add hl.snd_nhds.fst_nhds).add hl.snd_nhds.snd_nhds)
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  linarith only [(sys t ht).total]
end SAIRS.Params
end

noncomputable section
open Set Filter Topology LongTime Real Metric
open scoped NNReal

namespace SAIRS

/-- A bounded Lipschitz field has a full solution. Picard–Lindelöf on
each finite interval gives the patches. Uniqueness makes them agree. -/
theorem bounded_solution {f : State → State} {K L : ℝ≥0} (hl : LipschitzWith K f)
    (hb : ∀ x, ‖f x‖ ≤ L) (x : State) :
    ∃ y : ℝ → State, y 0 = x ∧ ∀ t, HasDerivAt y (f (y t)) t := by
  let r := fun t : ℝ => |t|+1
  have hr (t : ℝ) : 0 < r t := by unfold r; positivity
  have patches (t : ℝ) : ∃ y : ℝ → State, y 0 = x ∧
      ∀ s ∈ Ioo (-(r t)) (r t), HasDerivAt y (f (y s)) s := by
    let k : Icc (-(r t)) (r t) := ⟨0,neg_nonpos.mpr (hr t).le,(hr t).le⟩
    let a : ℝ≥0 := ⟨L*r t,mul_nonneg L.coe_nonneg (hr t).le⟩
    have hp : IsPicardLindelof (fun _ => f) k x a 0 L K := by
      refine ⟨fun _ _ => hl.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ z _ => hb z,?_⟩
      simp [k,a]
      exact le_rfl
    obtain ⟨y,hy,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨y,hy,fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)⟩
  choose g hg hd using patches
  refine ⟨fun t => g t t,hg 0,?_⟩
  have hit (t : ℝ) : t ∈ Ioo (-(r t)) (r t) :=
    abs_lt.mp (lt_add_one |t|)
  intro t
  have he : (fun s => g s s) =ᶠ[𝓝 t] g t := by
    filter_upwards [Ioo_mem_nhds (hit t).1 (hit t).2] with s hs
    have hu := hr s
    have hv := hr t
    let R := min (r s) (r t)
    have hp := lt_min hu hv
    have sub₁ : Ioo (-R) R ⊆ Ioo (-(r s)) (r s) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have sub₂ : Ioo (-R) R ⊆ Ioo (-(r t)) (r t) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have eq := ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
      (f := g s) (g := g t) (fun _ _ => hl.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-R) R from ⟨neg_neg_of_pos hp,hp⟩)
      (fun u hu => ⟨hd s u (sub₁ hu),mem_univ _⟩) (fun u hu => ⟨hd t u (sub₂ hu),mem_univ _⟩)
      ((hg s).trans (hg t).symm)
    exact eq (abs_lt.mp (lt_min (abs_lt.mpr (hit s)) (abs_lt.mpr hs)))
  exact (hd t t (hit t)).congr_of_eventuallyEq he

theorem nonneg_invariant {f d : ℝ → ℝ} (h₀ : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (d t) t) (hs : ∀ t, f t ≤ 0 → 0 ≤ d t) :
    ∀ t ≥ 0, 0 ≤ f t := by
  intro t ht
  by_contra! hn
  let ε := -f t/(t+1)
  have hp : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  have h := barrier (T := 0) (ε := 0) (f := fun t => f t+ε*t) (d := fun t => d t+ε)
    (fun s _ => ((hd s).add ((hasDerivAt_id' s).const_mul ε)).congr_deriv (by ring))
    (fun s h0 h1 => add_pos_of_nonneg_of_pos (hs s (by linarith only [h1,mul_nonneg hp.le h0])) hp)
    t ht
  rw [mul_zero,add_zero,min_eq_right h₀] at h
  have eq : ε*(t+1) = -f t := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,h,hp]

abbrev State4 := ℝ × ℝ × ℝ × ℝ
def clip (x : ℝ) := min 1 (max 0 x)
def capped (x : State) : State4 := (clip x.1,clip x.2.1,clip x.2.2,clip (rest x))
def cube : Set State4 := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1

theorem compact_cube : IsCompact cube :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem capped_mem (x : State) : capped x ∈ cube := by
  exact ⟨clip_mem _,clip_mem _,clip_mem _,clip_mem _⟩

theorem capped_lipschitz : ∃ K, LipschitzWith K capped := by
  have hl {f : State → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :=
    (LipschitzWith.const (1 : ℝ)).min ((LipschitzWith.const 0).max hf)
  have a : LipschitzWith 1 (fun x : State => x.1) := LipschitzWith.prod_fst
  have e : LipschitzWith (1*1) (fun x : State => x.2.1) :=
    LipschitzWith.prod_fst.comp LipschitzWith.prod_snd
  have i : LipschitzWith (1*1) (fun x : State => x.2.2) :=
    LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
  have r := (LipschitzWith.const 1).sub ((a.add e).add i)
  exact ⟨_,(hl a).prodMk ((hl e).prodMk ((hl i).prodMk (hl r)))⟩

namespace Params

def flux (b : Params) (w : State4) : State :=
  (b.μ*(w.2.1+w.2.2.1+w.2.2.2)+b.g*w.2.2.2-(b.ν+b.force w.2.1 w.2.2.1)*w.1,
   b.force w.2.1 w.2.2.1*w.1-b.a*w.2.1, b.α*w.2.1-b.B*w.2.2.1)
def extended (b : Params) := b.flux ∘ capped

theorem smooth (b : Params) : ContDiff ℝ 1 b.flux := by unfold flux force; fun_prop

theorem global_lipschitz (b : Params) : ∃ K, LipschitzWith K b.extended := by
  obtain ⟨K,hK⟩ := b.smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (show Convex ℝ cube from (convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod (convex_Icc _ _)))) compact_cube
  obtain ⟨C,hC⟩ := capped_lipschitz
  exact ⟨_,lipschitzOnWith_univ.mp (hK.comp hC.lipschitzOnWith (fun x _ => capped_mem x))⟩

theorem extended_solution (b : Params) (x : State) :
    ∃ y : ℝ → State, y 0 = x ∧ ∀ t, HasDerivAt y (b.extended (y t)) t := by
  obtain ⟨K,hK⟩ := b.global_lipschitz
  obtain ⟨C,hC⟩ := compact_cube.exists_bound_of_continuousOn
    b.smooth.continuous.continuousOn
  exact bounded_solution (L := ⟨max 0 C,le_max_left _ _⟩) hK
    (fun u => (hC _ (capped_mem u)).trans (le_max_right _ _)) x

end Params
end SAIRS
end

noncomputable section
open Set Filter Topology LongTime Real Metric
open scoped NNReal

namespace SAIRS

theorem clip_zero {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  simp [clip,max_eq_left hx]

theorem clip_id {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : clip x = x :=
  (congrArg (min (1 : ℝ)) (max_eq_right hx)).trans (min_eq_right hx')

theorem project {y : ℝ → State} {t : ℝ} {v : State} (hd : HasDerivAt y v t) :
    HasDerivAt (fun s => (y s).1) v.1 t ∧
    HasDerivAt (fun s => (y s).2.1) v.2.1 t ∧
    HasDerivAt (fun s => (y s).2.2) v.2.2 t ∧
    HasDerivAt (fun s => rest (y s)) (-(v.1+v.2.1+v.2.2)) t := by
  have h₁ := hasFDerivAt_fst.comp_hasDerivAt t hd
  have h₂ := hasFDerivAt_snd.comp_hasDerivAt t hd
  have ha := hasFDerivAt_fst.comp_hasDerivAt t h₂
  have hi := hasFDerivAt_snd.comp_hasDerivAt t h₂
  exact ⟨h₁,ha,hi,((h₁.add ha).add hi).const_sub 1⟩

namespace Params

theorem extend_eq (b : Params) {x : State} (hx : x ∈ simplex) : b.extended x = b.field x := by
  obtain ⟨hs,ha,hi,hr⟩ := hx
  have he : x.1+x.2.1+x.2.2+rest x = 1 := by unfold rest; ring
  have cap : capped x = (x.1,x.2.1,x.2.2,rest x) := by
    unfold capped
    rw [clip_id hs (by linarith),clip_id ha (by linarith),clip_id hi (by linarith),
      clip_id hr (by linarith)]
  unfold extended
  rw [Function.comp_apply,cap]
  simp only [flux,field,dS,dA,dI,forceAt,Prod.mk.injEq]
  simpa only [and_true] using (show b.μ*(x.2.1+x.2.2+rest x)+b.g*rest x-(b.ν+b.force x.2.1 x.2.2)*x.1 = b.μ+b.g*rest x-(b.μ+b.ν+b.force x.2.1 x.2.2)*x.1 by linear_combination b.μ*he)

theorem inward (b : Params) (x : State) :
    (x.1 ≤ 0 → 0 ≤ (b.extended x).1) ∧
    (x.2.1 ≤ 0 → 0 ≤ (b.extended x).2.1) ∧
    (x.2.2 ≤ 0 → 0 ≤ (b.extended x).2.2) ∧
    (rest x ≤ 0 → 0 ≤ -((b.extended x).1+(b.extended x).2.1+(b.extended x).2.2)) := by
  have hs := (clip_mem x.1).1
  have ha := (clip_mem x.2.1).1
  have hi := (clip_mem x.2.2).1
  have hr := (clip_mem (rest x)).1
  have hg := b.hg
  have hm := b.hμ
  have hα := b.hα
  have hp := b.hp
  have hq := b.hq
  simp only [extended,Function.comp_apply,flux,capped,force]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [clip_zero h,mul_zero,sub_zero]
    positivity
  · rw [clip_zero h,mul_zero,zero_add,mul_zero,sub_zero]
    positivity
  · rw [clip_zero h,mul_zero,sub_zero]
    positivity
  · rw [clip_zero h]
    unfold a B
    linarith only [mul_nonneg b.hda ha,mul_nonneg b.hdi hi,mul_nonneg b.hν hs]

theorem invariant (b : Params) {y : ℝ → State} (hy : y 0 ∈ simplex)
    (hd : ∀ t, HasDerivAt y (b.extended (y t)) t) : ∀ t ≥ 0, y t ∈ simplex := by
  intro t ht
  obtain ⟨hs,ha,hi,hr⟩ := hy
  exact ⟨nonneg_invariant (f := fun t => (y t).1) hs (fun u => (project (hd u)).1)
      (fun u => (b.inward (y u)).1) t ht,
    nonneg_invariant (f := fun t => (y t).2.1) ha (fun u => (project (hd u)).2.1)
      (fun u => (b.inward (y u)).2.1) t ht,
    nonneg_invariant (f := fun t => (y t).2.2) hi (fun u => (project (hd u)).2.2.1)
      (fun u => (b.inward (y u)).2.2.1) t ht,
    nonneg_invariant (f := fun t => rest (y t)) hr (fun u => (project (hd u)).2.2.2)
      (fun u => (b.inward (y u)).2.2.2) t ht⟩

/-- Every admissible initial point has a solution for all positive time.
The chosen representative also satisfies the differential equation at zero. -/
theorem exists_flow (b : Params) {x : State} (hx : x ∈ simplex) (h : 0 < x.2.1+x.2.2)
    (seed : b.q = 0 → 0 < x.2.1) :
    ∃ y, b.Flow y ∧ y 0 = x ∧ ∀ t ≥ 0, HasDerivAt y (b.field (y t)) t := by
  obtain ⟨y,hy,hd⟩ := b.extended_solution x
  have hi := b.invariant (hy.symm ▸ hx : y 0 ∈ simplex) hd
  have he (t : ℝ) (ht : 0 ≤ t) : HasDerivAt y (b.field (y t)) t := by
    rw [← b.extend_eq (hi t ht)]
    exact hd t
  refine ⟨y,⟨hi,by rwa [hy],by rwa [hy],(hd 0).continuousAt.continuousWithinAt,?_,?_,?_⟩,hy,he⟩
  · exact fun t ht => (project (he t ht.le)).1
  · exact fun t ht => (project (he t ht.le)).2.1
  · exact fun t ht => (project (he t ht.le)).2.2.1

theorem Flow.right_deriv {b : Params} {y : ℝ → State} (w : b.Flow y)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt y (b.field (y t)) (Ici t) t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun u hu => (w.deriv hu).differentiableAt.differentiableWithinAt)
      (w.cont.mono Ioi_subset_Ici_self) self_mem_nhdsWithin
    have hl : Tendsto (fun s => b.field (y s)) (𝓝[>] 0) (𝓝 (b.field (y 0))) :=
      b.contField.continuousAt.tendsto.comp (w.cont.mono Ioi_subset_Ici_self)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (w.deriv hs).deriv.symm
  · exact (w.deriv he).hasDerivWithinAt

theorem unique_flow (b : Params) {y v : ℝ → State} (w : b.Flow y) (u : b.Flow v)
    (he : y 0 = v 0) : EqOn y v (Ici 0) := by
  obtain ⟨K,hK⟩ := b.global_lipschitz
  intro t ht
  have hd {x : ℝ → State} (a : b.Flow x) (s : ℝ) (hs : s ∈ Ico 0 t) :
      HasDerivWithinAt x (b.extended (x s)) (Ici s) s := by
    rw [b.extend_eq (a.phy s hs.1)]
    exact a.right_deriv hs.1
  exact ODE_solution_unique (v := fun _ => b.extended) (fun _ => hK)
    (w.continuous.mono Icc_subset_Ici_self) (hd w)
    (u.continuous.mono Icc_subset_Ici_self) (hd u) he (right_mem_Icc.mpr ht)
end Params
end SAIRS
end

noncomputable section
open Set Filter Topology Real Metric
namespace SAIRS

/-- The domain of the endemic stability assertion, in the order S,A,I,R. -/
def admissible (x : State4) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  x.1+x.2.1+x.2.2.1+x.2.2.2 = 1 ∧ 0 < x.2.1+x.2.2.1

def dropR (x : State4) : State := (x.1,x.2.1,x.2.2.1)
def addR (x : State) : State4 := (x.1,x.2.1,x.2.2,rest x)

@[fun_prop] theorem contDrop : Continuous dropR := by unfold dropR; fun_prop
@[fun_prop] theorem contAdd : Continuous addR := by unfold addR rest; fun_prop

theorem to_three {x : State4} (h : admissible x) :
    dropR x ∈ simplex ∧ 0 < (dropR x).2.1+(dropR x).2.2 ∧ addR (dropR x) = x := by
  obtain ⟨hs,ha,hi,hr,he,hl⟩ := h
  have hrest : rest (dropR x) = x.2.2.2 := by simp only [rest,dropR]; linarith only [he]
  exact ⟨⟨hs,ha,hi,hr.trans_eq hrest.symm⟩,hl,Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hrest))⟩

theorem to_four {x : State} (hx : x ∈ simplex) (h : 0 < x.2.1+x.2.2) :
    admissible (addR x) := by
  exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,by simp only [addR,rest]; ring,h⟩

namespace Params

/-- The four original equations, with no coordinate dropped. -/
def rhs (b : Params) (x : State4) : State4 :=
  let S := x.1
  let A := x.2.1
  let I := x.2.2.1
  let R := x.2.2.2
  (b.μ-(b.p*A+b.q*I)*S-(b.μ+b.ν)*S+b.g*R,
   (b.p*A+b.q*I)*S-(b.α+b.da+b.μ)*A,
   b.α*A-(b.di+b.μ)*I,
   b.da*A+b.di*I+b.ν*S-(b.g+b.μ)*R)

/-- No trajectory constraints are built into the solution definition. -/
def Solution (b : Params) (y : ℝ → State4) : Prop :=
  ContinuousOn y (Ici 0) ∧ ∀ t > 0, HasDerivAt y (b.rhs (y t)) t

theorem rhs_eq (b : Params) (x : State) :
    b.rhs (addR x) = (b.dS x,b.dA x,b.dI x,-(b.dS x+b.dA x+b.dI x)) := by
  simp only [rhs,addR,rest,dS,dA,dI,forceAt,force,a,B,Prod.mk.injEq]
  constructor <;> first | ring1 | exact ⟨trivial,trivial,by ring⟩

theorem lift_solution (b : Params) {y : ℝ → State} (w : b.Flow y) : b.Solution (addR ∘ y) := by
  refine ⟨contAdd.comp_continuousOn w.continuous,?_⟩
  intro t ht
  obtain ⟨hs,ha,hi,hr⟩ := project (w.deriv ht)
  rw [Function.comp_apply,b.rhs_eq]
  exact hs.prodMk (ha.prodMk (hi.prodMk hr))

theorem rhs_smooth (b : Params) : ContDiff ℝ 1 b.rhs := by unfold rhs; fun_prop

/-- A finite solution segment can be compared with the global solution
without assuming any bound or sign condition along the segment. -/
theorem unique_segment (b : Params) {f g : ℝ → State4} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hdf : ∀ t ∈ Ioo 0 T, HasDerivAt f (b.rhs (f t)) t)
    (hg : ContinuousOn g (Icc 0 T)) (hdg : ∀ t ∈ Ioo 0 T, HasDerivAt g (b.rhs (g t)) t)
    (he : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  have right {y : ℝ → State4} (hy : ContinuousOn y (Icc 0 T))
      (hd : ∀ t ∈ Ioo 0 T, HasDerivAt y (b.rhs (y t)) t)
      (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt y (b.rhs (y u)) (Ici u) u := by
    rcases hu.1.eq_or_lt with h|h
    · subst u
      have hp : 0 < T := hu.2
      have hmem : Ioo 0 T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hp
      have hc := (hy 0 (left_mem_Icc.mpr hp.le)).mono Ioo_subset_Icc_self
      apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 T)
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) hc hmem
      have ht : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
        hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))
      apply (b.rhs_smooth.continuous.continuousAt.tendsto.comp ht).congr'
      filter_upwards [hmem] with t h
      exact (hd t h).deriv.symm
    · exact (hd u ⟨h,hu.2⟩).hasDerivWithinAt
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨K,hK⟩ := b.rhs_smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : State4) (max a c)) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => b.rhs)
    (s := fun _ => closedBall 0 (max a c)) (fun _ _ => hK)
    hf (right hf hdf) (fun t ht => by
      rw [mem_closedBall,dist_zero_right]
      exact le_max_of_le_left (ha t (Ico_subset_Icc_self ht)))
    hg (right hg hdg) (fun t ht => by
      rw [mem_closedBall,dist_zero_right]
      exact le_max_of_le_right (hc t (Ico_subset_Icc_self ht))) he

theorem solution_unique (b : Params) {f g : ℝ → State4} (hf : b.Solution f) (hg : b.Solution g)
    (he : f 0 = g 0) : EqOn f g (Ici 0) := by
  intro t ht
  exact b.unique_segment (T := t) (hf.1.mono Icc_subset_Ici_self)
    (fun u hu => hf.2 u hu.1) (hg.1.mono Icc_subset_Ici_self)
    (fun u hu => hg.2 u hu.1) he (right_mem_Icc.mpr ht)

def valid (b : Params) (x : State4) : Prop := admissible x ∧ (b.q = 0 → 0 < x.2.1)

theorem from_initial (b : Params) {x : State4} (h : b.valid x) :
    ∃ y, b.Flow y ∧ addR (y 0) = x := by
  obtain ⟨hx,hl,he⟩ := to_three h.1
  obtain ⟨y,w,hy,_⟩ := b.exists_flow hx hl h.2
  exact ⟨y,w,by rwa [hy]⟩

theorem representation (b : Params) {f : ℝ → State4} (hf : b.Solution f) (h : b.valid (f 0)) :
    ∃ y, b.Flow y ∧ EqOn f (addR ∘ y) (Ici 0) := by
  obtain ⟨y,w,h0⟩ := b.from_initial h
  exact ⟨y,w,b.solution_unique hf (b.lift_solution w) h0.symm⟩

end Params
end SAIRS
end

noncomputable section
open Set Filter Topology Metric
namespace SAIRS.Params

theorem endemic₄ (b : Params) (hr : 1 < b.R₀) :
    admissible (addR b.eqm) ∧ b.rhs (addR b.eqm) = 0 ∧
    ∀ x, admissible x → b.rhs x = 0 → x = addR b.eqm := by
  obtain ⟨hp,_,ha,hi⟩ := b.equilibrium hr
  obtain ⟨hs,h₁,h₂⟩ := b.eqm_stat
  refine ⟨to_four hp (add_pos ha hi),?_,?_⟩
  · rw [b.rhs_eq,hs,h₁,h₂]
    simp
  intro x hx hstat
  obtain ⟨hy,hl,he⟩ := to_three hx
  have hf : b.field (dropR x) = 0 := by
    have h : b.rhs (addR (dropR x)) = 0 := by rwa [he]
    rw [b.rhs_eq] at h
    exact congrArg dropR h
  have hz : 0 < (dropR x).2.2 := by
    apply hy.2.2.1.lt_of_ne
    intro h0
    have hd : b.dI (dropR x) = 0 := congrArg (fun z : State => z.2.2) hf
    simp only [dI,← h0,add_zero,mul_zero,sub_zero] at hl hd
    exact (mul_pos b.hα hl).ne' hd
  exact he.symm.trans (congrArg addR (b.endemic_unique hz hf))

theorem stable₄ (b : Params) (hr : 1 < b.R₀) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, b.Solution y → b.valid (y 0) →
      dist (y 0) (addR b.eqm) < δ → ∀ t ≥ 0, dist (y t) (addR b.eqm) < ε := by
  intro ε hε
  obtain ⟨r,hr₁,hr₂⟩ := Metric.continuousAt_iff.mp
    (contAdd.continuousAt (x := b.eqm)) ε hε
  obtain ⟨s,hs₁,hs₂⟩ := b.stability hr r hr₁
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (contDrop.continuousAt (x := addR b.eqm)) s hs₁
  refine ⟨δ,hδ,?_⟩
  intro y hy h₀ hdist t ht
  obtain ⟨v,w,he⟩ := b.representation hy h₀
  have hv : dist (v 0) b.eqm < s := by
    have hp := hd hdist
    rw [he (self_mem_Ici)] at hp
    exact hp
  rw [he ht]
  exact hr₂ (hs₂ v w hv t ht)

theorem converges₄ (b : Params) (hr : 1 < b.R₀) {y : ℝ → State4} (hy : b.Solution y)
    (h : b.valid (y 0)) : Tendsto y atTop (𝓝 (addR b.eqm)) := by
  obtain ⟨v,w,he⟩ := b.representation hy h
  refine (contAdd.continuousAt.tendsto.comp ((b.global_stability hr).2 _ w)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (he ht).symm

/-- Every finite forward solution in the original coordinates with admissible
initial point is the restriction of a global solution. -/
theorem continuation (b : Params) {T : ℝ} {f : ℝ → State4} (h : b.valid (f 0))
    (hc : ContinuousOn f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (b.rhs (f t)) t) :
    ∃ g, b.Solution g ∧ g 0 = f 0 ∧ EqOn f g (Icc 0 T) := by
  obtain ⟨y,w,he⟩ := b.from_initial h
  have hv := b.lift_solution w
  exact ⟨_,hv,he,b.unique_segment hc hd (hv.1.mono Icc_subset_Ici_self)
    (fun t ht => hv.2 t ht.1) he.symm⟩

/-- Conjecture 15 for the nonnegative constant rates in Params, with
α, δ_I + μ and γ + μ strictly positive. Initial states need A + I > 0, and also
A > 0 when β_I = 0. At least one transmission rate is positive by the threshold.

The five conclusions are existence and uniqueness of the endemic equilibrium,
existence of solutions, uniqueness for nonnegative time, forward invariance
together with attraction, and Lyapunov stability. The last two use all four
coordinates with the ordinary product topology and max distance. -/
theorem conjecture15 (b : Params)
    (hr : 1 < (b.p+b.α*b.q/(b.di+b.μ))*(b.g+b.μ)/
      ((b.α+b.da+b.μ)*(b.ν+b.g+b.μ))) :
    (admissible (addR b.eqm) ∧ b.rhs (addR b.eqm) = 0 ∧
      ∀ x, admissible x → b.rhs x = 0 → x = addR b.eqm) ∧
    (∀ x, b.valid x → ∃ y, b.Solution y ∧ y 0 = x) ∧
    (∀ y v, b.Solution y → b.Solution v → y 0 = v 0 → EqOn y v (Ici 0)) ∧
    (∀ y, b.Solution y → b.valid (y 0) →
      (∀ t ≥ 0, b.valid (y t)) ∧ Tendsto y atTop (𝓝 (addR b.eqm))) ∧
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, b.Solution y → b.valid (y 0) →
      dist (y 0) (addR b.eqm) < δ → ∀ t ≥ 0, dist (y t) (addR b.eqm) < ε) := by
  rw [← b.threshold_formula] at hr
  refine ⟨b.endemic₄ hr,?_,fun _ _ hy hv => b.solution_unique hy hv,?_,b.stable₄ hr⟩
  · intro x hx
    obtain ⟨y,w,h⟩ := b.from_initial hx
    exact ⟨_,b.lift_solution w,h⟩
  · intro y hy h₀
    refine ⟨?_,b.converges₄ hr hy h₀⟩
    obtain ⟨v,w,he⟩ := b.representation hy h₀
    intro t ht
    rw [he ht]
    exact ⟨to_four (w.phy t ht) (w.live t ht),fun hq => w.positiveA (w.seed hq) t ht⟩

end SAIRS.Params
end

noncomputable section
open Filter Topology Set
namespace SAIRS

/-- Relative interior, in the original four coordinates. -/
def interior₄ (x : State4) : Prop :=
  0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧
  x.1+x.2.1+x.2.2.1+x.2.2.2 = 1

namespace Params
theorem valid_of_interior (b : Params) {x : State4} (h : interior₄ x) : b.valid x := by
  obtain ⟨hs,ha,hi,hr,he⟩ := h
  exact ⟨⟨hs.le,ha.le,hi.le,hr.le,he,add_pos ha hi⟩,fun _ => ha⟩

theorem components (b : Params) {y : ℝ → State4} (w : b.Solution y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (y s).1) (b.rhs (y t)).1 t ∧
    HasDerivAt (fun s => (y s).2.1) (b.rhs (y t)).2.1 t ∧
    HasDerivAt (fun s => (y s).2.2.1) (b.rhs (y t)).2.2.1 t ∧
    HasDerivAt (fun s => (y s).2.2.2) (b.rhs (y t)).2.2.2 t := by
  have d := w.2 t ht
  have h := hasFDerivAt_snd.comp_hasDerivAt t d
  have k := hasFDerivAt_snd.comp_hasDerivAt t h
  have hs := hasFDerivAt_fst.comp_hasDerivAt t d
  have ha := hasFDerivAt_fst.comp_hasDerivAt t h
  have hi := hasFDerivAt_fst.comp_hasDerivAt t k
  have hr := hasFDerivAt_snd.comp_hasDerivAt t k
  exact ⟨hs,ha,hi,hr⟩

/-- Strict positivity at every finite time for strictly positive initial
coordinates. This does not depend on the threshold. -/
theorem strict_forward (b : Params) {y : ℝ → State4} (w : b.Solution y)
    (h : interior₄ (y 0)) (t : ℝ) (ht : 0 ≤ t) : interior₄ (y t) := by
  have hh (s : ℝ) (hs : 0 ≤ s) : admissible (y s) := by
    obtain ⟨v,u,he⟩ := b.representation w (b.valid_of_interior h)
    rw [he hs]
    exact to_four (u.phy s hs) (u.live s hs)
  obtain ⟨hs,ha,hi,hr,_⟩ := h
  refine ⟨?_,?_,?_,?_,(hh t ht).2.2.2.2.1⟩
  · refine stays_positive (d := fun u => (b.rhs (y u)).1) (b.μ+b.ν+b.p+b.q)
      w.1.fst hs (fun _ hu => (b.components w hu).1) ?_ t ht
    intro u hu
    obtain ⟨hS,hA,hI,hR,he,_⟩ := hh u hu.le
    have hp := mul_nonneg b.hp (sub_nonneg.mpr (show (y u).2.1 ≤ 1 by linarith only [he,hS,hI,hR]))
    have hq := mul_nonneg b.hq (sub_nonneg.mpr (show (y u).2.2.1 ≤ 1 by linarith only [he,hS,hA,hR]))
    simp only [rhs]
    linarith only [b.hμ,mul_nonneg b.hg hR,mul_nonneg (add_nonneg hp hq) hS]
  · refine stays_positive (d := fun u => (b.rhs (y u)).2.1) (b.α+b.da+b.μ)
      w.1.snd.fst ha (fun _ hu => (b.components w hu).2.1) ?_ t ht
    intro u hu
    obtain ⟨hS,hA,hI,_⟩ := hh u hu.le
    simp only [rhs]
    linarith only [mul_nonneg (add_nonneg (mul_nonneg b.hp hA) (mul_nonneg b.hq hI)) hS]
  · refine stays_positive (d := fun u => (b.rhs (y u)).2.2.1) (b.di+b.μ)
      w.1.snd.snd.fst hi (fun _ hu => (b.components w hu).2.2.1) ?_ t ht
    intro u hu
    simp only [rhs]
    linarith only [mul_nonneg b.hα.le (hh u hu.le).2.1]
  · refine stays_positive (d := fun u => (b.rhs (y u)).2.2.2) (b.g+b.μ)
      w.1.snd.snd.snd hr (fun _ hu => (b.components w hu).2.2.2) ?_ t ht
    intro u hu
    obtain ⟨hS,hA,hI,_⟩ := hh u hu.le
    simp only [rhs]
    linarith only [mul_nonneg b.hda hA,mul_nonneg b.hdi hI,mul_nonneg b.hν hS]

/-- The fourth coordinate of the endemic point is strictly positive
if any one of the three incoming rates is positive. -/
theorem endemic_interior (b : Params) (hr : 1 < b.R₀)
    (hrate : 0 < b.da + b.di + b.ν) : interior₄ (addR b.eqm) := by
  obtain ⟨_,hs,ha,hi⟩ := b.equilibrium hr
  obtain ⟨⟨_,_,_,hr',he,_⟩,hd,_⟩ := b.endemic₄ hr
  refine ⟨hs,ha,hi,hr'.lt_of_ne ?_,he⟩
  intro h
  have h₄ : b.da*b.Ae + b.di*b.Ie + b.ν*b.Se - (b.g+b.μ)*(addR b.eqm).2.2.2 = 0 :=
    congrArg (fun x : State4 => x.2.2.2) hd
  rw [← h,mul_zero,sub_zero] at h₄
  have hmin : 0 < min b.Se (min b.Ae b.Ie) := lt_min hs (lt_min ha hi)
  have hx := mul_pos hrate hmin
  linarith only [h₄,hx,mul_le_mul_of_nonneg_left (min_le_left b.Se (min b.Ae b.Ie)) b.hν,
    mul_le_mul_of_nonneg_left ((min_le_right b.Se (min b.Ae b.Ie)).trans (min_le_left _ _)) b.hda,
    mul_le_mul_of_nonneg_left ((min_le_right b.Se (min b.Ae b.Ie)).trans (min_le_right _ _)) b.hdi]

end Params
end SAIRS
end

/-! A single theorem with all scalar assumptions visible. No solution
positivity, boundedness or persistence hypothesis appears in the ODE. -/
noncomputable section
open Set Filter Topology
namespace SAIRS

/-- Components are ordered S, A, I, R. -/
def equations (μ ν α γ δA δI βA βI : ℝ) (x : State4) : State4 :=
  let S := x.1
  let A := x.2.1
  let I := x.2.2.1
  let R := x.2.2.2
  (μ - (βA*A + βI*I)*S - (μ+ν)*S + γ*R,
   (βA*A + βI*I)*S - (α+δA+μ)*A,
   α*A - (δI+μ)*I,
   δA*A + δI*I + ν*S - (γ+μ)*R)

def solves (F : State4 → State4) (y : ℝ → State4) : Prop :=
  ContinuousOn y (Ici 0) ∧ ∀ t > 0, HasDerivAt y (F (y t)) t

/-- Relative interior is included. If β_I vanishes, A = 0 is invariant. -/
def domain (βI : ℝ) (x : State4) :=
  admissible x ∧ (βI = 0 → 0 < x.2.1)

/-- Conjecture 15. Besides all strictly positive rates, this allows μ = 0
and either transmission rate to vanish. It specifies precisely when the
fourth coordinate of the endemic equilibrium is positive. -/
theorem global_result (μ ν α γ δA δI βA βI : ℝ)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hα : 0 < α) (hγ : 0 ≤ γ)
    (ha : 0 ≤ δA) (hi : 0 ≤ δI) (hp : 0 ≤ βA) (hq : 0 ≤ βI)
    (hB : 0 < δI + μ)
    (hr : 1 < (βA + α*βI/(δI+μ))*(γ+μ)/((α+δA+μ)*(ν+γ+μ))) :
    let F := equations μ ν α γ δA δI βA βI
    ∃ e : State4,
      (domain βI e ∧ F e = 0 ∧ ∀ x, admissible x → F x = 0 → x = e) ∧
      (0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.1 ∧ (0 < e.2.2.2 ↔ 0 < δA + δI + ν)) ∧
      (∀ x, domain βI x → ∃ y, solves F y ∧ y 0 = x) ∧
      (∀ y v, solves F y → solves F v → y 0 = v 0 → EqOn y v (Ici 0)) ∧
      (∀ y, solves F y → interior₄ (y 0) → ∀ t ≥ 0, interior₄ (y t)) ∧
      (∀ y, solves F y → domain βI (y 0) →
        (∀ t ≥ 0, domain βI (y t)) ∧ Tendsto y atTop (𝓝 e)) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, solves F y → domain βI (y 0) →
        dist (y 0) e < δ → ∀ t ≥ 0, dist (y t) e < ε) := by
  have hpq : 0 < βA ∨ 0 < βI := by
    rcases hp.eq_or_lt with h|h
    · rcases hq.eq_or_lt with h'|h'
      · norm_num [← h,← h'] at hr
      · exact Or.inr h'
    exact Or.inl h
  have hgm : 0 < γ + μ := by
    apply (add_nonneg hγ hμ).lt_of_ne
    intro he
    rw [← he,mul_zero,zero_div] at hr
    exact (not_lt_of_ge zero_le_one) hr
  let b : Params := ⟨μ,ν,α,γ,δA,δI,βA,βI,hμ,hν,hα,hγ,ha,hi,hp,hq,hpq,hB,hgm⟩
  have hR : 1 < b.R₀ := by rw [b.threshold_formula]; exact hr
  obtain ⟨⟨he,hd,hu⟩,hex,huniq,hconv,hstab⟩ := b.conjecture15 hr
  obtain ⟨_,hs,hA,hI⟩ := b.equilibrium hR
  refine ⟨addR b.eqm,⟨⟨he,fun _ => hA⟩,hd,hu⟩,⟨hs,hA,hI,?_,?_⟩,hex,huniq,
    fun _ w => b.strict_forward w,hconv,hstab⟩
  · intro h
    by_contra! hneg
    have h₄ : δA*b.Ae + δI*b.Ie + ν*b.Se - (γ+μ)*(addR b.eqm).2.2.2 = 0 :=
      congrArg (fun x : State4 => x.2.2.2) hd
    rw [show δA = 0 by linarith,show δI = 0 by linarith,show ν = 0 by linarith] at h₄
    linarith only [h₄,mul_pos hgm h]
  · exact fun h => (b.endemic_interior hR h).2.2.2.1

end SAIRS
end

#print axioms SAIRS.Params.Flow.persistA
#print axioms SAIRS.Params.Flow.interior_limit
#print axioms SAIRS.Params.stability
#print axioms SAIRS.Params.section_four
#print axioms SAIRS.Params.section_five
#print axioms SAIRS.Model.global_stability
#print axioms SAIRS.Params.Last.section_six
#print axioms SAIRS.Certificate.four_forms
#print axioms SAIRS.Params.Last.section_seven
#print axioms SAIRS.Params.global_stability
#print axioms SAIRS.Params.continuation
#print axioms SAIRS.Params.conjecture15
#print axioms SAIRS.Params.strict_forward
#print axioms SAIRS.Params.endemic_interior
#print axioms SAIRS.global_result
```
