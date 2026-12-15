# Global asymptotic stability in the Section 3 rate range, checked in Lean

This note supports [PR 769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769). It leaves the certified volume and the two boxes unchanged. The Lean theorems cover the continuous parameter region containing both boxes. The file is self-contained apart from Mathlib.

## Statement and scope

Let $a=\alpha+\delta_A+\mu$, $b=\delta_I+\mu$, $P=b\beta_A+\alpha\beta_I$ and $M=\max(a,b)$. Assume constant nonnegative rates with $\mu,\alpha,\beta_I>0$ and

$$
R_0>1,\qquad \beta_A\le\beta_I,\qquad \beta_A M<P,\qquad \gamma<M .
$$

For every forward solution on the unit simplex with $A(0)+I(0)>0$, `SAIRS.Model.four_limits` proves convergence of all four compartments to the endemic equilibrium. It starts from the four original equations for positive times and right continuity of the three independent coordinates at zero. It includes trajectories starting with one infected compartment zero and permits $\beta_A=0$ and $\gamma=0$.

`SAIRS.Model.global_stability` combines attraction with Lyapunov stability in the max norm on $(S,A,I)$. The identity $R=1-S-A-I$ recovers the fourth coordinate. The theorem quantifies over forward solutions that stay on the simplex. Construction of global solutions from initial data and convergence for the other rate ranges in the [manuscript](../../evidence/sairs-global-stability-conjecture/CaseyRDolan-1/README.md) remain outside this formalization.

## Proof outline

1. `SAIRS.Params.equilibrium` and `endemic_unique` give existence and uniqueness of the endemic equilibrium. The latter uses $I>0$.
2. `SAIRS.Params.Flow.interior_limit` proves that $S,A,I$ are positive at every limit point as time tends to infinity. The proof uses the barrier $(A+\theta I)\exp(-c(S-S_0)^2/2)$. Its derivative is positive when the barrier is sufficiently small. This step and the local stability proof require only the basic rate signs and $R_0>1$.
3. `LongTime.Orbit.stationary` proves a zero derivative at extrema on the limit set. Applied first to $S$ and then to $r=I'/I$, it places the trajectory tail in the domain of the logarithmic energy from Section 3.
4. `SAIRS.Model.section_three` checks the energy derivative, including the integral term and the mixed logarithmic bound. `LongTime.Orbit.lyapunov` implies that the derivative vanishes on the limit set. Thus $S=ab/P$ and $I'=0$ there. Stationarity of $S$ then forces the remaining coordinates. The earlier periodic-orbit exclusion is retained.
5. `SAIRS.Params.stability` gives an explicit local quadratic Lyapunov argument using the strict cubic Hurwitz inequality. The proof controls the nonlinear remainder by continuity on a unit sphere and proves the $\varepsilon,\delta$ assertion by a first-exit argument.

## Replay

From a checkout with the repository's Lean and Mathlib dependencies available, extract the single Lean block and run the commands below. The final command replays the module's declarations against its imports.

```sh
sed -n '/^```lean$/,/^```$/p' notes/sairs-global-stability-conjecture/CaseyRDolan-1.md | sed '1d;$d' > SAIRSConvergence.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SAIRSConvergence.olean SAIRSConvergence.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker -v SAIRSConvergence'
```

Local replay used Lean 4.33.1. All printed axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 is `e8a9506030830a959d81d95becaa97feed45205145d6b6ec0e73e19bbf024ba0`.

```lean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Long-time behavior of the constant-rate SAIRS model

Formal companion to Left to Solve Biology PR 769
https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769

Run in a matching Mathlib project with Lean 4.33.1
    lake env lean SAIRSConvergence.lean

SAIRS.Params.Flow encodes a forward solution on the simplex. The initial
condition allows either A or I to be zero and requires A + I > 0.
SAIRS.Params.Flow.interior_limit proves persistence when R₀ > 1.
SAIRS.Params.equilibrium and endemic_unique establish the equilibrium facts.

SAIRS.Params.stability proves Lyapunov stability in all rate sectors.
SAIRS.Model.global_stability combines it with convergence in Section 3.
SAIRS.Model.four_limits starts with the original four ODEs and gives all four
limits in the rate sector defined by SAIRS.Model. SAIRS.Model.periodic_constant
also treats periodic solutions on the excluded disease-free face.

For this sector β_A ≤ β_I, β_A max(a,b) < b β_A + α β_I and γ < max(a,b),
where a = α + δ_A + μ and b = δ_I + μ. For all results, rates are constant
and nonnegative, with μ, α and β_I strictly positive.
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
  hμ : 0 < μ
  hν : 0 ≤ ν
  hα : 0 < α
  hg : 0 ≤ g
  hda : 0 ≤ da
  hdi : 0 ≤ di
  hp : 0 ≤ p
  hq : 0 < q

/-- The extra assumptions used for the logarithmic Lyapunov function. -/
structure Model extends Params where
  /-- The condition h ≥ k. -/
  higher : p ≤ q
  /-- The condition h > M. -/
  high : p * max (α + da + μ) (di + μ) < (di + μ)*p + α*q
  /-- The condition g < M. -/
  slow : g < max (α + da + μ) (di + μ)

namespace Params
variable (b : Params)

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

def R₀ := b.P*((b.μ+b.g)/b.m)/(b.a*b.B)

/-- The four equations and the unit-simplex identity at time u. -/
structure SolvesAt (S A I R : ℝ → ℝ) (u : ℝ) : Prop where
  total : S u + A u + I u + R u = 1
  dS : HasDerivAt S (b.μ + b.g * R u - (b.μ + b.ν + b.force (A u) (I u)) * S u) u
  dA : HasDerivAt A (b.force (A u) (I u) * S u - b.a * A u) u
  dI : HasDerivAt I (b.α * A u - b.B * I u) u
  dR : HasDerivAt R (b.da * A u + b.di * I u + b.ν * S u - (b.g + b.μ) * R u) u

end Params
open Params
namespace Model
variable (b : Model)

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

open Params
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
  norm_num [Params.R₀, Params.P, Params.m, Params.a, Params.B, wideExample]
end SAIRS

#print axioms SAIRS.Model.section_three
#print axioms SAIRS.Model.periodic_constant
#print axioms SAIRS.wideExample_threshold

noncomputable section
open Set Filter Topology
namespace LongTime

variable {E : Type} [NormedAddCommGroup E] {x : ℝ → E}

/-- A bounded trajectory with a bounded velocity on its forward tail. -/
structure Orbit (x : ℝ → E) : Prop where
  bounded : ∃ K : Set E, IsCompact K ∧ ∀ᶠ t in atTop, x t ∈ K
  speed : ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ s ≥ t₀, dist (x s) (x t) ≤ c * |s-t|

def omega (x : ℝ → E) := {z | MapClusterPt z atTop x}

theorem closed_mem {s : Set E} (hs : IsClosed s) (h : ∀ᶠ t in atTop, x t ∈ s)
    {z : E} (hz : z ∈ omega x) : z ∈ s := by
  obtain ⟨u,hu,hut⟩ := MapClusterPt.exists_seq_tendsto hz
  exact hs.mem_of_frequently_of_tendsto (hut.eventually h).frequently hu

namespace Orbit
variable (o : Orbit x)
include o

theorem compact : IsCompact (omega x) := by
  obtain ⟨K,hK,h⟩ := o.bounded
  exact hK.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hz => closed_mem hK.isClosed h hz)

theorem nonempty : (omega x).Nonempty := by
  obtain ⟨K,hK,h⟩ := o.bounded
  obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt_of_frequently h.frequently
  exact ⟨p,hp⟩

theorem near {P : E → Prop} (h : ∀ z ∈ omega x, ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ t in atTop, P (x t) := by
  obtain ⟨K,hK,hx⟩ := o.bounded
  by_contra bad
  have freq : ∃ᶠ t in atTop, ¬ P (x t) := by simpa [Filter.Frequently] using bad
  have hfreq : ∃ᶠ t in atTop, x t ∈ K ∩ (interior {y | P y})ᶜ :=
    (freq.and_eventually hx).mono fun _ h' => ⟨h'.2, fun h'' => h'.1 (interior_subset h'')⟩
  obtain ⟨z,hz,hc⟩ := (hK.inter_right isOpen_interior.isClosed_compl).exists_mapClusterPt_of_frequently hfreq
  exact hz.2 (mem_interior_iff_mem_nhds.mpr (h z hc))

theorem converge {p : E} (h : ∀ z ∈ omega x, z = p) : Tendsto x atTop (𝓝 p) := by
  obtain ⟨K,hK,hx⟩ := o.bounded
  exact hK.tendsto_nhds_of_unique_mapClusterPt hx fun z _ hz => h z hz

/-- A scalar observable attains its maximum on the limit set only where its
time derivative vanishes. The same assertion for minima follows by negation. -/
theorem stationary {f d : E → ℝ} {p : E} (hp : p ∈ omega x)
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


theorem maximum {f d : E → ℝ}
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ∀ z ∈ omega x, ContinuousAt d z)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t) :
    ∃ p ∈ omega x, (∀ z ∈ omega x, f z ≤ f p) ∧ d p = 0 := by
  obtain ⟨p,hp,hm⟩ := o.compact.exists_isMaxOn o.nonempty
    (show ContinuousOn f (omega x) from fun z hz => (hc z hz).continuousWithinAt)
  exact ⟨p,hp,fun _ hz => hm hz,o.stationary hp hc (hd p hp) he (fun _ hz => hm hz)⟩

theorem minimum {f d : E → ℝ}
    (hc : ∀ z ∈ omega x, ContinuousAt f z) (hd : ∀ z ∈ omega x, ContinuousAt d z)
    (he : ∀ᶠ t in atTop, HasDerivAt (fun s => f (x s)) (d (x t)) t) :
    ∃ p ∈ omega x, (∀ z ∈ omega x, f p ≤ f z) ∧ d p = 0 := by
  obtain ⟨p,hp,hm,hdp⟩ := o.maximum (f := fun z => -f z) (d := fun z => -d z)
    (fun z hz => (hc z hz).neg) (fun z hz => (hd z hz).neg)
    (he.mono fun _ h => h.neg)
  exact ⟨p,hp,fun z hz => neg_le_neg_iff.mp (hm z hz),neg_eq_zero.mp hdp⟩

theorem lyapunov {f d : E → ℝ}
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

omit o in
theorem of_ode [NormedSpace ℝ E] {K : Set E} {F : E → E} (hK : IsCompact K)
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
variable (b : Params)
def S₀ := (b.μ+b.g)/b.m
def Se := b.a*b.B/b.P
def D := b.a*b.B+b.g*(b.α+b.B)
def Ae := b.B*b.m*b.L/(b.P*b.D)
def Ie := b.α*b.m*b.L/(b.P*b.D)
def eqm : State := (b.Se,b.Ae,b.Ie)
def forceAt (z : State) := b.force z.2.1 z.2.2
def dS (z : State) := b.μ+b.g*rest z-(b.μ+b.ν+b.forceAt z)*z.1
def dA (z : State) := b.forceAt z*z.1-b.a*z.2.1
def dI (z : State) := b.α*z.2.1-b.B*z.2.2
def field (z : State) : State := (b.dS z,b.dA z,b.dI z)

theorem dS_reduce (z : State) :
    b.dS z = b.m*(b.S₀-z.1)-b.forceAt z*z.1-b.g*(z.2.1+z.2.2) := by
  have h : b.m*b.S₀ = b.μ+b.g := mul_div_cancel₀ _ b.m_pos.ne'
  rw [mul_sub,h]
  unfold dS m rest
  ring

theorem L_pos (h : 1 < b.R₀) : 0 < b.L :=
  sub_pos.mpr ((one_lt_div (mul_pos b.a_pos b.B_pos)).mp h)
theorem D_pos : 0 < b.D :=
  add_pos_of_pos_of_nonneg (mul_pos b.a_pos b.B_pos)
    (mul_nonneg b.hg (add_pos b.hα b.B_pos).le)
theorem Se_pos : 0 < b.Se := div_pos (mul_pos b.a_pos b.B_pos) b.P_pos
theorem Ae_pos (h : 1 < b.R₀) : 0 < b.Ae :=
  div_pos (mul_pos (mul_pos b.B_pos b.m_pos) (b.L_pos h)) (mul_pos b.P_pos b.D_pos)
theorem Ie_pos (h : 1 < b.R₀) : 0 < b.Ie :=
  div_pos (mul_pos (mul_pos b.hα b.m_pos) (b.L_pos h)) (mul_pos b.P_pos b.D_pos)

theorem force_pos {z : State} (ha : 0 ≤ z.2.1) (hi : 0 < z.2.2) : 0 < b.forceAt z :=
  add_pos_of_nonneg_of_pos (mul_nonneg b.hp ha) (mul_pos b.hq hi)

@[fun_prop] theorem contForce : Continuous b.forceAt := by unfold forceAt force; fun_prop
@[fun_prop] theorem contS : Continuous b.dS := by unfold dS rest; fun_prop
@[fun_prop] theorem contA : Continuous b.dA := by unfold dA; fun_prop
@[fun_prop] theorem contI : Continuous b.dI := by unfold dI; fun_prop
@[fun_prop] theorem contField : Continuous b.field := by unfold field; fun_prop

/-- A global forward solution. Only right continuity is required at time zero. -/
structure Flow (y : ℝ → State) : Prop where
  phy : ∀ t ≥ 0, y t ∈ simplex
  init : 0 < (y 0).2.1 + (y 0).2.2
  cont : ContinuousWithinAt y (Ici 0) 0
  ds : ∀ t > 0, HasDerivAt (fun s => (y s).1) (b.dS (y t)) t
  da : ∀ t > 0, HasDerivAt (fun s => (y s).2.1) (b.dA (y t)) t
  di : ∀ t > 0, HasDerivAt (fun s => (y s).2.2) (b.dI (y t)) t

theorem flow_of_solves {S A I R : ℝ → ℝ} (h : ∀ t > 0, b.SolvesAt S A I R t)
    (hc : ContinuousWithinAt (fun t => (S t,A t,I t)) (Ici 0) 0)
    (hs : ∀ t ≥ 0, 0 ≤ S t ∧ 0 ≤ A t ∧ 0 ≤ I t ∧ S t + A t + I t ≤ 1)
    (h0 : 0 < A 0 + I 0) : b.Flow (fun t => (S t,A t,I t)) := by
  refine ⟨fun t ht => ?_,h0,hc,fun t ht => ?_,fun t ht => (h t ht).dA, fun t ht => (h t ht).dI⟩
  · exact ⟨(hs t ht).1,(hs t ht).2.1,(hs t ht).2.2.1,sub_nonneg.mpr (hs t ht).2.2.2⟩
  · have hr : R t = rest (S t,A t,I t) := by
      simp only [rest]
      linarith only [(h t ht).total]
    exact (h t ht).dS.congr_deriv (by rw [hr]; rfl)

namespace Flow
variable {b : Params} {y : ℝ → State} (w : b.Flow y)
include w

theorem solves {t : ℝ} (ht : 0 < t) :
    b.SolvesAt (fun s => (y s).1) (fun s => (y s).2.1) (fun s => (y s).2.2)
      (fun s => rest (y s)) t := by
  refine ⟨by unfold rest; ring,w.ds t ht,w.da t ht,w.di t ht,?_⟩
  apply ((((w.ds t ht).add (w.da t ht)).add (w.di t ht)).const_sub 1).congr_deriv
  unfold dS dA dI a B rest
  ring

theorem deriv {t : ℝ} (ht : 0 < t) : HasDerivAt y (b.field (y t)) t :=
  (w.ds t ht).prodMk ((w.da t ht).prodMk (w.di t ht))

theorem continuous : ContinuousOn y (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with h|h
  · exact h ▸ w.cont
  · exact (w.deriv h).continuousAt.continuousWithinAt

theorem orbit : Orbit y := Orbit.of_ode simplex_compact b.contField
  ((eventually_ge_atTop _).mono w.phy) ((eventually_gt_atTop _).mono fun _ ht => w.deriv ht)

theorem limit_mem {z : State} (hz : z ∈ omega y) : z ∈ simplex :=
  closed_mem simplex_compact.isClosed ((eventually_ge_atTop _).mono w.phy) hz

theorem live (t : ℝ) (ht : 0 ≤ t) : 0 < (y t).2.1 + (y t).2.2 := by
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
        add_nonneg (mul_nonneg b.hp ha) (mul_nonneg b.hq.le hi)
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
variable (b : Params)

/- A barrier for *all* rate sectors. Choose a positive weight θ so that both
linear coefficients of (A + θ I)' are positive at S₀. Multiplying by a
Gaussian in S makes them positive on the entire edge where A = I = 0. -/
theorem weights (hr : 1 < b.R₀) :
    ∃ θ > 0, 0 < b.p*b.S₀ + b.α*θ - b.a ∧ 0 < b.q*b.S₀ - b.B*θ := by
  have h0 : 0 < b.S₀ := div_pos (add_pos_of_pos_of_nonneg b.hμ b.hg) b.m_pos
  have h1 : (b.a-b.p*b.S₀)/b.α < b.q*b.S₀/b.B := by
    rw [div_lt_div_iff₀ b.hα b.B_pos]
    have hl := b.L_pos hr
    change 0 < (b.B*b.p+b.α*b.q)*b.S₀-b.a*b.B at hl
    linarith only [hl]
  obtain ⟨θ,hθ,h⟩ := exists_between (max_lt (div_pos (mul_pos b.hq h0) b.B_pos) h1)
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

def protect (θ c : ℝ) (z : State) :=
  (z.2.1+θ*z.2.2)*exp ((-c/2)*(z.1-b.S₀)^2)
def ca (θ c : ℝ) (z : State) :=
  b.p*z.1+b.α*θ-b.a-c*(z.1-b.S₀)*b.dS z
def ci (θ c : ℝ) (z : State) :=
  b.q*z.1-b.B*θ-c*θ*(z.1-b.S₀)*b.dS z
def changeP (θ c : ℝ) (z : State) :=
  (z.2.1*b.ca θ c z+z.2.2*b.ci θ c z)*exp ((-c/2)*(z.1-b.S₀)^2)

@[fun_prop] theorem contP (θ c : ℝ) : Continuous (b.protect θ c) := by
  unfold protect; fun_prop

theorem protect_pos {θ c : ℝ} (hθ : 0 < θ) {z : State} (hz : z ∈ simplex)
    (h : 0 < z.2.1+z.2.2) : 0 < b.protect θ c z := by
  apply mul_pos _ (exp_pos _)
  rcases hz.2.2.1.eq_or_lt with e|e
  · rw [← e] at h ⊢
    simpa using h
  · exact add_pos_of_nonneg_of_pos hz.2.1 (mul_pos hθ e)

theorem buffer (hr : 1 < b.R₀) :
    ∃ θ > 0, ∃ c ε : ℝ, 0 < ε ∧ ∀ z ∈ simplex,
      0 < z.2.1+z.2.2 → b.protect θ c z < ε → 0 < b.changeP θ c z := by
  obtain ⟨θ,hθ,ha,hi⟩ := b.weights hr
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
variable {b : Params} {y : ℝ → State} (w : b.Flow y)
include w

theorem protect_deriv (θ c t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => b.protect θ c (y s)) (b.changeP θ c (y t)) t := by
  refine (((w.da t ht).add ((w.di t ht).const_mul θ)).mul
    ((((w.ds t ht).sub_const b.S₀).pow 2).const_mul (-c/2)).exp).congr_deriv ?_
  simp only [Pi.add_apply,Pi.pow_apply,changeP,ca,ci,dA,dI,forceAt,force]
  ring

theorem persistent (hr : 1 < b.R₀) {z : State} (hz : z ∈ omega y) :
    0 < z.2.1+z.2.2 := by
  obtain ⟨θ,hθ,c,ε,hε,hh⟩ := b.buffer hr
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
variable (b : Params)

def inside (z : State) := 0 < z.1 ∧ 0 < z.2.1 ∧ 0 < z.2.2

theorem identify {z : State} (hs : z.1 = b.Se) (hd : b.dI z = 0) (hf : b.dS z = 0) :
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

theorem eqm_stat : b.dS b.eqm = 0 ∧ b.dA b.eqm = 0 ∧ b.dI b.eqm = 0 := by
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

theorem equilibrium (hr : 1 < b.R₀) : b.eqm ∈ simplex ∧ inside b.eqm := by
  have hs := b.Se_pos
  have ha := b.Ae_pos hr
  have hi := b.Ie_pos hr
  have h : 0 ≤ rest b.eqm := by
    obtain ⟨h1,h2,h3⟩ := b.eqm_stat
    have hh : (b.g+b.μ)*rest b.eqm = b.da*b.Ae+b.di*b.Ie+b.ν*b.Se := by
      simp only [dS,dA,dI,a,B,rest,eqm] at h1 h2 h3 ⊢
      linear_combination h1+h2+h3
    apply nonneg_of_mul_nonneg_right _ (add_pos_of_nonneg_of_pos b.hg b.hμ)
    rw [hh]
    exact add_nonneg (add_nonneg (mul_nonneg b.hda ha.le) (mul_nonneg b.hdi hi.le))
      (mul_nonneg b.hν hs.le)
  exact ⟨⟨hs.le,ha.le,hi.le,h⟩,hs,ha,hi⟩

theorem endemic_unique {z : State} (hi : 0 < z.2.2) (h : b.field z = 0) :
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
variable {b : Params} {y : ℝ → State} (w : b.Flow y)
include w

theorem evtS : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).1) (b.dS (y t)) t :=
  (eventually_gt_atTop _).mono w.ds
theorem evtA : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).2.1) (b.dA (y t)) t :=
  (eventually_gt_atTop _).mono w.da
theorem evtI : ∀ᶠ t in atTop, HasDerivAt (fun s => (y s).2.2) (b.dI (y t)) t :=
  (eventually_gt_atTop _).mono w.di

theorem interior_limit (hr : 1 < b.R₀) : ∀ z ∈ omega y, inside z := by
  have hs : ∀ z ∈ omega y, 0 < z.1 := by
    obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := fun z => z.1) (d := b.dS)
      (fun _ _ => by fun_prop) (fun _ _ => b.contS.continuousAt) w.evtS
    obtain ⟨hu0,_,_,hur⟩ := w.limit_mem hu
    have h : 0 < u.1 := by
      apply hu0.lt_of_ne
      intro h
      simp only [dS,← h,mul_zero,sub_zero] at hd
      exact (add_pos_of_pos_of_nonneg b.hμ (mul_nonneg b.hg hur)).ne' hd
    exact fun z hz => h.trans_le (hm z hz)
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
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := fun z => z.2.1) (d := b.dA)
    (fun _ _ => by fun_prop) (fun _ _ => b.contA.continuousAt) w.evtA
  have ha : 0 < u.2.1 := by
    apply (w.limit_mem hu).2.1.lt_of_ne
    intro h
    have hf := b.force_pos (w.limit_mem hu).2.1 (hi u hu)
    unfold dA at hd
    rw [← h,mul_zero,sub_zero] at hd
    exact (mul_pos hf (hs u hu)).ne' hd
  exact fun z hz => ⟨hs z hz,ha.trans_le (hm z hz),hi z hz⟩

theorem evt_inside (hr : 1 < b.R₀) : ∀ᶠ t in atTop, inside (y t) := by
  apply w.orbit.near (P := inside)
  intro z hz
  obtain ⟨a,c,d⟩ := w.interior_limit hr z hz
  exact ((continuous_fst.continuousAt).eventually (lt_mem_nhds a)).and
    (((continuous_fst.comp continuous_snd).continuousAt.eventually (lt_mem_nhds c)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually (lt_mem_nhds d)))

theorem upper_limit (hr : 1 < b.R₀) : ∀ z ∈ omega y, b.X z.1 < b.L := by
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.maximum (f := fun z => z.1) (d := b.dS)
    (fun _ _ => by fun_prop) (fun _ _ => b.contS.continuousAt) w.evtS
  obtain ⟨hs,ha,hi⟩ := w.interior_limit hr u hu
  rw [b.dS_reduce] at hd
  have h : 0 < b.m*(b.S₀-u.1) := by
    linarith only [hd,mul_pos (b.force_pos ha.le hi) hs,
      mul_nonneg b.hg (add_pos ha hi).le]
  have h0 := sub_pos.mp (pos_of_mul_pos_right h b.m_pos.le)
  intro z hz
  have hv := mul_lt_mul_of_pos_left ((hm z hz).trans_lt h0) b.P_pos
  change b.P*z.1 - b.a*b.B < b.P*b.S₀ - b.a*b.B
  linarith only [hv]

theorem converge (h : ∀ z ∈ omega y, z.1 = b.Se ∧ b.dI z = 0) :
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
variable (b : Params)
def ratio (z : State) := b.growth z.2.1 z.2.2
def dr (z : State) := (b.α*b.dA z*z.2.2 - b.α*z.2.1*b.dI z)/z.2.2^2

theorem ratio_cont {z : State} (h : 0 < z.2.2) : ContinuousAt b.ratio z := by
  unfold ratio growth
  fun_prop (disch := positivity)
theorem dr_cont {z : State} (h : 0 < z.2.2) : ContinuousAt b.dr z := by
  unfold dr
  fun_prop (disch := positivity)

theorem ratio_min {z : State} (h : inside z) (hd : b.dr z = 0) :
    -min b.a b.B < b.ratio z := by
  obtain ⟨hs,ha,hi⟩ := h
  have h0 := (div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero _ hi.ne')
  unfold dA dI at h0
  have hf := b.force_pos ha.le hi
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
variable {b : Params} {y : ℝ → State} (w : b.Flow y)
include w

theorem evt_ratio (h : 1 < b.R₀) :
    ∀ᶠ t in atTop, HasDerivAt (fun s => b.ratio (y s)) (b.dr (y t)) t := by
  filter_upwards [w.evt_inside h,w.evtA,w.evtI] with t hi ha hd
  exact (((ha.const_mul b.α).div hd hi.2.2.ne').sub_const b.B)

theorem lower_ratio (h : 1 < b.R₀) : ∀ z ∈ omega y, -min b.a b.B < b.ratio z := by
  obtain ⟨u,hu,hm,hd⟩ := w.orbit.minimum (f := b.ratio) (d := b.dr)
    (fun z hz => b.ratio_cont (w.interior_limit h z hz).2.2)
    (fun z hz => b.dr_cont (w.interior_limit h z hz).2.2) (w.evt_ratio h)
  exact fun z hz => (b.ratio_min (w.interior_limit h u hu) hd).trans_le (hm z hz)
end Flow
end Params

namespace Model
open Params
variable (b : Model) {y : ℝ → State}

def good (z : State) := inside z ∧ -b.rates.n < b.ratio z ∧ b.rates.T (b.ratio z) < b.L

theorem limit_good (w : b.Flow y) (h : 1 < b.R₀) : ∀ z ∈ omega y, b.good z := by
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

theorem evt_good (w : b.Flow y) (h : 1 < b.R₀) : ∀ᶠ t in atTop, b.good (y t) := by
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
variable (p : Rates) {E : Type} [TopologicalSpace E] {z : E}
    {X r I : E → ℝ}

theorem energy_cont (L m κ : ℝ)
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
variable (b : Model) {y : ℝ → State}

def value (z : State) := b.energy z.1 z.2.1 z.2.2
def diss (z : State) := b.rates.slope b.L b.m (b.X z.1) (b.ratio z)

theorem good_cont {z : State} (hg : b.good z) :
    ContinuousAt b.value z ∧ ContinuousAt b.diss z := by
  obtain ⟨⟨hs,ha,hi⟩,hr,_⟩ := hg
  exact b.rates.energy_cont (X := fun v : State => b.X v.1) (I := fun v => v.2.2)
    b.L b.m b.κ (by unfold X; fun_prop) (b.ratio_cont hi) (by fun_prop)
    hr hi (b.shifted_pos hs ha.le hi hr)

theorem good_deriv (w : b.Flow y) {t : ℝ} (ht : 0 < t) (hg : b.good (y t)) :
    HasDerivAt (fun s => b.value (y s)) (b.diss (y t)) t := by
  obtain ⟨⟨hs,ha,hi⟩,hr,_⟩ := hg
  exact b.rates.V_deriv (b.reduction (w.solves ht) hi hr) hr hi (b.shifted_pos hs ha.le hi hr)

theorem good_sign (h : 1 < b.R₀) {z : State} (hg : b.good z) :
    b.diss z ≤ 0 ∧ (b.diss z = 0 → z.1 = b.Se ∧ b.dI z = 0) := by
  obtain ⟨⟨hs,ha,hi⟩,hr,hT⟩ := hg
  have hm : b.rates.g < b.m := by
    change b.g < b.μ + b.ν + b.g
    linarith only [b.hμ,b.hν]
  by_cases off : b.X z.1 ≠ 0 ∨ b.ratio z ≠ 0
  · have hn : b.diss z < 0 := b.rates.slope_neg hr (b.L_pos h) hm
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
theorem attraction (w : b.Flow y) (h : 1 < b.R₀) : Tendsto y atTop (𝓝 b.eqm) := by
  have hl := b.limit_good w h
  have he := b.evt_good w h
  have hd := w.orbit.lyapunov (f := b.value) (d := b.diss)
    (fun z hz => (b.good_cont (hl z hz)).1)
    (fun z hz => (b.good_cont (hl z hz)).2)
    ((he.and (eventually_gt_atTop 0)).mono fun _ h' => b.good_deriv w h'.2 h'.1)
    (he.mono fun _ hg => (b.good_sign h hg).1)
  exact w.converge fun z hz => (b.good_sign h (hl z hz)).2 (hd z hz)

/-- The original four compartments, including the case R = 0. -/
theorem four_limits {S A I R : ℝ → ℝ} (h : 1 < b.R₀)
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
  have hl := b.attraction (b.flow_of_solves sys hc hmem h0) h
  refine ⟨hl.fst_nhds,hl.snd_nhds.fst_nhds,hl.snd_nhds.snd_nhds,?_⟩
  have hr : Tendsto (fun t => 1-(S t+A t+I t)) atTop (𝓝 (1-(b.Se+b.Ae+b.Ie))) :=
    tendsto_const_nhds.sub ((hl.fst_nhds.add hl.snd_nhds.fst_nhds).add hl.snd_nhds.snd_nhds)
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  linarith only [(sys t ht).total]
end Model
end SAIRS
end

#print axioms SAIRS.Model.four_limits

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
variable (p : Cubic)

def V (t e : ℝ) (x : State) :=
  x.2.2^2 + 2*t*x.2.1*x.2.2 + (p.b+p.a*t-e)*x.2.1^2 +
  2*(p.c+p.a*e)*x.1*x.2.1 + 2*e*x.1*x.2.2 + (t*p.c+p.b*e)*x.1^2

def decay (t e β l r : ℝ) (x : State) :=
  (p.a-t)*x.2.2^2 + (p.b*t-p.c-p.a*e)*x.2.1^2 + e*p.c*x.1^2 -
  r*(x.2.2+l*x.2.1)*((t-β)*x.2.2 + (p.b+p.a*t-e-β*t)*x.2.1 +
    (p.c+p.a*e-β*e)*x.1)

theorem Vpos {t : ℝ} (ht : t < p.a) (ht' : p.c < t*p.b) :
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

theorem certificate (β l : ℝ) :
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

theorem derivative {z v w : ℝ → ℝ} {t e β l r u : ℝ}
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
variable (b : Params)
def C := b.a+b.B+b.g
def ell := b.a+b.B-b.p*b.Se
def infectious := b.forceAt b.eqm
def beta := b.infectious+b.ell
def z (x : State) := x.2.2-b.Ie
def acc (x : State) := b.α*b.infectious*(x.1-b.Se)-b.ell*b.dI x
def coord (x : State) : State := (b.z x,b.dI x,b.acc x)
def varF (x : State) := (b.forceAt x-b.infectious)/b.infectious

theorem ellB : b.B < b.ell := by
  have h : b.p*b.Se < b.a := by
    unfold Se
    rw [← mul_div_assoc,div_lt_iff₀ b.P_pos]
    unfold P
    linarith only [mul_pos b.a_pos (mul_pos b.hα b.hq)]
  unfold ell
  linarith
theorem ell_pos : 0 < b.ell := b.B_pos.trans b.ellB
theorem C_pos : 0 < b.C := add_pos_of_pos_of_nonneg (add_pos b.a_pos b.B_pos) b.hg
theorem infectious_pos (hr : 1 < b.R₀) : 0 < b.infectious :=
  b.force_pos (z := b.eqm) (b.Ae_pos hr).le (b.Ie_pos hr)
theorem rate_gap : b.D < (b.m+b.ell)*b.C := by
  have h₁ : b.B+b.g < b.m+b.ell := by unfold m; linarith [b.hμ,b.hν,b.ellB]
  apply lt_trans _ (mul_lt_mul_of_pos_right h₁ b.C_pos)
  have h₂ : 0 ≤ b.a-b.α+b.B+b.g := by unfold a; linarith [b.hda,b.hμ,b.B_pos,b.hg]
  unfold D C
  linarith only [sq_pos_of_pos b.B_pos,mul_nonneg b.hg h₂]

def cubic (hr : 1 < b.R₀) : Cubic where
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

theorem velocity (x : State) :
    b.α*b.dA x-b.B*b.dI x =
    b.α*b.forceAt x*(x.1-b.Se)-b.ell*b.dI x := by
  have hh : b.P*b.Se = b.a*b.B := mul_div_cancel₀ _ b.P_pos.ne'
  unfold P at hh
  unfold dA dI ell forceAt force
  linear_combination x.2.2 * hh

theorem feedback (x : State) :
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

theorem v_formula (hr : 1 < b.R₀) (x : State) :
    b.α*b.dA x-b.B*b.dI x =
      b.acc x+b.varF x*(b.acc x+b.ell*b.dI x) := by
  rw [b.velocity]
  unfold acc varF
  have hp := b.infectious_pos hr
  field_simp
  ring

theorem acc_formula (hr : 1 < b.R₀) (x : State) :
    b.α*b.infectious*b.dS x-b.ell*(b.α*b.dA x-b.B*b.dI x) =
      -(b.cubic hr).a*b.acc x-(b.cubic hr).b*b.dI x-(b.cubic hr).c*b.z x-
        b.beta*(b.varF x*(b.acc x+b.ell*b.dI x)) := by
  have hf := b.feedback x
  have hv := b.v_formula hr x
  simp only [cubic,beta,acc] at hv ⊢
  linear_combination -b.infectious * hf - (b.infectious+b.ell)*hv

theorem coord_eq (hr : 1 < b.R₀) (x : State) : b.coord x = 0 ↔ x = b.eqm := by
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

theorem local_deriv {y : ℝ → State} (w : b.Flow y) (hr : 1 < b.R₀)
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
variable (b : Params)

/-- Lyapunov stability relative to forward simplex solutions, in the max norm
on the three independent coordinates. R is recovered by conservation. -/
def Stable := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ y, b.Flow y → dist (y 0) b.eqm < δ → ∀ t ≥ 0, dist (y t) b.eqm < ε

def GAS := b.Stable ∧ ∀ y, b.Flow y → Tendsto y atTop (𝓝 b.eqm)

theorem stable_by {V : State → ℝ} (hc : Continuous V) (he : V b.eqm = 0)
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
theorem stability (hr : 1 < b.R₀) : b.Stable := by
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

#print axioms SAIRS.Params.stability
#print axioms SAIRS.Model.global_stability

#print axioms SAIRS.Params.equilibrium
#print axioms SAIRS.Params.endemic_unique
#print axioms SAIRS.Params.Flow.interior_limit
```
