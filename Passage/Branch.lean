module

public import Passage.Jets
public import Passage.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Explicit normalized negative log-Laplace branch, with no unspecified functions. -/

@[expose] public section

open Filter Topology
noncomputable section

namespace Passage

def base (c t r : ℝ) : ℝ := c + (r + (c - t) / 2 * r ^ 2)

def disc (c t r : ℝ) : ℝ := base c t r ^ 2 - (c ^ 2 - 1)

def root (c t r : ℝ) : ℝ := (base c t r + Real.sqrt (disc c t r)) / (c + 1)

/-- Negative log-Laplace branch through zero in the dimensionless time coordinate. -/
def branch (c t r : ℝ) : ℝ := Real.log (root c t r)

theorem disc_zero (c t : ℝ) : disc c t 0 = 1 := by unfold disc base; ring

theorem root_zero {c : ℝ} (hc : 1 < c) (t : ℝ) : root c t 0 = 1 := by
  unfold root
  rw [disc_zero, Real.sqrt_one]
  simp [base, div_self (show c + 1 ≠ 0 by linarith)]

/-- The real branch is C⁴ at the origin and solves the implicit equation locally. -/
theorem regular {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ContDiffAt ℝ 4 (branch c t) 0 ∧ branch c t 0 = 0 ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), (c + 1) / 2 * (Real.exp (branch c t r) - 1)
          + (c - 1) / 2 * (Real.exp (-branch c t r) - 1) = r + (c - t) / 2 * r ^ 2) := by
  have hb : ContDiffAt ℝ 4 (base c t) 0 := by
    unfold base
    exact contDiffAt_const.add (contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hd : ContDiffAt ℝ 4 (disc c t) 0 := (hb.pow 2).sub contDiffAt_const
  have hr : ContDiffAt ℝ 4 (root c t) 0 :=
    (hb.add (hd.sqrt (by rw [disc_zero]; norm_num))).div_const _
  refine ⟨hr.log (by rw [root_zero hc]; norm_num), ?_, ?_⟩
  · rw [branch, root_zero hc, Real.log_one]
  have hdp : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < disc c t r :=
    continuousAt_const.eventually_lt hd.continuousAt (by rw [disc_zero]; exact zero_lt_one)
  have hrp : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < root c t r :=
    continuousAt_const.eventually_lt hr.continuousAt (by rw [root_zero hc]; exact zero_lt_one)
  filter_upwards [hdp, hrp] with r hD hR
  have rel : (c + 1) * root c t r = base c t r + Real.sqrt (disc c t r) := by
    unfold root
    field_simp [show c + 1 ≠ 0 by linarith]
  have q : (c + 1) * root c t r ^ 2 - 2 * base c t r * root c t r + (c - 1) = 0 := by
    have hh : ((c + 1) * root c t r - base c t r) ^ 2 = base c t r ^ 2 - (c ^ 2 - 1) := by
      rw [rel, add_sub_cancel_left, Real.sq_sqrt hD.le]
      rfl
    apply (mul_eq_zero.mp (show (c + 1) * ((c + 1) * root c t r ^ 2 -
      2 * base c t r * root c t r + (c - 1)) = 0 by linarith only [hh])).resolve_left
    linarith
  rw [Real.exp_neg, branch, Real.exp_log hR]
  unfold base at q
  field_simp
  linarith only [q]

/-- The square of the third cumulant divided by the cube of the variance. -/
def sqRatio (g : ℝ → ℝ) := (iteratedDeriv 3 g 0) ^ 2 / (-iteratedDeriv 2 g 0) ^ 3

/-- The fourth cumulant divided by the squared variance. -/
def kRatio (g : ℝ → ℝ) := -iteratedDeriv 4 g 0 / (-iteratedDeriv 2 g 0) ^ 2

/-- Express the two normalized derivative ratios as polynomials in the reciprocal variance. -/
theorem formulas {c t : ℝ} (hc : 1 < c) (ht : 0 < t) :
    sqRatio (branch c t) = skew c (1 / t) ∧
    kRatio (branch c t) = kurt c (1 / t) := by
  obtain ⟨hd, h0, he⟩ := regular hc t
  obtain ⟨_, h2, h3, h4⟩ := jet_solution c t _ hd h0 he
  unfold sqRatio kRatio skew kurt
  rw [h2, h3, h4]
  constructor <;> field_simp

end Passage
