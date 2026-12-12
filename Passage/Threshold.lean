module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Exact transition affinities for the two-state first-passage envelopes. -/

@[expose] public section

namespace Passage

/-- The change of coordinate from x to the affinity preserves order. -/
private theorem below_affinity {p q r : ℝ} (hp : q < p) (hq : 0 < q)
    (hr : 0 < r) (hr' : r < 1) :
    (p - q) / (p + q) ≤ r ↔
      Real.log (p ^ 2 / q ^ 2) ≤ 2 * Real.log ((1 + r) / (1 - r)) := by
  have h₁ := hq.trans hp
  have h₂ := sub_pos.mpr hr'
  have hlog : Real.log (p ^ 2 / q ^ 2) = 2 * Real.log (p / q) := by
    rw [← div_pow, Real.log_pow]
    norm_num
  rw [hlog, mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num),
      Real.log_le_log_iff (div_pos h₁ hq) (div_pos (by positivity) h₂),
      div_le_div_iff₀ hq h₂, div_le_iff₀ (add_pos h₁ hq)]
  constructor <;> intro h <;> linarith

/-- The switch criteria with the affinity written directly as a log ratio. -/
theorem affinity_thresholds {p q : ℝ} (hp : q < p) (hq : 0 < q) :
    (3 * ((p - q) / (p + q)) ^ 2 ≤ 1 ↔
      Real.log (p ^ 2 / q ^ 2) ≤ 2 * Real.log ((1 + 1 / Real.sqrt 3) / (1 - 1 / Real.sqrt 3))) ∧
    (((p - q) / (p + q)) ^ 4 + 2 * ((p - q) / (p + q)) ^ 2 ≤ 1 ↔
      Real.log (p ^ 2 / q ^ 2) ≤ 2 * Real.log
        ((1 + Real.sqrt (Real.sqrt 2 - 1)) / (1 - Real.sqrt (Real.sqrt 2 - 1)))) := by
  have hx : 0 < (p - q) / (p + q) := div_pos (sub_pos.mpr hp) (by linarith)
  constructor
  · have hd : 1 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
        Real.sqrt_nonneg (3 : ℝ)]
    have h : 0 < 1 / Real.sqrt 3 := by positivity
    have h' : 1 / Real.sqrt 3 < 1 := by
      rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 3), one_mul]
      exact hd
    rw [← below_affinity hp hq h h', ← sq_le_sq₀ hx.le h.le, div_pow (1 : ℝ),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    constructor <;> intro h₀ <;> linarith
  · have hd := sub_pos.mpr Real.one_lt_sqrt_two
    have h := Real.sqrt_pos.2 hd
    have h' : Real.sqrt (Real.sqrt 2 - 1) < 1 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← below_affinity hp hq h h', Real.le_sqrt hx.le hd.le, le_sub_iff_add_le,
        Real.le_sqrt (by positivity) (by norm_num)]
    constructor <;> intro h₀ <;> linarith

end Passage
