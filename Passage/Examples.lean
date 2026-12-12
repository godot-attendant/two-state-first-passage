module

public import Passage.Joint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum

/-!
Strict comparisons at fixed forward and backward products. The logarithm
bounds use the exponential series through degrees 8 and 10 respectively.
The decimals here denote exact rational constants in ℝ.
-/

@[expose] public section

noncomputable section

namespace Passage

theorem log16_margin : Real.log 16 < 2.78 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 16)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 2.78) (by norm_num) 9)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log25_margin : Real.log 25 < 3.22 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 25)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 3.22) (by norm_num) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The two comparisons preserve each directional product separately. -/
def uniform16 : Rates :=
  ⟨4, 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def witness16 : Rates :=
  ⟨6, 8 / 3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def uniform25 : Rates :=
  ⟨5, 5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

def witness25 : Rates :=
  ⟨8, 25 / 8, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact gain below the reported skewness switch, at any positive target k. -/
theorem skew_witness {k : ℕ} (hk : 0 < k) :
    uniform16.affinity = Real.log 16 ∧ witness16.affinity = Real.log 16 ∧
    Real.log 16 < 2.84 ∧
    witness16.skewness k ^ 2 / witness16.affinity -
      uniform16.skewness k ^ 2 / uniform16.affinity = 517277448486 / 37242973104875 ∧
    uniform16.skewness k < witness16.skewness k := by
  have ha : uniform16.affinity = Real.log 16 := by norm_num [uniform16, Rates.affinity]
  have hb : witness16.affinity = Real.log 16 := by norm_num [witness16, Rates.affinity]
  have gap : witness16.skewness k ^ 2 / witness16.affinity -
      uniform16.skewness k ^ 2 / uniform16.affinity = 517277448486 / 37242973104875 := by
    rw [(witness16.normalized hk).1, (uniform16.normalized hk).1]
    norm_num [Rates.varianceParameter, Rates.total, Rates.p, Rates.q, witness16, uniform16,
      param, bias, skew, show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨ha, hb, log16_margin.trans (by norm_num), gap, ?_⟩
  have h : uniform16.skewness k ^ 2 < witness16.skewness k ^ 2 := by
    rw [hb, ha, ← sub_div] at gap
    apply sub_pos.mp
    apply (div_pos_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 16))).mp
    rw [gap]
    norm_num
  have hl : 0 ≤ witness16.skewness k := by rw [(witness16.metrics hk).1]; positivity
  exact lt_of_not_ge fun he => h.not_ge (pow_le_pow_left₀ hl he 2)

/-- Exact gain below the reported excess-kurtosis switch, at any positive target k. -/
theorem kurt_witness {k : ℕ} (hk : 0 < k) :
    uniform25.affinity = Real.log 25 ∧ witness25.affinity = Real.log 25 ∧
    Real.log 25 < 3.27 ∧
    witness25.excess k / witness25.affinity -
      uniform25.excess k / uniform25.affinity = 1220740 / 46641747 ∧
    uniform25.excess k < witness25.excess k := by
  have ha : uniform25.affinity = Real.log 25 := by norm_num [uniform25, Rates.affinity]
  have hb : witness25.affinity = Real.log 25 := by norm_num [witness25, Rates.affinity]
  have gap : witness25.excess k / witness25.affinity -
      uniform25.excess k / uniform25.affinity = 1220740 / 46641747 := by
    rw [(witness25.normalized hk).2, (uniform25.normalized hk).2]
    norm_num [Rates.varianceParameter, Rates.total, Rates.p, Rates.q, witness25, uniform25,
      param, bias, kurt, show Real.sqrt 25 = 5 by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨ha, hb, log25_margin.trans (by norm_num), gap, ?_⟩
  rw [hb, ha, ← sub_div] at gap
  apply sub_pos.mp
  apply (div_pos_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 25))).mp
  rw [gap]
  norm_num

end Passage
