module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Sharp upper envelopes of the two normalized first-passage cumulant ratios.
    y is the reciprocal of the dimensionless variance t. -/

@[expose] public section

namespace Passage

/-- F(c, y) = S²/A. Positivity of the third cumulant is proved separately. -/
def skew (c y : ℝ) : ℝ := y * (3 * c - y) ^ 2

/-- G(c, y) = K/A, with K the scaled excess kurtosis. -/
def kurt (c y : ℝ) : ℝ := 3 * c + 6 * (2 * c ^ 2 - 1) * y - 3 * c * y ^ 2

/-- Unconstrained maximizer of G as a function of y. -/
noncomputable def vertex (c : ℝ) : ℝ := (2 * c ^ 2 - 1) / c

/-- Loss in squared skewness from moving away from its interior maximum. -/
theorem skew_gap (c y : ℝ) :
    skew c c - skew c y = (c - y) ^ 2 * (4 * c - y) := by
  unfold skew
  ring

/-- Loss in excess kurtosis from moving away from its interior maximum. -/
theorem kurt_gap {c : ℝ} (hc : 0 < c) (y : ℝ) :
    kurt c (vertex c) - kurt c y = 3 * c * (vertex c - y) ^ 2 := by
  unfold kurt vertex
  field_simp
  ring

theorem skew_increasing {c y z : ℝ} (hc : 0 < c) (hy : y < z) (hz : z ≤ c) :
    skew c y < skew c z := by
  have h :
      skew c z - skew c y =
      (z - y) * ((3 * c - z) * 3 * (c - z) + (z - y) * (6 * c - 2 * z - y)) := by
    unfold skew
    ring
  have h₁ : 0 < 3 * c - z := by linarith
  have h₂ : 0 ≤ c - z := by linarith
  have h₃ : 0 < z - y := by linarith
  have h₄ : 0 < 6 * c - 2 * z - y := by linarith
  rw [← sub_pos, h]
  positivity

theorem kurt_increasing {c y z : ℝ} (hc : 0 < c) (hy : y < z) (hz : z ≤ vertex c) :
    kurt c y < kurt c z := by
  have h : kurt c z - kurt c y =
      3 * (z - y) * (2 * (2 * c ^ 2 - 1) - c * (z + y)) := by unfold kurt; ring
  have hz' := (le_div_iff₀ hc).mp hz
  have h₁ : 0 < z - y := by linarith
  have h₂ : 0 < 2 * (2 * c ^ 2 - 1) - c * (z + y) := by
    linarith [mul_lt_mul_of_pos_left hy hc]
  rw [← sub_pos, h]
  positivity

theorem skew_strict {c b y : ℝ} (hc : 1 < c) (hb : b < 2) (hy : y ≤ b)
    (hne : y ≠ min b c) : skew c y < skew c (min b c) := by
  have hc0 : 0 < c := by linarith
  by_cases h : b ≤ c
  · rw [min_eq_left h] at hne ⊢
    exact skew_increasing hc0 (lt_of_le_of_ne hy hne) h
  · rw [min_eq_right (le_of_not_ge h)] at hne ⊢
    rw [← sub_pos, skew_gap]
    exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))) (by linarith)

theorem kurt_strict {c b y : ℝ} (hc : 0 < c) (hy : y ≤ b)
    (hne : y ≠ min b (vertex c)) :
    kurt c y < kurt c (min b (vertex c)) := by
  by_cases h : b ≤ vertex c
  · rw [min_eq_left h] at hne ⊢
    exact kurt_increasing hc (lt_of_le_of_ne hy hne) h
  · rw [min_eq_right (le_of_not_ge h)] at hne ⊢
    rw [← sub_pos, kurt_gap hc]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))

theorem vertex_order {c : ℝ} (hc : 1 < c) : 1 / c < c ∧ c < vertex c := by
  have hc0 : 0 < c := by linarith
  unfold vertex
  rw [div_lt_iff₀ hc0, lt_div_iff₀ hc0]
  constructor <;> nlinarith

/-- Equality determines the optimizer in y, even at a transition. -/
theorem optimal {c b y : ℝ} (hc : 1 < c) (hb : b < 2) (hy : y ≤ b) :
    (skew c y ≤ skew c (min b c) ∧ (skew c y = skew c (min b c) ↔ y = min b c)) ∧
    (kurt c y ≤ kurt c (min b (vertex c)) ∧
      (kurt c y = kurt c (min b (vertex c)) ↔ y = min b (vertex c))) := by
  have generic : ∀ (f : ℝ → ℝ) (z : ℝ), (y ≠ z → f y < f z) →
      f y ≤ f z ∧ (f y = f z ↔ y = z) := by
    intro f z strict
    by_cases h : y = z
    · simp [h]
    · simp [h, (strict h).le, (strict h).ne]
  exact ⟨generic _ _ (skew_strict hc hb hy), generic _ _ (kurt_strict (by linarith) hy)⟩

/-- Switch criteria in the affinity coordinate x = tanh(A/4). -/
theorem switches {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : 2 * x * c = 1 + x ^ 2) :
    (2 * x ≤ c ↔ 3 * x ^ 2 ≤ 1) ∧
    (2 * x ≤ vertex c ↔ x ^ 4 + 2 * x ^ 2 ≤ 1) := by
  constructor
  · rw [← mul_le_mul_iff_right₀ hx]
    constructor <;> intro a <;> nlinarith
  · unfold vertex
    rw [le_div_iff₀ hc, ← mul_le_mul_iff_right₀ (show 0 < 2 * x ^ 2 by positivity)]
    have h1 : 4 * x ^ 2 * c ^ 2 = (1 + x ^ 2) ^ 2 := by
      rw [← h]
      ring
    have h2 := congrArg (fun z : ℝ => x ^ 2 * z) h
    constructor <;> intro a <;> linarith

end Passage
