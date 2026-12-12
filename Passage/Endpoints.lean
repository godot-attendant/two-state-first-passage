module

public import Passage.Tradeoff
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The lower envelopes and when finite rates attain them

The two endpoint comparisons reduce to sign tests in x = tanh(A/4).
The lower endpoint in y is excluded. Thus equality is possible only
at the uniform endpoint b, including ties between the endpoints.
-/

@[expose] public section

namespace Passage

/-- Polynomial controlling the lower skewness crossover, evaluated at x². -/
def cross (r : ℝ) : ℝ := r ^ 4 - 12 * r ^ 3 - 18 * r ^ 2 - 12 * r + 9

/-- Exact differences between the two endpoint values. -/
theorem endpoint_differences {x c : ℝ} (hx : 0 < x) (h : 2 * x * c = 1 + x ^ 2) :
    skew c (2 * x) - skew c (1 / c) =
      x * cross (x ^ 2) / (2 * (1 + x ^ 2) ^ 3) ∧
    kurt c (2 * x) - kurt c (1 / c) = 6 * x * (1 - 2 * x ^ 2) / (1 + x ^ 2) := by
  have eq : c = (1 + x ^ 2) / (2 * x) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [eq]
  unfold skew kurt cross
  constructor <;> field_simp <;> ring

private theorem endpoint_iff {l b v y : ℝ} (hy : l < y) (hy' : y ≤ b) (f : ℝ → ℝ)
    (inc : ∀ {a d : ℝ}, a < d → d ≤ v → f a < f d)
    (dec : ∀ {a d : ℝ}, v ≤ a → a < d → d ≤ b → f d < f a) :
    f y = min (f l) (f b) ↔ y = b ∧ f b ≤ f l := by
  constructor
  · intro he
    have hb : y = b := by
      by_contra h
      rcases le_total y v with h' | h'
      · exact (inc hy h').not_ge (he.trans_le (min_le_left _ _))
      · exact (dec h' (lt_of_le_of_ne hy' h) le_rfl).not_ge (he.trans_le (min_le_right _ _))
    subst y
    exact ⟨rfl, he.trans_le (min_le_left _ _)⟩
  · rintro ⟨rfl, h⟩
    exact (min_eq_right h).symm

/-- Exact equality tests for the two infima on the physical interval. -/
theorem lower_attainment {c x y : ℝ} (hc : 1 < c) (hx : 0 < x) (hb : 2 * x < 2)
    (h : 2 * x * c = 1 + x ^ 2) (hy : 1 / c < y) (hy' : y ≤ 2 * x) :
    (skew c y = min (skew c (1 / c)) (skew c (2 * x)) ↔
      y = 2 * x ∧ cross (x ^ 2) ≤ 0) ∧
    (kurt c y = min (kurt c (1 / c)) (kurt c (2 * x)) ↔
      y = 2 * x ∧ 1 ≤ 2 * x ^ 2) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨hs, hg⟩ := endpoint_differences hx h
  constructor
  · rw [endpoint_iff (v := c) hy hy' _ (skew_increasing hc0)
      (fun hu huv hv => skew_decreasing hc hu huv (hv.trans_lt hb))]
    apply and_congr_right
    intro _
    rw [← sub_nonpos, hs, div_le_iff₀ (by positivity), zero_mul,
      ← mul_zero x, mul_le_mul_iff_right₀ hx, mul_zero]
  · rw [endpoint_iff (v := vertex c) hy hy' _ (kurt_increasing hc0)
      (fun hu huv _ => kurt_decreasing hc0 hu huv)]
    apply and_congr_right
    intro _
    rw [← sub_nonpos, hg, div_le_iff₀ (by positivity), zero_mul,
      ← mul_zero (6 * x), mul_le_mul_iff_right₀ (by positivity), sub_nonpos]

/-- The quartic has a single crossing on the physical interval. -/
theorem cross_decreasing {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    cross s < cross r := by
  have h : cross r - cross s = (s - r) * (12 + 18 * (r + s) +
      (12 - r - s) * (r ^ 2 + s ^ 2) + 12 * r * s) := by
    unfold cross
    ring
  have h₁ : 0 < 12 - r - s := by linarith
  have h₂ := sub_pos.mpr hrs
  have h₃ := hr.trans_lt hrs
  rw [← sub_pos, h]
  positivity

/-- There is exactly one crossing between the two lower skewness branches. -/
theorem cross_unique : ∃! r : ℝ, 0 < r ∧ r < 1 ∧ cross r = 0 := by
  have hc : Continuous cross := by unfold cross; fun_prop
  have h0 : 0 < cross 0 := by norm_num [cross]
  have h1 : cross 1 < 0 := by norm_num [cross]
  obtain ⟨r, ⟨hr, hr'⟩, he⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (cross 1) (cross 0) from ⟨h1.le, h0.le⟩)
  have hl : 0 < r := lt_of_le_of_ne hr (by intro eq; rw [← eq] at he; linarith)
  have hu : r < 1 := lt_of_le_of_ne hr' (by intro eq; rw [eq] at he; linarith)
  refine ⟨r, ⟨hl, hu, he⟩, ?_⟩
  rintro z ⟨hz, hz', he'⟩
  rcases lt_trichotomy z r with h | h | h
  · exact ((cross_decreasing hz.le h hr').ne (he.trans he'.symm)).elim
  · exact h
  · exact ((cross_decreasing hr h hz'.le).ne (he'.trans he.symm)).elim

end Passage
