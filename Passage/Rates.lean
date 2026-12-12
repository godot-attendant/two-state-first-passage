module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Geometry of the two-state rate domain

The numbers p and q are the directional geometric means. All rates are strictly
positive. The sum of the four rates can be any real number at least 2(p+q).
-/

@[expose] public section

noncomputable section

namespace Passage

/-- Dimensionless one-cycle variance t at given geometric means p, q and total rate a. -/
def param (p q a : ℝ) : ℝ :=
  (p ^ 2 + q ^ 2) / (p ^ 2 - q ^ 2) - 2 * (p ^ 2 - q ^ 2) / a ^ 2

private theorem diff_sq_pos {p q : ℝ} (hp : q < p) (hq : 0 < q) :
    0 < p ^ 2 - q ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < p + q by linarith)]

/-- At uniform directional rates the variance equals the closed left endpoint. -/
theorem param_uniform {p q : ℝ} (hp : q < p) (hq : 0 < q) :
    param p q (p + p + q + q) = (p + q) / (2 * (p - q)) := by
  have h₁ := diff_sq_pos hp hq
  have h₂ := sub_pos.mpr hp
  have h₃ : 0 < p + p + q + q := by linarith
  unfold param
  rw [div_sub_div _ _ h₁.ne' (sq_pos_of_pos h₃).ne',
      div_eq_div_iff (mul_pos h₁ (sq_pos_of_pos h₃)).ne' (mul_pos (by norm_num) h₂).ne']
  ring

/-- Increasing the total rate at fixed directional products strictly increases t. -/
theorem param_strict {p q a b : ℝ} (hp : q < p) (hq : 0 < q)
    (ha : 0 < a) (hab : a < b) : param p q a < param p q b := by
  unfold param
  exact sub_lt_sub_left
    (div_lt_div_of_pos_left (mul_pos (by norm_num) (diff_sq_pos hp hq))
      (sq_pos_of_pos ha) (by nlinarith)) _

private theorem sum_bound {u v p : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hprod : u * v = p ^ 2) : p + p ≤ u + v := by
  by_contra! h
  nlinarith [sq_nonneg (u - v), mul_pos (sub_pos.mpr h)
    (show 0 < p + p + (u + v) by linarith)]

private theorem sum_eq {u v p : ℝ} (hprod : u * v = p ^ 2)
    (hs : p + p = u + v) : u = p ∧ v = p := by
  have h : (u - v) ^ 2 = 0 := by nlinarith [congrArg (fun x : ℝ => x ^ 2) hs]
  have huv : u - v = 0 := sq_eq_zero_iff.mp h
  constructor <;> linarith

/-- Equality in the variance bound determines all four rates at fixed products. -/
theorem param_eq_lower_iff {p q u v w z : ℝ} (hp : q < p) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) :
    param p q (u + v + w + z) = (p + q) / (2 * (p - q)) ↔
      u = p ∧ v = p ∧ w = q ∧ z = q := by
  rw [← param_uniform hp hq]
  constructor
  · intro he
    have h₁ := sum_bound hu hv huv
    have h₂ := sum_bound hw hz hwz
    have hs : u + v + w + z ≤ p + p + q + q := by
      by_contra! h
      exact (param_strict hp hq (by linarith) h).ne he.symm
    obtain ⟨hu', hv'⟩ := sum_eq huv (by linarith)
    exact ⟨hu', hv', sum_eq hwz (by linarith)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Explicit inverse of the sum map for one pair with fixed product. -/
theorem pair_at_sum {p s : ℝ} (hp : 0 < p) (hs : p + p ≤ s) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u * v = p ^ 2 ∧ u + v = s := by
  let d := Real.sqrt ((s / 2) ^ 2 - p ^ 2)
  have hs' : 0 < s / 2 := by linarith
  have hd : d ^ 2 = (s / 2) ^ 2 - p ^ 2 := Real.sq_sqrt (by nlinarith)
  have hl : d < s / 2 := by
    by_contra! h
    nlinarith [sq_pos_of_pos hp]
  refine ⟨s / 2 + d, s / 2 - d, add_pos_of_pos_of_nonneg hs' (Real.sqrt_nonneg _),
    sub_pos.mpr hl, ?_, ?_⟩
  · nlinarith
  · ring

/-- Exact image of the positive rate quadruples under the variance map. -/
theorem feasible {p q t : ℝ} (hp : q < p) (hq : 0 < q) :
    (∃ u v w z : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧
      u * v = p ^ 2 ∧ w * z = q ^ 2 ∧ param p q (u + v + w + z) = t) ↔
    (p + q) / (2 * (p - q)) ≤ t ∧ t < (p ^ 2 + q ^ 2) / (p ^ 2 - q ^ 2) := by
  have h₀ : 0 < p + p + q + q := by linarith
  have hΔ : 0 < 2 * (p ^ 2 - q ^ 2) := mul_pos (by norm_num) (diff_sq_pos hp hq)
  rw [← param_uniform hp hq]
  constructor
  · rintro ⟨u, v, w, z, hu, hv, hw, hz, huv, hwz, rfl⟩
    constructor
    · have h : p + p + q + q ≤ u + v + w + z := by
        linarith [sum_bound hu hv huv, sum_bound hw hz hwz]
      rcases h.eq_or_lt with he | hl
      · exact (congrArg (param p q) he).le
      · exact (param_strict hp hq h₀ hl).le
    · exact sub_lt_self _ (div_pos hΔ (sq_pos_of_pos (by positivity)))
  · rintro ⟨hl, hr⟩
    let B := (p ^ 2 + q ^ 2) / (p ^ 2 - q ^ 2)
    have hgap : 0 < B - t := sub_pos.mpr hr
    let a := Real.sqrt (2 * (p ^ 2 - q ^ 2) / (B - t))
    have ha : 0 < a := Real.sqrt_pos.2 (div_pos hΔ hgap)
    have hsq : a ^ 2 = 2 * (p ^ 2 - q ^ 2) / (B - t) :=
      Real.sq_sqrt (div_pos hΔ hgap).le
    have he : param p q a = t := by
      change B - 2 * (p ^ 2 - q ^ 2) / a ^ 2 = t
      have hdiv : 2 * (p ^ 2 - q ^ 2) / a ^ 2 = B - t := by
        apply (div_eq_iff (sq_pos_of_pos ha).ne').2
        rw [mul_comm (B - t)]
        exact ((eq_div_iff hgap.ne').1 hsq).symm
      rw [hdiv]
      ring
    have hs : p + p + q + q ≤ a := by
      by_contra! h
      exact (param_strict hp hq ha h).not_ge (he ▸ hl)
    obtain ⟨u, v, hu, hv, huv, hsum⟩ :=
      pair_at_sum (hq.trans hp) (show p + p ≤ a - q - q by linarith)
    refine ⟨u, v, q, q, hu, hv, hq, hq, huv, (sq q).symm, ?_⟩
    rwa [show u + v + q + q = a by linarith]

end Passage
