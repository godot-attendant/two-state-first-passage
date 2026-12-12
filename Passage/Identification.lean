module

public import Passage.Envelope

/-!
# Recovering the variance from the two higher cumulant ratios

The kurtosis determines at most two candidates, reflected about its
quadratic vertex. If both are feasible, the smaller one has larger
skewness. Thus there are no self-intersections of the joint curve.
-/

@[expose] public section

namespace Passage

/-- Equal kurtoses at distinct feasible parameters force a strict order
in the opposite direction for skewness. -/
theorem reflected_order {c y z : ℝ} (hc : 1 < c) (hy : 1 / c < y)
    (hyz : y < z) (hz : z < 2) (hg : kurt c y = kurt c z) :
    skew c z < skew c y := by
  have hc0 : 0 < c := by linarith
  have hv := (vertex_order hc).2
  have eq : vertex c = 2 * c - 1 / c := by
    unfold vertex
    field_simp
  have hsq : (vertex c - y) ^ 2 = (vertex c - z) ^ 2 := by
    apply mul_left_cancel₀ (show 3 * c ≠ 0 by positivity)
    rw [← kurt_gap hc0, ← kurt_gap hc0, hg]
  have hsum : y + z = 2 * vertex c := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> linarith
  have hc2 : c < 2 := by linarith
  have hsmall : c < 7 / c := (lt_div_iff₀ hc0).mpr (by nlinarith)
  rw [show (7 : ℝ) / c = 7 * (1 / c) by ring] at hsmall
  have hgap : (vertex c - y) ^ 2 < 3 * (vertex c - c) * (3 * c - vertex c) := by
    calc
      _ < (2 * (vertex c - c)) ^ 2 := by
        apply sq_lt_sq₀ (by linarith) (by linarith) |>.mpr
        linarith
      _ < _ := by
        have h : 4 * (vertex c - c) < 3 * (3 * c - vertex c) := by linarith
        nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hv)]
  have id : skew c y - skew c z =
      (z - y) * (3 * (vertex c - c) * (3 * c - vertex c) - (vertex c - y) ^ 2) := by
    rw [show z = 2 * vertex c - y by linarith]
    unfold skew
    ring
  rw [← sub_pos, id]
  exact mul_pos (sub_pos.mpr hyz) (sub_pos.mpr hgap)

/-- The normalized higher cumulant ratios identify the reciprocal variance. -/
theorem joint_injective {c y z : ℝ} (hc : 1 < c)
    (hy : 1 / c < y) (hy' : y < 2) (hz : 1 / c < z) (hz' : z < 2)
    (hs : skew c y = skew c z) (hg : kurt c y = kurt c z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact ((reflected_order hc hy h hz' hg).ne hs.symm).elim
  · exact h
  · exact ((reflected_order hc hz h hy' hg.symm).ne hs).elim

end Passage
