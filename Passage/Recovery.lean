module

public import Passage.Joint

/-!
# Identifying the entire time-rescaled transform

Knowing the affinity and two scaled shape statistics fixes all
nonnegative Laplace values once the mean crossing time is set to one.
The two observations may even use different integer targets.
-/

@[expose] public section

noncomputable section

namespace Passage.Rates

theorem bias_of_affinity (a : Rates) :
    bias a.p a.q = (Real.exp a.affinity + 1) / (Real.exp a.affinity - 1) := by
  have hq := a.q_pos
  have hp := a.q_lt_p
  have hpos : 0 < a.p := hq.trans hp
  have hd : 0 < a.p ^ 2 - a.q ^ 2 := by nlinarith
  rw [a.affinity_eq, aff, Real.exp_log (by positivity)]
  unfold bias
  have hd' : 0 < a.p ^ 2 / a.q ^ 2 - 1 := sub_pos.mpr
    ((one_lt_div (by positivity)).mpr (by linarith))
  rw [div_eq_div_iff hd.ne' hd'.ne']
  field_simp

theorem parameter_bounds (a : Rates) :
    1 / bias a.p a.q < 1 / a.varianceParameter ∧ 1 / a.varianceParameter < 2 := by
  obtain ⟨_, hl, he, _, hb⟩ := domain a.q_lt_p a.q_pos
  exact ⟨one_div_lt_one_div_of_lt a.variance_pos a.variance_bounds.2,
    (one_div_le_one_div_of_le hl a.variance_bounds.1).trans_lt (he ▸ hb : 1 / low a.p a.q < 2)⟩

/-- The affinity and the two higher statistics fix the one-cycle randomness. -/
theorem variance_identified {a b : Rates} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ha : a.affinity = b.affinity) (hs : a.skewness k = b.skewness l)
    (hg : a.excess k = b.excess l) : a.varianceParameter = b.varianceParameter := by
  have hc : bias a.p a.q = bias b.p b.q := by rw [a.bias_of_affinity, b.bias_of_affinity, ha]
  obtain ⟨s₁, g₁⟩ := a.normalized hk
  obtain ⟨s₂, g₂⟩ := b.normalized hl
  rw [ha, hs, hc] at s₁
  rw [ha, hg, hc] at g₁
  obtain ⟨h, h'⟩ := a.parameter_bounds
  rw [hc] at h
  have e := joint_injective b.bias_gt h h' b.parameter_bounds.1 b.parameter_bounds.2
    (s₁.symm.trans s₂) (g₁.symm.trans g₂)
  simpa only [one_div, inv_inj] using e

theorem rescaled_transform (a : Rates) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    a.transform m (r / a.scale) = Real.exp (-a.g r) ^ m := by
  unfold transform
  rw [(a.paths_tendsto (div_nonneg hr a.scale_pos.le) m).limUnder_eq,
    mul_div_cancel₀ _ a.scale_pos.ne']
  rfl

/-- Recovery for every nonnegative argument and every target, with each
model measured in units of its own one-cycle mean time. -/
theorem transform_identified {a b : Rates} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ha : a.affinity = b.affinity) (hs : a.skewness k = b.skewness l)
    (hg : a.excess k = b.excess l) (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    a.transform m (r / a.scale) = b.transform m (r / b.scale) := by
  rw [a.rescaled_transform m hr, b.rescaled_transform m hr]
  unfold g
  rw [variance_identified hk hl ha hs hg, a.bias_of_affinity, b.bias_of_affinity, ha]

end Passage.Rates
