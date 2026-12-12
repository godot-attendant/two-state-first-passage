module

public import Passage.Identification
public import Passage.Physical

/-!
# The joint image at fixed affinity

We map the actual transform derivatives to the two polynomials, and
prove an existence-and-uniqueness statement for the curve parameter.
-/

@[expose] public section

noncomputable section

namespace Passage

/-- The two plotted ratios, evaluated directly on a positive four-rate model. -/
theorem Rates.normalized (a : Rates) {k : ℕ} (hk : 0 < k) :
    a.skewness k ^ 2 / a.affinity = skew (bias a.p a.q) (1 / a.varianceParameter) ∧
    a.excess k / a.affinity = kurt (bias a.p a.q) (1 / a.varianceParameter) := by
  obtain ⟨hs, he⟩ := a.metrics hk
  obtain ⟨fs, fe⟩ := formulas a.bias_gt a.variance_pos
  have hA := a.affinity_pos
  have ht := a.variance_pos
  unfold Rates.g at hs he
  rw [hs, he, fs, fe, Real.sq_sqrt (by unfold skew; positivity)]
  constructor <;> field_simp

/-- A pair of normalized observations is realized at affinity A if and only if
there is a unique feasible reciprocal variance with those polynomial values. -/
theorem physical_joint {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : 0 < k) (f g : ℝ) :
    let p := Real.exp (A / 2)
    let c := bias p 1
    (∃ a : Rates, a.affinity = A ∧ a.skewness k ^ 2 / A = f ∧ a.excess k / A = g) ↔
      ∃! y : ℝ, 1 / c < y ∧ y ≤ cap p 1 ∧ skew c y = f ∧ kurt c y = g := by
  intro p c
  obtain ⟨hp, hpa⟩ := representative hA
  obtain ⟨hc, _, _, _, hb⟩ := domain hp zero_lt_one
  constructor
  · rintro ⟨a, ha, hf, hg⟩
    rw [← ha, (a.normalized hk).1] at hf
    rw [← ha, (a.normalized hk).2] at hg
    have hr : realizes a.p a.q f g := by
      refine ⟨a.u, a.v, a.w, a.z, a.hu, a.hv, a.hw, a.hz, a.forward, a.backward, ?_⟩
      obtain ⟨fs, fe⟩ := formulas a.bias_gt a.variance_pos
      exact ⟨fs.trans hf, fe.trans hg⟩
    have eq := a.affinity_eq.symm.trans (ha.trans hpa.symm)
    have hm := (same_image a.q_lt_p a.q_pos hp zero_lt_one eq f g).mp hr
    obtain ⟨y, hy, hy', hfy, hgy⟩ := (joint_iff hp zero_lt_one f g).mp hm
    refine ⟨y, ⟨hy, hy', hfy, hgy⟩, ?_⟩
    rintro z ⟨hz, hz', hfz, hgz⟩
    exact joint_injective hc hz (hz'.trans_lt hb) hy (hy'.trans_lt hb)
      (hfz.trans hfy.symm) (hgz.trans hgy.symm)
  · rintro ⟨y, ⟨hy, hy', hfy, hgy⟩, _⟩
    have hr := (joint_iff hp zero_lt_one f g).mpr ⟨y, hy, hy', hfy, hgy⟩
    have hat : atAffinity A (Real.sqrt (A * f)) (A * g) :=
      ⟨p, 1, f, g, hp, zero_lt_one, hpa, hr, rfl, rfl⟩
    obtain ⟨a, ha, hs, he⟩ := (physical_iff hk _ _ _).mp hat
    have hy0 : 0 < y := (one_div_pos.mpr (show 0 < c by dsimp [c, p]; linarith)).trans hy
    have hf : 0 ≤ f := by rw [← hfy]; unfold skew; positivity
    refine ⟨a, ha, ?_, ?_⟩
    · rw [hs, Real.sq_sqrt (by positivity)]
      field_simp
    · rw [he]
      field_simp

end Passage
