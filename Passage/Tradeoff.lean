module

public import Passage.Envelope
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Geometry of the two-observable curve

At fixed affinity all attainable points are indexed by `1/c < y ≤ b`.
This module gives the Pareto frontier for maximizing both statistics,
and the two greatest lower bounds (including the excluded left endpoint).
-/

@[expose] public section

noncomputable section

open Set

namespace Passage

theorem skew_decreasing {c y z : ℝ} (hc : 1 < c) (hy : c ≤ y)
    (hyz : y < z) (hz : z < 2) : skew c z < skew c y := by
  have eq : skew c y - skew c z =
      (z - y) * ((y - c) * 3 * (3 * c - y) + (z - y) * (6 * c - 2 * y - z)) := by
    unfold skew
    ring
  have h1 := sub_nonneg.mpr hy
  have h2 := sub_pos.mpr hyz
  have h3 : 0 < 3 * c - y := by linarith
  have h4 : 0 < 6 * c - 2 * y - z := by linarith
  rw [← sub_pos, eq]
  positivity

theorem kurt_decreasing {c y z : ℝ} (hc : 0 < c) (hy : vertex c ≤ y)
    (hyz : y < z) : kurt c z < kurt c y := by
  have hsq : (vertex c - y) ^ 2 < (vertex c - z) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hyz) (show 0 < z + y - 2 * vertex c by linarith)]
  linarith only [kurt_gap hc y, kurt_gap hc z, mul_lt_mul_of_pos_left hsq hc]

/-- Pareto efficiency for *increasing* both scaled statistics.
The first coordinate is the squared scaled skewness divided by A. -/
def Efficient (c b y : ℝ) : Prop :=
  ∀ z ∈ Ioc (1 / c) b, skew c y ≤ skew c z → kurt c y ≤ kurt c z →
    skew c z ≤ skew c y ∧ kurt c z ≤ kurt c y

/-- Exact interval of Pareto-efficient reciprocal variances. -/
theorem frontier {c b y : ℝ} (hc : 1 < c) (hb : b < 2) (hy : y ∈ Ioc (1 / c) b) :
    Efficient c b y ↔ y ∈ Icc (min b c) (min b (vertex c)) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨_, hv⟩ := vertex_order hc
  constructor
  · intro h
    constructor
    · by_contra! hlt
      have hs := skew_increasing hc0 hlt (min_le_right _ _)
      have hk := kurt_increasing hc0 hlt ((min_le_right _ _).trans hv.le)
      exact hs.not_ge (h _ ⟨hy.1.trans hlt, min_le_left _ _⟩ hs.le hk.le).1
    · by_contra! hgt
      have hm : min b (vertex c) = vertex c := min_eq_right (by
        by_contra! he
        rw [min_eq_left he.le] at hgt
        exact hgt.not_ge hy.2)
      rw [hm] at hgt
      have hs := skew_decreasing hc hv.le hgt (hy.2.trans_lt hb)
      have hk := kurt_decreasing hc0 le_rfl hgt
      have hlow := (vertex_order hc).1.trans hv
      exact hk.not_ge (h _ ⟨hlow, hgt.le.trans hy.2⟩ hs.le hk.le).2
  · intro h z hz hs hk
    rcases lt_trichotomy z y with hlt | heq | hgt
    · exact (kurt_increasing hc0 hlt (h.2.trans (min_le_right _ _))).not_ge hk |>.elim
    · subst z
      exact ⟨le_rfl, le_rfl⟩
    · have hc' : c ≤ y := by
        rcases min_le_iff.mp h.1 with hby | hcy
        · exact (hgt.not_ge (hz.2.trans hby)).elim
        · exact hcy
      exact (skew_decreasing hc hc' hgt (hz.2.trans_lt hb)).not_ge hs |>.elim

/-- A continuous unimodal function on a half-open interval has the same
infimum as on its closure. Its lower endpoint need not be attainable. -/
private theorem endpoint_glb {l b v : ℝ} (hl : l < b) (f : ℝ → ℝ) (hf : Continuous f)
    (inc : ∀ {x y : ℝ}, x < y → y ≤ v → f x < f y)
    (dec : ∀ {x y : ℝ}, v ≤ x → x < y → y ≤ b → f y < f x) :
    IsGLB (f '' Ioc l b) (min (f l) (f b)) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    rcases le_total x v with h | h
    · exact (min_le_left _ _).trans (inc hx.1 h).le
    · rcases hx.2.eq_or_lt with he | hlt
      · rw [he]
        exact min_le_right _ _
      · exact (min_le_right _ _).trans (dec h hlt le_rfl).le
  · intro z hz
    have hd : Icc l b ⊆ {x | z ≤ f x} := by
      rw [← closure_Ioc hl.ne]
      exact closure_minimal (fun x hx => hz ⟨x, hx, rfl⟩) (isClosed_le continuous_const hf)
    exact le_min (hd ⟨le_rfl, hl.le⟩) (hd ⟨hl.le, le_rfl⟩)

/-- Greatest lower bounds of both normalized statistics on the half-open image. -/
theorem lower_envelopes {c b : ℝ} (hc : 1 < c) (hl : 1 / c < b) (hb : b < 2) :
    IsGLB (skew c '' Ioc (1 / c) b) (min (skew c (1 / c)) (skew c b)) ∧
    IsGLB (kurt c '' Ioc (1 / c) b) (min (kurt c (1 / c)) (kurt c b)) := by
  have hc0 : 0 < c := by linarith
  refine ⟨endpoint_glb (v := c) hl _ ?_ (skew_increasing hc0) ?_,
    endpoint_glb (v := vertex c) hl _ ?_ (kurt_increasing hc0) ?_⟩
  · unfold skew
    fun_prop
  · exact fun hx hxy hy => skew_decreasing hc hx hxy (hy.trans_lt hb)
  · unfold kurt
    fun_prop
  · exact fun hx hxy _ => kurt_decreasing hc0 hx hxy

end Passage
