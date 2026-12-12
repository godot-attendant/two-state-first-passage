module

public import Passage.Envelope
public import Passage.Threshold
public import Passage.PassageLimit

/-! Passing from fixed products to fixed thermodynamic affinity.
    S is the scaled skewness, K the scaled excess kurtosis. -/

@[expose] public section

noncomputable section

namespace Passage

/-- Thermodynamic affinity as a function of the two geometric means. -/
def aff (p q : ℝ) := Real.log (p ^ 2 / q ^ 2)

/-- Affinity at which the skewness maximizer moves into the open interval. -/
def critS : ℝ := 2 * Real.log ((1 + 1 / Real.sqrt 3) / (1 - 1 / Real.sqrt 3))

/-- Affinity at which the excess kurtosis maximizer moves into the open interval. -/
def critK : ℝ := 2 * Real.log
  ((1 + Real.sqrt (Real.sqrt 2 - 1)) / (1 - Real.sqrt (Real.sqrt 2 - 1)))

/-- Exact log-affinity tests for optimality of the uniform rates. -/
theorem transitions {p q : ℝ} (hp : q < p) (hq : 0 < q) :
    (skew (bias p q) (cap p q) = sMax p q ↔ aff p q ≤ critS) ∧
    (kurt (bias p q) (cap p q) = kMax p q ↔ aff p q ≤ critK) :=
  ⟨(uniform_switches hp hq).1.trans (affinity_thresholds hp hq).1,
    (uniform_switches hp hq).2.trans (affinity_thresholds hp hq).2⟩

/-- The third derivative has the sign required to recover the signed skewness. -/
theorem positive_third {p q t : ℝ} (hp : q < p) (hq : 0 < q)
    (ht : low p q ≤ t) :
    0 < iteratedDeriv 3 (branch (bias p q) t) 0 := by
  obtain ⟨hc, hl, he, _, hb⟩ := domain hp hq
  obtain ⟨hd, h0, heq⟩ := regular hc t
  rw [(jet_solution _ _ _ hd h0 heq).2.2.1]
  have ht0 := hl.trans_le ht
  have h : 1 / t < 3 * bias p q :=
    (one_div_le_one_div_of_le hl ht).trans_lt (by rw [he]; linarith)
  exact sub_pos.mpr ((div_lt_iff₀ ht0).mp h)

/-- Matching the log ratio of the directional products matches the entire joint image. -/
theorem same_image {p q P Q : ℝ} (hp : q < p) (hq : 0 < q)
    (hP : Q < P) (hQ : 0 < Q) (h : aff p q = aff P Q) (S K : ℝ) :
    realizes p q S K ↔ realizes P Q S K := by
  have hp0 := hq.trans hp
  have hP0 := hQ.trans hP
  have e : (p / q) ^ 2 = (P / Q) ^ 2 := by
    rw [div_pow, div_pow]
    unfold aff at h
    simpa only [Real.exp_log (show 0 < p ^ 2 / q ^ 2 by positivity),
      Real.exp_log (show 0 < P ^ 2 / Q ^ 2 by positivity)] using congrArg Real.exp h
  have hrat := (sq_eq_sq₀ (div_pos hp0 hq).le (div_pos hP0 hQ).le).mp e
  have hb : bias p q = bias P Q := by
    have h₁ : 0 < p ^ 2 - q ^ 2 := by nlinarith
    have h₂ : 0 < P ^ 2 - Q ^ 2 := by nlinarith
    unfold bias
    rw [div_eq_div_iff h₁.ne' h₂.ne']
    rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)] at e
    linarith only [e]
  have hx : cap p q = cap P Q := by
    unfold cap coord
    rw [div_eq_div_iff hq.ne' hQ.ne'] at hrat
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith only [hrat]
  rw [joint_iff hp hq, joint_iff hP hQ, hb, hx]

/-- Allows both products to vary freely under a single log-ratio constraint. -/
def atAffinity (A S K : ℝ) : Prop :=
  ∃ p q s k : ℝ, q < p ∧ 0 < q ∧ aff p q = A ∧ realizes p q s k ∧
    S = Real.sqrt (A * s) ∧ K = A * k

theorem representative {A : ℝ} (ha : 0 < A) :
    1 < Real.exp (A / 2) ∧ aff (Real.exp (A / 2)) 1 = A := by
  refine ⟨Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
  unfold aff
  rw [one_pow, div_one, Real.log_pow, Real.log_exp]
  norm_num
  ring

/-- Upper bounds and attainment for the physical, threshold-scaled observables. -/
theorem fixed_affinity {A : ℝ} (ha : 0 < A) :
    let p := Real.exp (A / 2)
    let Sm := Real.sqrt (A * sMax p 1)
    let Km := A * kMax p 1
    (∀ S K, atAffinity A S K → S ≤ Sm ∧ K ≤ Km) ∧
    (∃ K, atAffinity A Sm K) ∧ (∃ S, atAffinity A S Km) := by
  intro p Sm Km
  obtain ⟨hp, hA⟩ := representative ha
  obtain ⟨bound, ⟨k, hk⟩, ⟨s, hs⟩, _⟩ := sharp hp zero_lt_one
  refine ⟨?_, ⟨A * k, p, 1, _, k, hp, zero_lt_one, hA, hk, rfl, rfl⟩,
    ⟨Real.sqrt (A * s), p, 1, s, _, hp, zero_lt_one, hA, hs, rfl, rfl⟩⟩
  rintro S K ⟨P, Q, s', k', hP, hQ, h', hr, rfl, rfl⟩
  have same := (same_image hP hQ hp zero_lt_one (h'.trans hA.symm) s' k').mp hr
  obtain ⟨hS, hK⟩ := bound _ _ same
  exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hS ha.le),
    mul_le_mul_of_nonneg_left hK ha.le⟩

end Passage
