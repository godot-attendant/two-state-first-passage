module

public import Passage.Branch
public import Passage.Rates

/-! The joint image and both sharp maxima at arbitrary fixed positive directional products.
    An explicit inverse construction supplies the maximizing rates. -/

@[expose] public section

noncomputable section

namespace Passage

/-- The affinity coordinate c = coth(A/2). -/
def bias (p q : ℝ) := (p ^ 2 + q ^ 2) / (p ^ 2 - q ^ 2)

/-- The affinity coordinate x = tanh(A/4). -/
def coord (p q : ℝ) := (p - q) / (p + q)

/-- Upper endpoint b = 2x of the reciprocal-variance interval. -/
def cap (p q : ℝ) := 2 * coord p q

/-- Lower endpoint 1/b of the variance interval. -/
def low (p q : ℝ) := (p + q) / (2 * (p - q))

/-- Optimizer of F on the feasible interval. -/
def sArg (p q : ℝ) := min (cap p q) (bias p q)

/-- Optimizer of G on the feasible interval. -/
def kArg (p q : ℝ) := min (cap p q) (vertex (bias p q))

/-- Sharp upper bound for S²/A. -/
def sMax (p q : ℝ) := skew (bias p q) (sArg p q)

/-- Sharp upper bound for K/A. -/
def kMax (p q : ℝ) := kurt (bias p q) (kArg p q)

/-- Realizability of a normalized pair by finite rates with the specified products. -/
def realizes (p q S K : ℝ) : Prop :=
  ∃ u v w z : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < z ∧ u * v = p ^ 2 ∧ w * z = q ^ 2 ∧
    sqRatio (branch (bias p q) (param p q (u + v + w + z))) = S ∧
    kRatio (branch (bias p q) (param p q (u + v + w + z))) = K

variable {p q : ℝ}

/-- Strict inequalities and reciprocal relation for the feasible endpoints. -/
theorem domain (hp : q < p) (hq : 0 < q) :
    1 < bias p q ∧ 0 < low p q ∧ 1 / low p q = cap p q ∧
    1 / bias p q < cap p q ∧ cap p q < 2 := by
  have h₁ : 0 < p - q := sub_pos.mpr hp
  have h₂ : 0 < p + q := by linarith
  have h₃ : 0 < p ^ 2 - q ^ 2 := by nlinarith [mul_pos h₁ h₂]
  have hlow : 0 < low p q := div_pos h₂ (by positivity)
  have he : 1 / low p q = cap p q := by
    unfold low cap coord
    rw [one_div_div, mul_div_assoc]
  have hl : low p q < bias p q := by
    have h := (feasible (t := low p q) hp hq).mp
      ⟨p, p, q, q, hq.trans hp, hq.trans hp, hq, hq, (sq p).symm, (sq q).symm, param_uniform hp hq⟩
    exact h.2
  refine ⟨?_, hlow, he, he ▸ one_div_lt_one_div_of_lt hlow hl, ?_⟩
  · unfold bias
    rw [lt_div_iff₀ h₃]
    nlinarith
  · unfold cap coord
    have : (p - q) / (p + q) < 1 := (div_lt_iff₀ h₂).mpr (by linarith)
    linarith

/-- Complete joint image of the two normalized statistics. -/
theorem joint_iff (hp : q < p) (hq : 0 < q) (S K : ℝ) :
    realizes p q S K ↔
      ∃ y : ℝ, 1 / bias p q < y ∧ y ≤ cap p q ∧
        skew (bias p q) y = S ∧ kurt (bias p q) y = K := by
  obtain ⟨hc, hl, he, _, _⟩ := domain hp hq
  constructor
  · rintro ⟨u, v, w, z, hu, hv, hw, hz, h₁, h₂, rfl, rfl⟩
    let t := param p q (u + v + w + z)
    obtain ⟨ht, ht'⟩ := (feasible (t := t) hp hq).mp ⟨u, v, w, z, hu, hv, hw, hz, h₁, h₂, rfl⟩
    have ht0 := hl.trans_le ht
    obtain ⟨hs, hk⟩ := formulas hc ht0
    exact ⟨1 / t, one_div_lt_one_div_of_lt ht0 ht',
      (one_div_le_one_div_of_le hl ht).trans_eq he, hs.symm, hk.symm⟩
  · rintro ⟨y, hy, hy', rfl, rfl⟩
    have hc0 : 0 < bias p q := by linarith
    have hy0 := (one_div_pos.mpr hc0).trans hy
    have hr : low p q ≤ 1 / y := by
      simpa using one_div_le_one_div_of_le hy0 (hy'.trans_eq he.symm)
    have hr' : 1 / y < bias p q := by
      simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hc0) hy
    obtain ⟨u, v, w, z, hu, hv, hw, hz, h₁, h₂, h₃⟩ :=
      (feasible (t := 1 / y) hp hq).mpr ⟨hr, hr'⟩
    refine ⟨u, v, w, z, hu, hv, hw, hz, h₁, h₂, ?_⟩
    rw [h₃]
    simpa using formulas hc (one_div_pos.mpr hy0)

/-- Both envelopes are maxima over finite positive rate quadruples.
    The last conjunct gives the exact condition for attaining both simultaneously. -/
theorem sharp (hp : q < p) (hq : 0 < q) :
    (∀ S K, realizes p q S K → S ≤ sMax p q ∧ K ≤ kMax p q) ∧
    (∃ K, realizes p q (sMax p q) K) ∧ (∃ S, realizes p q S (kMax p q)) ∧
    (realizes p q (sMax p q) (kMax p q) ↔ cap p q ≤ bias p q) := by
  obtain ⟨hc, _, _, hb, h₂⟩ := domain hp hq
  obtain ⟨h1, h2⟩ := vertex_order hc
  have hs : 1 / bias p q < sArg p q := lt_min hb h1
  have hk : 1 / bias p q < kArg p q := lt_min hb (h1.trans h2)
  refine ⟨?_, ⟨_, (joint_iff hp hq _ _).mpr ⟨_, hs, min_le_left _ _, rfl, rfl⟩⟩,
    ⟨_, (joint_iff hp hq _ _).mpr ⟨_, hk, min_le_left _ _, rfl, rfl⟩⟩, ?_⟩
  · intro S K h
    obtain ⟨y, _, hy, rfl, rfl⟩ := (joint_iff hp hq _ _).mp h
    have hmax := optimal hc h₂ hy
    exact ⟨hmax.1.1, hmax.2.1⟩
  · constructor
    · intro h
      obtain ⟨y, _, hy, hS, hK⟩ := (joint_iff hp hq _ _).mp h
      have hmax := optimal hc h₂ hy
      have eq := ((hmax.1.2).mp hS).symm.trans ((hmax.2.2).mp hK)
      by_contra! hgt
      rw [min_eq_right hgt.le] at eq
      exact (lt_min hgt h2).ne eq
    · intro h
      apply (joint_iff hp hq _ _).mpr
      refine ⟨_, hb, le_rfl, ?_, ?_⟩
      · unfold sMax sArg
        rw [min_eq_left h]
      · unfold kMax kArg
        rw [min_eq_left (h.trans h2.le)]

/-- The uniform endpoint is optimal precisely below the stated polynomial thresholds. -/
theorem uniform_switches (hp : q < p) (hq : 0 < q) :
    (skew (bias p q) (cap p q) = sMax p q ↔ 3 * coord p q ^ 2 ≤ 1) ∧
    (kurt (bias p q) (cap p q) = kMax p q ↔
       coord p q ^ 4 + 2 * coord p q ^ 2 ≤ 1) := by
  obtain ⟨hc, _, _, _, hb⟩ := domain hp hq
  have h₁ : 0 < p - q := sub_pos.mpr hp
  have h₂ : 0 < p + q := by linarith
  have h₃ : 0 < p ^ 2 - q ^ 2 := by nlinarith [mul_pos h₁ h₂]
  have hx : 0 < coord p q := div_pos h₁ h₂
  have hE : 2 * coord p q * bias p q = 1 + coord p q ^ 2 := by
    unfold coord bias
    field_simp
    ring
  obtain ⟨hs, hk⟩ := switches hx (show 0 < bias p q by linarith) hE
  have opt := optimal hc hb (le_refl (cap p q))
  exact ⟨opt.1.2.trans (eq_comm.trans (min_eq_left_iff.trans hs)),
    opt.2.2.trans (eq_comm.trans (min_eq_left_iff.trans hk))⟩

end Passage
