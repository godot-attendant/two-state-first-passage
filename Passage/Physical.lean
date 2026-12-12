module

public import Passage.Transform
public import Passage.Theorem

/-!
# Sharp bounds for the physical observables

The result here quantifies directly over positive rate quadruples. It uses the
signed third cumulant of the path transform, and the fourth cumulant rather
than the fourth central moment. In particular, the scale invariance and the
choice of sign in the square root follow from proofs.
-/

@[expose] public section

noncomputable section

namespace Passage
namespace Rates

variable (a : Rates)

/-- Thermodynamic affinity of a full forward cycle. -/
def affinity : ℝ := Real.log (a.u * a.v / (a.w * a.z))

/-- Threshold-scaled skewness at k whole cycles. -/
def skewness (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * a.affinity) * a.cumulant k 3 / Real.sqrt (a.cumulant k 2 ^ 3)

/-- Threshold-scaled excess kurtosis at k whole cycles. -/
def excess (k : ℕ) : ℝ :=
  (k : ℝ) * a.affinity * a.cumulant k 4 / a.cumulant k 2 ^ 2

theorem affinity_eq : a.affinity = aff a.p a.q := by
  unfold affinity aff
  rw [a.forward, a.backward]

theorem affinity_pos : 0 < a.affinity :=
  Real.log_pos ((one_lt_div (mul_pos a.hw a.hz)).mpr a.drift)

/-- The first four cumulants in physical time, with their full dependence on k. -/
theorem first_four (k : ℕ) :
    a.cumulant k 1 = (k : ℝ) * a.scale ∧
    a.cumulant k 2 = (k : ℝ) * a.scale ^ 2 * a.varianceParameter ∧
    a.cumulant k 3 = (k : ℝ) * a.scale ^ 3 *
      (3 * bias a.p a.q * a.varianceParameter - 1) ∧
    a.cumulant k 4 = (k : ℝ) * a.scale ^ 4 *
      (3 * bias a.p a.q * a.varianceParameter ^ 2 +
       6 * (2 * bias a.p a.q ^ 2 - 1) * a.varianceParameter - 3 * bias a.p a.q) := by
  obtain ⟨hd, h0, he⟩ := regular a.bias_gt a.varianceParameter
  obtain ⟨h1, h2, h3, h4⟩ := jet_solution _ _ a.g hd h0 he
  simp only [cumulant_scale, h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Identification of the signed statistics with the two derivative ratios. -/
theorem metrics {k : ℕ} (hk : 0 < k) :
    a.skewness k = Real.sqrt (a.affinity * sqRatio a.g) ∧
    a.excess k = a.affinity * kRatio a.g := by
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs := a.scale_pos
  have hA := a.affinity_pos
  have hv := a.variance_pos
  have hv' : 0 < a.cumulant k 2 := by
    rw [(a.first_four k).2.1]
    positivity
  have hd3 : 0 < iteratedDeriv 3 a.g 0 :=
    positive_third a.q_lt_p a.q_pos a.variance_bounds.1
  have h3 : 0 < a.cumulant k 3 := by
    rw [cumulant_scale]
    norm_num
    positivity
  have hsn : 0 ≤ a.skewness k := by unfold skewness; positivity
  have e : a.skewness k ^ 2 = a.affinity * sqRatio a.g := by
    unfold skewness sqRatio
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      cumulant_scale, cumulant_scale]
    -- Cancel the positive factors without requiring a sign for the fourth cumulant.
    simp only [show (-1 : ℝ) ^ (3 + 1 : ℕ) = 1 by norm_num,
      show (-1 : ℝ) ^ (2 + 1 : ℕ) = -1 by norm_num, one_mul, neg_one_mul]
    field_simp
  constructor
  · rw [← e, Real.sqrt_sq hsn]
  · unfold excess kRatio
    rw [cumulant_scale, cumulant_scale]
    simp only [show (-1 : ℝ) ^ (4 + 1 : ℕ) = -1 by norm_num,
      show (-1 : ℝ) ^ (2 + 1 : ℕ) = -1 by norm_num, neg_one_mul]
    field_simp

/-- For each rate quadruple the two scaled observables are independent of k. -/
theorem threshold_independent {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    a.skewness k = a.skewness l ∧ a.excess k = a.excess l :=
  ⟨(a.metrics hk).1.trans (a.metrics hl).1.symm,
    (a.metrics hk).2.trans (a.metrics hl).2.symm⟩

end Rates

/-- The analytic parameterization is exact for the transform of the exponential
jump law in both directions. No rate quadruples are lost or added. -/
theorem physical_iff {k : ℕ} (hk : 0 < k) (A S K : ℝ) :
    atAffinity A S K ↔
      ∃ a : Rates, a.affinity = A ∧ a.skewness k = S ∧ a.excess k = K := by
  constructor
  · rintro ⟨p, q, s, e, hp, hq, hA, ⟨u, v, w, z, hu, hv, hw, hz, h₁, h₂, hS, hK⟩, rfl, rfl⟩
    let a : Rates := ⟨u, v, w, z, hu, hv, hw, hz, by nlinarith⟩
    have hP : a.p = p := by
      change Real.sqrt (u * v) = p
      rw [h₁, Real.sqrt_sq (hq.trans hp).le]
    have hQ : a.q = q := by
      change Real.sqrt (w * z) = q
      rw [h₂, Real.sqrt_sq hq.le]
    have ha : a.affinity = A := by rw [a.affinity_eq, hP, hQ, hA]
    have hg : a.g = branch (bias p q) (param p q (u + v + w + z)) := by
      unfold Rates.g Rates.varianceParameter
      rw [hP, hQ]
      rfl
    refine ⟨a, ha, ?_, ?_⟩
    · rw [(a.metrics hk).1, ha, hg, hS]
    · rw [(a.metrics hk).2, ha, hg, hK]
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨a.p, a.q, sqRatio a.g, kRatio a.g, a.q_lt_p, a.q_pos, a.affinity_eq.symm,
      ⟨a.u, a.v, a.w, a.z, a.hu, a.hv, a.hw, a.hz, a.forward, a.backward, rfl, rfl⟩,
      (a.metrics hk).1, (a.metrics hk).2⟩

/-- Main theorem. At every positive affinity and every positive integer target,
the two numbers are simultaneous upper bounds and each is attained separately. -/
theorem physical_envelopes {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : 0 < k) :
    let p := Real.exp (A / 2)
    let Sm := Real.sqrt (A * sMax p 1)
    let Km := A * kMax p 1
    (∀ a : Rates, a.affinity = A → a.skewness k ≤ Sm ∧ a.excess k ≤ Km) ∧
    (∃ a : Rates, a.affinity = A ∧ a.skewness k = Sm) ∧
    (∃ a : Rates, a.affinity = A ∧ a.excess k = Km) := by
  intro p Sm Km
  obtain ⟨hb, ⟨K, hs⟩, ⟨S, he⟩⟩ := fixed_affinity hA
  obtain ⟨a, ha, ha', _⟩ := (physical_iff hk A Sm K).mp hs
  obtain ⟨b, hB, _, hB'⟩ := (physical_iff hk A S Km).mp he
  exact ⟨fun c hc => hb _ _ ((physical_iff hk A _ _).mpr ⟨c, hc, rfl, rfl⟩),
    ⟨a, ha, ha'⟩, ⟨b, hB, hB'⟩⟩

end Passage
