module

public import Passage.Rates
public import Passage.Branch
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue

/-! The quadratic renewal equation and the normalized implicit equation. -/

@[expose] public section

namespace Passage

/-- Remove the two cross terms from the two-jump equation. -/
theorem renewal_quadratic (u v w z p q s M : ℝ) (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) :
    (s + u + w) * (s + v + z) * M = u * v + (u * z + w * v) * M + w * z * M ^ 2 ↔
      (s ^ 2 + (u + v + w + z) * s + p ^ 2 + q ^ 2) * M = p ^ 2 + q ^ 2 * M ^ 2 := by
  rw [← huv, ← hwz]
  constructor <;> intro h <;> linarith only [h]

private theorem normalize (p q a r g : ℝ) (hd : 0 < p ^ 2 - q ^ 2) (ha : 0 < a) :
    let s := r * (p ^ 2 - q ^ 2) / a
    let c := (p ^ 2 + q ^ 2) / (p ^ 2 - q ^ 2)
    (s ^ 2 + a * s + p ^ 2 + q ^ 2) * Real.exp (-g) = p ^ 2 + q ^ 2 * Real.exp (-g) ^ 2 ↔
      (c + 1) / 2 * (Real.exp g - 1) + (c - 1) / 2 * (Real.exp (-g) - 1) =
        r + (c - param p q a) / 2 * r ^ 2 := by
  intro s c
  have hp : (p ^ 2 - q ^ 2) * ((c + 1) / 2) = p ^ 2 := by unfold c; field_simp; ring
  have hq : (p ^ 2 - q ^ 2) * ((c - 1) / 2) = q ^ 2 := by unfold c; field_simp; ring
  have hr : (p ^ 2 - q ^ 2) * (r + (c - param p q a) / 2 * r ^ 2) = s ^ 2 + a * s := by
    have hc : c - param p q a = 2 * (p ^ 2 - q ^ 2) / a ^ 2 := by unfold c param; ring
    rw [hc]
    unfold s
    field_simp
    ring
  have he : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
  conv_rhs =>
    rw [← mul_right_inj' hd.ne', mul_add, ← mul_assoc, hp,
      ← mul_assoc (p ^ 2 - q ^ 2) ((c - 1) / 2), hq, hr, ← mul_right_inj' (Real.exp_pos (-g)).ne']
  constructor <;> intro h <;> linarith only [h, congrArg (fun x : ℝ => p ^ 2 * x) he]

/-- Equivalent equations for a log transform g at the rescaled argument r.
    This algebraic identity requires no assumption that r is positive. -/
theorem renewal_iff (u v w z p q r g : ℝ) (hp : q < p) (hq : 0 < q)
    (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) (ha : 0 < u + v + w + z) :
    let a := u + v + w + z
    let D := p ^ 2 - q ^ 2
    let s := r * D / a
    let c := (p ^ 2 + q ^ 2) / D
    let M := Real.exp (-g)
    (s + u + w) * (s + v + z) * M = u * v + (u * z + w * v) * M + w * z * M ^ 2 ↔
      (c + 1) / 2 * (Real.exp g - 1) + (c - 1) / 2 * (Real.exp (-g) - 1) =
        r + (c - param p q a) / 2 * r ^ 2 := by
  intro a D s c M
  have hd : 0 < p ^ 2 - q ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < p + q by linarith)]
  exact (renewal_quadratic u v w z p q s M huv hwz).trans (normalize p q a r g hd ha)

/-- Exactly one admissible Laplace-transform value for every s ≥ 0. -/
theorem renewal_unique (u v w z p q s : ℝ) (hp : q < p) (hq : 0 < q)
    (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) (ha : 0 < u + v + w + z) (hs : 0 ≤ s) :
    ∃! M : ℝ, M ∈ Set.Icc (0 : ℝ) 1 ∧
      (s + u + w) * (s + v + z) * M = u * v + (u * z + w * v) * M + w * z * M ^ 2 := by
  let B := s ^ 2 + (u + v + w + z) * s + p ^ 2 + q ^ 2
  let F : ℝ → ℝ := fun M => B * M - (p ^ 2 + q ^ 2 * M ^ 2)
  have hB : p ^ 2 + q ^ 2 ≤ B := by
    unfold B
    linarith only [sq_nonneg s, mul_nonneg ha.le hs]
  have hD : 0 < p ^ 2 - q ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < p + q by linarith)]
  have hc : Continuous F := by unfold F; fun_prop
  have h0 : F 0 ≤ 0 := by unfold F; linarith only [sq_nonneg p]
  have h1 : 0 ≤ F 1 := by unfold F; linarith only [hB]
  obtain ⟨m, hm, hFm⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨h0, h1⟩)
  refine ⟨m, ⟨hm, (renewal_quadratic u v w z p q s m huv hwz).mpr
    (sub_eq_zero.mp hFm)⟩, ?_⟩
  rintro n ⟨hn, h⟩
  have hFn : F n = 0 := sub_eq_zero.mpr ((renewal_quadratic u v w z p q s n huv hwz).mp h)
  have hpos : 0 < B - q ^ 2 * (n + m) := by
    have hsum : n + m ≤ 2 := by linarith only [hn.2, hm.2]
    linarith only [hD, hB, mul_le_mul_of_nonneg_left hsum (sq_nonneg q)]
  have hprod : (n - m) * (B - q ^ 2 * (n + m)) = 0 := by
    unfold F at hFn hFm
    linarith only [hFn, hFm]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')

/-- On the whole nonnegative half-line the positive square-root branch gives
    an admissible transform and satisfies the normalized equation. -/
theorem branch_nonneg {c t r : ℝ} (hc : 1 < c) (ht : t ≤ c) (hr : 0 ≤ r) :
    Real.exp (-branch c t r) ∈ Set.Icc (0 : ℝ) 1 ∧
      (c + 1) / 2 * (Real.exp (branch c t r) - 1)
      + (c - 1) / 2 * (Real.exp (-branch c t r) - 1) = r + (c - t) / 2 * r ^ 2 := by
  have hb : c ≤ base c t r := by
    unfold base
    exact le_add_of_nonneg_right (add_nonneg hr
      (mul_nonneg (div_nonneg (sub_nonneg.mpr ht) (by norm_num)) (sq_nonneg _)))
  have hd : 1 ≤ disc c t r := by
    unfold disc
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ base c t r + c by linarith)]
  have hs : 1 ≤ Real.sqrt (disc c t r) := Real.le_sqrt_of_sq_le (by simpa using hd)
  have hroot : 1 ≤ root c t r := by
    unfold root
    rw [le_div_iff₀ (by linarith : 0 < c + 1)]
    linarith
  have hR := lt_of_lt_of_le zero_lt_one hroot
  refine ⟨⟨(Real.exp_pos _).le, ?_⟩, ?_⟩
  · rw [Real.exp_neg, branch, Real.exp_log hR]
    exact inv_le_one_of_one_le₀ hroot
  have rel : (c + 1) * root c t r = base c t r + Real.sqrt (disc c t r) := by
    unfold root
    field_simp [show c + 1 ≠ 0 by linarith]
  have q : (c + 1) * root c t r ^ 2 - 2 * base c t r * root c t r + (c - 1) = 0 := by
    have hh : ((c + 1) * root c t r - base c t r) ^ 2 = base c t r ^ 2 - (c ^ 2 - 1) := by
      rw [rel, add_sub_cancel_left, Real.sq_sqrt (zero_le_one.trans hd)]
      rfl
    apply (mul_eq_zero.mp (show (c + 1) * ((c + 1) * root c t r ^ 2 -
      2 * base c t r * root c t r + (c - 1)) = 0 by linarith only [hh])).resolve_left
    linarith
  rw [Real.exp_neg, branch, Real.exp_log hR]
  unfold base at q
  field_simp
  linarith only [q]

/-- At every nonnegative rescaled Laplace variable r, the unique admissible
    solution of the original renewal equation is exactly exp(-branch c t r). -/
theorem renewal_branch (u v w z p q r M : ℝ) (hp : q < p) (hq : 0 < q)
    (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) (ha : 0 < u + v + w + z) (hr : 0 ≤ r) :
    let a := u + v + w + z
    let D := p ^ 2 - q ^ 2
    let s := r * D / a
    let c := (p ^ 2 + q ^ 2) / D
    let t := param p q a
    (M ∈ Set.Icc (0 : ℝ) 1 ∧
      (s + u + w) * (s + v + z) * M = u * v + (u * z + w * v) * M + w * z * M ^ 2) ↔
      M = Real.exp (-branch c t r) := by
  intro a D s c t
  have hd : 0 < D := by
    unfold D
    nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < p + q by linarith)]
  have hc : 1 < c := by
    unfold c
    rw [lt_div_iff₀ hd]
    unfold D
    linarith only [sq_pos_of_pos hq]
  have ht : t ≤ c := sub_le_self c
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd.le) (sq_nonneg a))
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hr hd.le) ha.le
  obtain ⟨hm, he⟩ := branch_nonneg hc ht hr
  have heq := (renewal_iff u v w z p q r (branch c t r) hp hq huv hwz ha).mpr he
  constructor
  · intro hM
    exact (renewal_unique u v w z p q s hp hq huv hwz ha hs).unique hM ⟨hm, heq⟩
  · rintro rfl
    exact ⟨hm, heq⟩

end Passage
