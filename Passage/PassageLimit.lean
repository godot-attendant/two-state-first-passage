module

public import Passage.Renewal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The truncated Laplace transform for first reaching level k, counted in
    complete pairs of jumps. Zero and negative drift are excluded. -/

@[expose] public section

noncomputable section

open Filter Topology

namespace Passage

/-- Discounted first-passage sum with a budget of n jump pairs and remaining distance k. -/
def trunc (U R V T : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => fun k => match k with
    | 0 => 1
    | j + 1 => (U * trunc U R V T n j + R * trunc U R V T n (j + 1) +
      V * trunc U R V T n (j + 2)) / T

private theorem fixed {U R V T M : ℝ} (hT : 0 < T)
    (h : T * M = U + R * M + V * M ^ 2) (k : ℕ) :
    M ^ (k + 1) = (U * M ^ k + R * M ^ (k + 1) + V * M ^ (k + 2)) / T := by
  rw [eq_div_iff hT.ne', pow_succ, pow_succ, pow_succ]
  linear_combination M ^ k * h

/-- Geometric bound for the missing weight of paths not yet counted. -/
theorem trunc_error {U R V T M b d : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (hV : 0 ≤ V) (hT : 0 < T) (hm : M ∈ Set.Icc (0 : ℝ) b)
    (h : T * M = U + R * M + V * M ^ 2) (hb : 1 < b) (hd : 0 ≤ d)
    (e : T * b * d = U + R * b + V * b ^ 2) (n k : ℕ) :
    0 ≤ M ^ k - trunc U R V T n k ∧ M ^ k - trunc U R V T n k ≤ b ^ k * d ^ n := by
  have hb0 : 0 < b := by linarith
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [trunc]
    | succ k =>
      simp only [trunc, Nat.succ_ne_zero, ↓reduceIte, sub_zero, pow_zero, mul_one]
      exact ⟨pow_nonneg hm.1 _, pow_le_pow_left₀ hm.1 hm.2 _⟩
  | succ n ih =>
    cases k with
    | zero =>
      simp only [pow_zero, trunc, sub_self, one_mul]
      exact ⟨le_rfl, pow_nonneg hd _⟩
    | succ k =>
      have eq : M ^ (k + 1) - trunc U R V T (n + 1) (k + 1) =
          (U * (M ^ k - trunc U R V T n k) + R * (M ^ (k + 1) - trunc U R V T n (k + 1)) +
           V * (M ^ (k + 2) - trunc U R V T n (k + 2))) / T := by
        conv => lhs; lhs; rw [fixed hT h k]
        rw [trunc]
        ring
      rw [eq]
      have h0 := (ih k).1
      have h1 := (ih (k + 1)).1
      have h2 := (ih (k + 2)).1
      refine ⟨by positivity, ?_⟩
      apply le_trans (div_le_div_of_nonneg_right (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (ih k).2 hU)
          (mul_le_mul_of_nonneg_left (ih (k + 1)).2 hR))
        (mul_le_mul_of_nonneg_left (ih (k + 2)).2 hV)) hT.le)
      apply le_of_eq
      rw [div_eq_iff hT.ne']
      simp only [pow_succ]
      linear_combination - b ^ k * d ^ n * e

/-- At r = 0 the limit is one, and at positive r it gives the Laplace
    transform at s = r*(p²-q²)/(u+v+w+z) of the k-level passage time. -/
theorem passage_limit {u v w z p q r : ℝ} (hp : q < p) (hq : 0 < q)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (huv : u * v = p ^ 2) (hwz : w * z = q ^ 2) (hr : 0 ≤ r) (k : ℕ) :
    let a := u + v + w + z
    let D := p ^ 2 - q ^ 2
    let s := r * D / a
    let c := (p ^ 2 + q ^ 2) / D
    let t := param p q a
    Tendsto (fun n => trunc (u * v) (u * z + w * v) (w * z) ((s + u + w) * (s + v + z)) n k)
      atTop (𝓝 ((Real.exp (-branch c t r)) ^ k)) := by
  intro a D s c t
  let T := (s + u + w) * (s + v + z)
  let R := u * z + w * v
  let M := Real.exp (-branch c t r)
  let b := p / q
  let d := (2 * p * q + R) / T
  have ha : 0 < a := by unfold a; positivity
  have hD : 0 < D := by unfold D; nlinarith
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hr hD.le) ha.le
  have hT : 0 < T := by unfold T; positivity
  have hR : 0 < R := by unfold R; positivity
  have hp0 := hq.trans hp
  have hb : 1 < b := (one_lt_div hq).mpr hp
  have hd : 0 ≤ d := by unfold d; positivity
  have hd1 : d < 1 := by
    rw [show d = (2 * p * q + R) / T by rfl, div_lt_iff₀ hT]
    unfold R T
    have hgap := sq_pos_of_pos (sub_pos.mpr hp)
    nlinarith only [hgap, huv, hwz, sq_nonneg s, mul_nonneg hs ha.le,
      show s * a = s * (u + v + w + z) by rfl]
  have e : T * b * d = u * v + R * b + w * z * b ^ 2 := by
    unfold b d
    rw [huv, hwz]
    field_simp
    ring
  obtain ⟨hm, h⟩ := (renewal_branch u v w z p q r M hp hq huv hwz ha hr).mpr rfl
  have bound := trunc_error (mul_pos hu hv).le hR.le (mul_pos hw hz).le hT
    ⟨hm.1, hm.2.trans hb.le⟩ h hb hd e
  have lim : Tendsto (fun n : ℕ => b ^ k * d ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).const_mul (b ^ k)
  have err : Tendsto (fun n => M ^ k - trunc (u * v) R (w * z) T n k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (bound n k).1) (fun n => (bound n k).2)
  simpa using (tendsto_const_nhds (x := M ^ k)).sub err

end Passage
