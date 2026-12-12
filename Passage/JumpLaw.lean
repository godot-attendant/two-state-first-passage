module

public import Passage.PassageLimit
public import Passage.Envelope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From exponential holding times to the first-passage recursion

A rate quadruple describes a two-site, two-channel, continuous-time ring.
The individual jump weights below are integrals of the marked waiting-time
density against the Laplace kernel. Starting from site 1, an upward crossing
of a positive integer can only occur on the second jump of a pair.

We work directly with the finite path weights. No probability measure on an
infinite path space is part of this definition.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace Passage

/-- The rates of the two forward and the two backward transitions.
The orientation is chosen to give positive mean cycle current. -/
structure Rates where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  hz : 0 < z
  drift : w * z < u * v

/-- Integrate the contribution of a jump through the channel with rate
`l` in competition with a second channel with rate `m`. -/
def channel (l m s : ℝ) : ℝ :=
  ∫ h : ℝ in Set.Ioi 0, l * Real.exp (-(l + m) * h) * Real.exp (-s * h)

theorem channel_eval {l m s : ℝ} (hs : 0 < s + l + m) :
    channel l m s = l / (s + l + m) := by
  unfold channel
  simp_rw [mul_assoc, ← Real.exp_add, ← add_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  rw [mul_zero, Real.exp_zero]
  have he : -(l + m) + -s = -(s + l + m) := by ring
  rw [he, neg_div_neg_eq, mul_one_div]

/-- The two channels exhaust the probability mass of the next jump. -/
theorem channel_normalized {l m : ℝ} (hl : 0 < l) (hm : 0 < m) :
    channel l m 0 + channel m l 0 = 1 := by
  rw [channel_eval (by linarith), channel_eval (by linarith)]
  rw [zero_add, zero_add, add_comm m l, ← add_div, div_self (by positivity)]

namespace Rates

variable (a : Rates)

/-- Geometric mean of the forward rates. -/
def p := Real.sqrt (a.u * a.v)

/-- Geometric mean of the backward rates. -/
def q := Real.sqrt (a.w * a.z)

/-- Sum of all four rates. -/
def total := a.u + a.v + a.w + a.z

/-- Difference of the forward and backward products. -/
def gap := a.u * a.v - a.w * a.z

/-- The expected time per net cycle. -/
def scale := a.total / a.gap

theorem forward : a.u * a.v = a.p ^ 2 :=
  (Real.sq_sqrt (mul_pos a.hu a.hv).le).symm

theorem backward : a.w * a.z = a.q ^ 2 :=
  (Real.sq_sqrt (mul_pos a.hw a.hz).le).symm

theorem q_pos : 0 < a.q := Real.sqrt_pos.mpr (mul_pos a.hw a.hz)

theorem q_lt_p : a.q < a.p :=
  Real.sqrt_lt_sqrt (mul_pos a.hw a.hz).le a.drift

theorem total_pos : 0 < a.total := add_pos (add_pos (add_pos a.hu a.hv) a.hw) a.hz

theorem gap_pos : 0 < a.gap := sub_pos.mpr a.drift

theorem scale_pos : 0 < a.scale := div_pos a.total_pos a.gap_pos

/-- Transform of passages to level `k` completed within at most `n` jump
pairs. The downward first jump increases the remaining distance by one.
The two terms in each parenthesis are the choices at the second site. -/
def paths (s : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => if k = 0 then 1 else 0
  | n + 1 => fun k => match k with
    | 0 => 1
    | j + 1 =>
      channel a.u a.w s *
        (channel a.v a.z s * paths s n j + channel a.z a.v s * paths s n (j + 1)) +
      channel a.w a.u s *
        (channel a.v a.z s * paths s n (j + 1) + channel a.z a.v s * paths s n (j + 2))

/-- Group the four possible jump pairs according to their net increments. -/
theorem paths_eq_trunc {s : ℝ} (h₁ : 0 < s + a.u + a.w) (h₂ : 0 < s + a.v + a.z)
    (n k : ℕ) :
    a.paths s n k = trunc (a.u * a.v) (a.u * a.z + a.w * a.v) (a.w * a.z)
      ((s + a.u + a.w) * (s + a.v + a.z)) n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [paths, trunc, ih]
      rw [channel_eval h₁, channel_eval h₂,
        channel_eval (l := a.z) (by linarith), channel_eval (l := a.w) (by linarith)]
      rw [show s + a.z + a.v = s + a.v + a.z by ring,
        show s + a.w + a.u = s + a.u + a.w by ring]
      field_simp
      ring

/-- Laplace transform defined by the limit of the finite path sums.
Convergence is proved on the positive half-line and in an open interval about zero. -/
def transform (k : ℕ) (s : ℝ) : ℝ := limUnder atTop (fun n => a.paths s n k)

theorem scale_identity (s : ℝ) :
    a.scale * s * (a.p ^ 2 - a.q ^ 2) / a.total = s := by
  rw [← a.forward, ← a.backward]
  change a.total / a.gap * s * a.gap / a.total = s
  field_simp [a.total_pos.ne', a.gap_pos.ne']

/-- The nonnegative half-line in the physical Laplace variable. -/
theorem paths_tendsto {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    Tendsto (fun n => a.paths s n k) atTop
      (𝓝 (Real.exp (-branch (bias a.p a.q) (param a.p a.q a.total) (a.scale * s)) ^ k)) := by
  have h₁ := add_pos (add_pos_of_nonneg_of_pos hs a.hu) a.hw
  have h₂ := add_pos (add_pos_of_nonneg_of_pos hs a.hv) a.hz
  simp_rw [a.paths_eq_trunc h₁ h₂]
  have h := passage_limit a.q_lt_p a.q_pos a.hu a.hv a.hw a.hz a.forward a.backward
    (mul_nonneg a.scale_pos.le hs) k
  dsimp only at h
  have hid := a.scale_identity s
  unfold total at hid
  rw [hid] at h
  exact h

/-- The limit at Laplace parameter zero has unit mass for every crossing level. -/
theorem total_mass (k : ℕ) : a.transform k 0 = 1 := by
  have hc := (domain a.q_lt_p a.q_pos).1
  unfold transform
  rw [(a.paths_tendsto le_rfl k).limUnder_eq, mul_zero, branch, root_zero hc,
    Real.log_one, neg_zero, Real.exp_zero, one_pow]

end Rates
end Passage
