module

public import Passage.JumpLaw
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The transform on a two-sided neighbourhood of zero

For negative Laplace parameters the admissible root can exceed one.
The comparison function in the geometric error estimate tolerates roots
up to p/q. This margin proves convergence near zero on both sides and
allows ordinary derivatives of the actual limit, without interchanging
differentiation and a limit.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Passage.Rates

variable (a : Rates)

/-- Dimensionless variance of a single level crossing. -/
def varianceParameter : ℝ := param a.p a.q a.total

/-- Branch in the dimensionless Laplace variable. -/
def g : ℝ → ℝ := branch (bias a.p a.q) a.varianceParameter

theorem bias_gt : 1 < bias a.p a.q := (domain a.q_lt_p a.q_pos).1

theorem variance_bounds :
    low a.p a.q ≤ a.varianceParameter ∧ a.varianceParameter < bias a.p a.q :=
  (feasible a.q_lt_p a.q_pos).mp
    ⟨a.u, a.v, a.w, a.z, a.hu, a.hv, a.hw, a.hz, a.forward, a.backward, rfl⟩

theorem variance_pos : 0 < a.varianceParameter :=
  (domain a.q_lt_p a.q_pos).2.1.trans_le a.variance_bounds.1

private theorem comparison {s M : ℝ} (k : ℕ)
    (h₁ : 0 < s + a.u + a.w) (h₂ : 0 < s + a.v + a.z)
    (hB : 2 * a.p * a.q + (a.u * a.z + a.w * a.v) < (s + a.u + a.w) * (s + a.v + a.z))
    (hm : M ∈ Set.Icc (0 : ℝ) (a.p / a.q))
    (he : (s + a.u + a.w) * (s + a.v + a.z) * M =
          a.u * a.v + (a.u * a.z + a.w * a.v) * M + a.w * a.z * M ^ 2) :
    Tendsto (fun n => a.paths s n k) atTop (𝓝 (M ^ k)) := by
  let T := (s + a.u + a.w) * (s + a.v + a.z)
  let R := a.u * a.z + a.w * a.v
  let b := a.p / a.q
  let d := (2 * a.p * a.q + R) / T
  have hT : 0 < T := mul_pos h₁ h₂
  have hR : 0 < R := add_pos (mul_pos a.hu a.hz) (mul_pos a.hw a.hv)
  have hp := a.q_pos.trans a.q_lt_p
  have hq := a.q_pos
  have hb : 1 < b := (one_lt_div hq).mpr a.q_lt_p
  have hd : 0 ≤ d := by unfold d; positivity
  have hd1 : d < 1 := (div_lt_one hT).mpr hB
  have e : T * b * d = a.u * a.v + R * b + a.w * a.z * b ^ 2 := by
    unfold b d
    rw [a.forward, a.backward]
    field_simp
    ring
  have h := trunc_error (mul_pos a.hu a.hv).le hR.le (mul_pos a.hw a.hz).le
    hT hm he hb hd e
  have lim : Tendsto (fun n : ℕ => b ^ k * d ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).const_mul (b ^ k)
  have err : Tendsto (fun n => M ^ k - a.paths s n k) atTop (𝓝 0) := by
    simp_rw [a.paths_eq_trunc h₁ h₂]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun n => (h n k).1) (fun n => (h n k).2)
  simpa using (tendsto_const_nhds (x := M ^ k)).sub err

/-- A single neighbourhood works for every nonnegative crossing level. -/
theorem paths_near_zero :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k : ℕ, Tendsto (fun n => a.paths s n k) atTop
      (𝓝 (Real.exp (-a.g (a.scale * s)) ^ k)) := by
  have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s + a.u + a.w :=
    continuousAt_const.eventually_lt (by fun_prop) (by linarith [a.hu, a.hw])
  have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s + a.v + a.z :=
    continuousAt_const.eventually_lt (by fun_prop) (by linarith [a.hv, a.hz])
  have hB : ∀ᶠ s in 𝓝 (0 : ℝ),
      2 * a.p * a.q + (a.u * a.z + a.w * a.v) < (s + a.u + a.w) * (s + a.v + a.z) := by
    apply continuousAt_const.eventually_lt (by fun_prop)
    nlinarith only [a.forward, a.backward, sq_pos_of_pos (sub_pos.mpr a.q_lt_p)]
  obtain ⟨hc, hz, he⟩ := regular a.bias_gt a.varianceParameter
  have hscale : Tendsto (fun s => a.scale * s) (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hs : ContinuousAt (fun s : ℝ => a.scale * s) 0 := by fun_prop
    simpa using hs.tendsto
  have hm : ∀ᶠ r in 𝓝 (0 : ℝ), Real.exp (-a.g r) < a.p / a.q := by
    have hcg : ContinuousAt a.g 0 := hc.continuousAt
    have hx : ContinuousAt (fun r => Real.exp (-a.g r)) 0 :=
      Real.continuous_exp.continuousAt.comp hcg.neg
    apply hx.eventually_lt continuousAt_const
    change Real.exp (-branch (bias a.p a.q) a.varianceParameter 0) < a.p / a.q
    rw [hz, neg_zero, Real.exp_zero]
    exact (one_lt_div a.q_pos).mpr a.q_lt_p
  filter_upwards [h₁, h₂, hB, hscale.eventually hm, hscale.eventually he] with s ha hb hT hM hE
  intro k
  refine a.comparison k ha hb hT ⟨(Real.exp_pos _).le, hM.le⟩ ?_
  have eq := (renewal_iff a.u a.v a.w a.z a.p a.q (a.scale * s) (a.g (a.scale * s))
    a.q_lt_p a.q_pos a.forward a.backward a.total_pos).mpr hE
  have hid := a.scale_identity s
  unfold total at hid
  rw [hid] at eq
  exact eq

/-- Negative log-Laplace transform of the k-level passage. -/
def logPassage (k : ℕ) (s : ℝ) := -Real.log (a.transform k s)

theorem logPassage_germ (k : ℕ) :
    a.logPassage k =ᶠ[𝓝 0] fun s => (k : ℝ) * a.g (a.scale * s) := by
  filter_upwards [a.paths_near_zero] with s hs
  unfold logPassage transform
  rw [(hs k).limUnder_eq, Real.log_pow, Real.log_exp]
  ring

private theorem scale_deriv (f : ℝ → ℝ) (b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun s => f (b * s)) x = b ^ n * iteratedDeriv n f (b * x) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hd : deriv (fun s => f (b * s)) = fun s => b * deriv f (b * s) := by
      funext s
      exact deriv_comp_mul_left b f s
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, ih, iteratedDeriv_succ']
    ring

/-- Physical cumulants with the sign convention for a negative log-Laplace transform. -/
def cumulant (k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * iteratedDeriv n (a.logPassage k) 0

theorem cumulant_scale (k n : ℕ) :
    a.cumulant k n = (-1 : ℝ) ^ (n + 1) * (k : ℝ) * a.scale ^ n * iteratedDeriv n a.g 0 := by
  unfold cumulant
  rw [(a.logPassage_germ k).iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
    scale_deriv, mul_zero]
  ring

end Passage.Rates
