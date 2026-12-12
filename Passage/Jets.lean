module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Implicit differentiation of the two-state equation, as a germ at zero. -/

@[expose] public section

open Filter Topology
noncomputable section

namespace Passage

private def U (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (c + 1) / 2 * Real.exp (g x) - (c - 1) / 2 * Real.exp (-g x)
private def V (c : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (c + 1) / 2 * Real.exp (g x) + (c - 1) / 2 * Real.exp (-g x)

private theorem dU (c : ℝ) {g : ℝ → ℝ} {x : ℝ} (h : HasDerivAt g (deriv g x) x) :
    HasDerivAt (U c g) (V c g x * deriv g x) x := by
  refine ((h.exp.const_mul ((c + 1) / 2)).sub
    (h.neg.exp.const_mul ((c - 1) / 2))).congr_deriv ?_
  simp only [V, Pi.neg_apply]
  ring

private theorem dV (c : ℝ) {g : ℝ → ℝ} {x : ℝ} (h : HasDerivAt g (deriv g x) x) :
    HasDerivAt (V c g) (U c g x * deriv g x) x := by
  refine ((h.exp.const_mul ((c + 1) / 2)).add
    (h.neg.exp.const_mul ((c - 1) / 2))).congr_deriv ?_
  simp only [U, Pi.neg_apply]
  ring

private theorem step {f h f' h' : ℝ → ℝ} (eq : f =ᶠ[𝓝 0] h)
    (df : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (f' x) x)
    (dh : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt h (h' x) x) :
    f' =ᶠ[𝓝 0] h' := by
  filter_upwards [df, dh, eq.deriv] with x hf hh he
  exact hf.deriv.symm.trans (he.trans hh.deriv)

/-- The first four derivatives of any local C⁴ branch through the origin. -/
theorem jet_solution (c t : ℝ) (g : ℝ → ℝ)
    (hg : ContDiffAt ℝ 4 g 0) (h0 : g 0 = 0)
    (eq : ∀ᶠ r in 𝓝 (0 : ℝ), (c + 1) / 2 * (Real.exp (g r) - 1) +
      (c - 1) / 2 * (Real.exp (-g r) - 1) = r + (c - t) / 2 * r ^ 2) :
    iteratedDeriv 1 g 0 = 1 ∧ iteratedDeriv 2 g 0 = -t ∧
    iteratedDeriv 3 g 0 = 3 * c * t - 1 ∧
    iteratedDeriv 4 g 0 = -(3 * c * t ^ 2 + 6 * (2 * c ^ 2 - 1) * t - 3 * c) := by
  let d := deriv g
  let e := deriv d
  let k := deriv e
  let m := deriv k
  have h1 : ContDiffAt ℝ 3 d 0 := hg.derivWithin (by norm_num)
  have h2 : ContDiffAt ℝ 2 e 0 := h1.derivWithin (by norm_num)
  have h3 : ContDiffAt ℝ 1 k 0 := h2.derivWithin (by norm_num)
  have dg : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt g (d x) x :=
    (hg.eventually (by simp)).mono fun _ h => (h.differentiableAt (by norm_num)).hasDerivAt
  have dd : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt d (e x) x :=
    (h1.eventually (by simp)).mono fun _ h => (h.differentiableAt (by norm_num)).hasDerivAt
  have de : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt e (k x) x :=
    (h2.eventually (by simp)).mono fun _ h => (h.differentiableAt (by norm_num)).hasDerivAt
  have dk : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt k (m x) x :=
    (h3.eventually (by simp)).mono fun _ h => h.differentiableAt_one.hasDerivAt
  have E0 : V c g =ᶠ[𝓝 0] (fun r => c + (r + (c - t) / 2 * r ^ 2)) := by
    filter_upwards [eq] with r hr
    dsimp [V]
    linarith only [hr]
  have E1 : (fun x => U c g x * d x) =ᶠ[𝓝 0] (fun x => 1 + (c - t) * x) := by
    refine step E0 (dg.mono fun _ h => dV c h) ?_
    refine Eventually.of_forall fun x => ?_
    have hx := hasDerivAt_id' x
    refine ((hx.add ((hx.fun_pow 2).const_mul ((c - t) / 2))).const_add c).congr_deriv ?_
    norm_num
    ring
  have E2 : (fun x => U c g x * e x + V c g x * d x ^ 2) =ᶠ[𝓝 0]
      (fun _ => c - t) := by
    refine step E1 ?_ ?_
    · filter_upwards [dg, dd] with x hg' hd
      refine ((dU c hg').mul hd).congr_deriv ?_
      change V c g x * d x * d x + U c g x * e x = _
      ring
    · refine Eventually.of_forall fun x => ?_
      refine (((hasDerivAt_id' x).const_mul (c - t)).const_add 1).congr_deriv ?_
      ring
  have E3 : (fun x => U c g x * k x + 3 * (V c g x * d x * e x) +
      U c g x * d x ^ 3) =ᶠ[𝓝 0] (fun _ => 0) := by
    refine step E2 ?_ (Eventually.of_forall fun x => hasDerivAt_const x (c - t))
    filter_upwards [dg, dd, de] with x hg' hd he
    refine (((dU c hg').mul he).add ((dV c hg').mul (hd.fun_pow 2))).congr_deriv ?_
    dsimp only [d, e, k]
    norm_num
    ring
  have E4 : (fun x => U c g x * m x + 4 * V c g x * d x * k x +
      3 * V c g x * e x ^ 2 + 6 * U c g x * d x ^ 2 * e x + V c g x * d x ^ 4)
      =ᶠ[𝓝 0] (fun _ => 0) := by
    refine step E3 ?_ (Eventually.of_forall fun x => hasDerivAt_const x 0)
    filter_upwards [dg, dd, de, dk] with x hg' hd he hk
    have hu := dU c hg'
    have hv := dV c hg'
    refine (((hu.mul hk).add (((hv.mul hd).mul he).const_mul 3)).add
      (hu.mul (hd.fun_pow 3))).congr_deriv ?_
    dsimp only [d, e, k, m]
    norm_num
    ring
  have u0 : U c g 0 = 1 := by simp [U, h0]; ring
  have v0 : V c g 0 = c := by simp [V, h0]; ring
  have D : d 0 = 1 := by simpa [u0] using E1.eq_of_nhds
  have E : e 0 = -t := by
    have h := E2.eq_of_nhds
    rw [u0, v0, D] at h
    linarith only [h]
  have K : k 0 = 3 * c * t - 1 := by
    have h := E3.eq_of_nhds
    rw [u0, v0, D, E] at h
    linarith only [h]
  have M : m 0 = -(3 * c * t ^ 2 + 6 * (2 * c ^ 2 - 1) * t - 3 * c) := by
    have h := E4.eq_of_nhds
    rw [u0, v0, D, E, K] at h
    linarith only [h]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact ⟨D, E, K, M⟩

end Passage
