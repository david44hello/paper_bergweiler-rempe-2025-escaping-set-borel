/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # Planar Laplacians under holomorphic pullback and at local maxima -/

@[expose] public section
namespace Escaping

open Complex InnerProductSpace Filter Set
open scoped Topology Laplacian

private theorem laplacian_axes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℂ → F) (z : ℂ) :
    Δ f z = fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z I I := by
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply]

private theorem hessian_comp (h : ℂ → ℝ) (g : ℂ → ℂ) (z v : ℂ)
    (hh : ContDiffAt ℝ 2 h (g z)) (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (fderiv ℝ (h ∘ g)) z v v =
      fderiv ℝ h (g z) (fderiv ℝ (fderiv ℝ g) z v v) +
      fderiv ℝ (fderiv ℝ h) (g z) (fderiv ℝ g z v) (fderiv ℝ g z v) := by
  have he : fderiv ℝ (h ∘ g) =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ h (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt (hh.eventually (by simp))] with y hy hw
    change ContDiffAt ℝ 2 h (g y) at hw
    exact fderiv_comp y (hw.differentiableAt (by decide)) (hy.differentiableAt (by decide))
  have dh : DifferentiableAt ℝ (fderiv ℝ h) (g z) := (hh.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have dg : DifferentiableAt ℝ g z := hg.differentiableAt (by decide)
  rw [he.fderiv_eq, fderiv_clm_comp (c := fun y ↦ fderiv ℝ h (g y)) (dh.comp z dg) ((hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero),
    fderiv_fun_comp z dh dg]
  rfl

private theorem rotated_trace (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a : ℂ) :
    B a a + B (a * I) (a * I) = (B 1 1 + B I I) * ‖a‖ ^ 2 := by
  have ha : a = a.re • (1 : ℂ) + a.im • I := by simp
  have hi : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [hi, Complex.sq_norm]
  conv_lhs => lhs; rw [show B a a = B (a.re • 1 + a.im • I) (a.re • 1 + a.im • I) by rw [← ha]]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, Complex.normSq_apply]
  ring

/-- Conformal covariance of the ordinary planar Laplacian. -/
theorem laplacian_comp_holomorphic {h : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ}
    (hh : ContDiffAt ℝ 2 h (g z)) (hg : AnalyticAt ℂ g z) :
    Δ (h ∘ g) z = Δ h (g z) * ‖deriv g z‖ ^ 2 := by
  have gr := (hg.contDiffAt (n := 2)).restrict_scalars ℝ
  have hz := hg.harmonicAt.2.eq_of_nhds
  rw [laplacian_axes] at hz
  rw [laplacian_axes, hessian_comp h g z 1 hh gr, hessian_comp h g z I hh gr,
    add_add_add_comm, ← map_add]
  simp only [Pi.zero_apply] at hz
  rw [hz, map_zero, zero_add, laplacian_axes]
  rw [(hg.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simpa [mul_comm] using rotated_trace (fderiv ℝ (fderiv ℝ h) (g z)) (deriv g z)

/-- A diagonal Hessian entry is the second derivative of the restriction to a line. -/
theorem hessian_along_line {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    fderiv ℝ (fderiv ℝ f) z v v =
      deriv (deriv (fun t : ℝ ↦ f (z + t • v))) 0 := by
  let l := fun t : ℝ ↦ z + t • v
  have hl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using (((hasDerivAt_id t).smul_const v).const_add z)
  have l0 : l 0 = z := by simp [l]
  have he : deriv (f ∘ l) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (l t) v := by
    have ht : Tendsto l (𝓝 0) (𝓝 z) := l0 ▸ (hl 0).continuousAt
    filter_upwards [ht (hf.eventually (by simp))] with t ht
    change ContDiffAt ℝ 2 f (l t) at ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  change _ = deriv (deriv (f ∘ l)) 0
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (l 0) := l0 ▸ (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (hd.hasFDerivAt.comp_hasDerivAt 0 (hl 0))).deriv
  simpa [l0, Function.comp_def] using H.symm

/-- The planar second derivative test in the non-strict direction. -/
theorem laplacian_nonpos_of_localMax {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax f z) : Δ f z ≤ 0 := by
  have H (v : ℂ) : fderiv ℝ (fderiv ℝ f) z v v ≤ 0 := by
    rw [hessian_along_line hf]
    let l := fun t : ℝ ↦ z + t • v
    have hc : Continuous l := by dsimp [l]; fun_prop
    have hl : l 0 = z := by simp [l]
    have hm' : IsLocalMax (f ∘ l) 0 := (show IsLocalMax f (l 0) from hl ▸ hm).comp_continuous hc.continuousAt
    change deriv (deriv (f ∘ l)) 0 ≤ 0
    by_contra! hp
    have hmin := isLocalMin_of_deriv_deriv_pos hp hm'.deriv_eq_zero
      ((hl ▸ hf.continuousAt).comp hc.continuousAt)
    have he : f ∘ l =ᶠ[𝓝 0] fun _ ↦ f (l 0) := hm'.and hmin |>.mono fun _ hx ↦ le_antisymm hx.1 hx.2
    have he' := (he.deriv.deriv_eq)
    simp at he'
    linarith
  rw [laplacian_axes]
  exact add_nonpos (H 1) (H I)

end Escaping
