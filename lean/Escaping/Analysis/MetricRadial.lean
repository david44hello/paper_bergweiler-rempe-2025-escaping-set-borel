/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The planar Laplacian in the logarithmic radial coordinate -/

@[expose] public section
noncomputable section
namespace Escaping
open Complex Filter InnerProductSpace Laplacian
open scoped Topology

/-- Chain rule for the planar Laplacian with a real outer function. -/
theorem laplacian_real_comp {g : ℂ → ℝ} {h p : ℝ → ℝ} {z : ℂ} {q : ℝ}
    (hg : ContDiffAt ℝ 2 g z)
    (hp : ∀ᶠ t in 𝓝 (g z), HasDerivAt h (p t) t)
    (hq : HasDerivAt p q (g z)) :
    Δ (h ∘ g) z = p (g z) * Δ g z +
      q * ((fderiv ℝ g z 1)^2 + (fderiv ℝ g z I)^2) := by
  have hd := hg.differentiableAt (by simp)
  have he : fderiv ℝ (h ∘ g) =ᶠ[𝓝 z] (p ∘ g) • fderiv ℝ g := by
    filter_upwards [hg.eventually (by simp), hg.continuousAt.tendsto.eventually hp] with w hw ht
    exact (ht.comp_hasFDerivAt w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd₂ : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hh := ((hq.comp_hasFDerivAt z hd.hasFDerivAt).smul hd₂.hasFDerivAt).fderiv
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [he.fderiv_eq, hh]
  simp [ContinuousLinearMap.smulRight_apply]
  ring

/-- Evaluate the radial Laplacian from the first two derivatives in log-radius. -/
theorem laplacian_comp_log_norm_sub {a z : ℂ} (hz : z ≠ a) {h p : ℝ → ℝ} {q : ℝ}
    (hp : ∀ᶠ t in 𝓝 (Real.log ‖z - a‖), HasDerivAt h (p t) t)
    (hq : HasDerivAt p q (Real.log ‖z - a‖)) :
    Δ (fun w : ℂ ↦ h (Real.log ‖w - a‖)) z = q / ‖z - a‖ ^ 2 := by
  let g := fun w : ℂ ↦ Real.log ‖w - a‖
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hz
  have hr : 0 < ‖z - a‖ := norm_pos_iff.mpr hza
  have hA : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := by fun_prop
  have hg : HarmonicAt g z := hA.harmonicAt_log_norm hza
  have hchain := laplacian_real_comp hg.1 hp hq
  change Δ (h ∘ g) z = _
  rw [hchain, show Δ g z = 0 from hg.2.eq_of_nhds]
  have hs : HasFDerivAt (fun w : ℂ ↦ w - a) (ContinuousLinearMap.id ℝ ℂ) z := by
    simpa using (hasFDerivAt_id z (𝕜 := ℝ)).sub_const a
  have hs₂ := ((contDiff_norm_sq ℝ (E := ℂ) (n := 1)).differentiable (by simp) (z-a)).hasFDerivAt
  rw [fderiv_norm_sq_apply] at hs₂
  have hg' := ((Real.hasDerivAt_log (pow_ne_zero 2 hr.ne')).comp_hasFDerivAt z
    (hs₂.comp z hs)).const_smul (1/2 : ℝ)
  have heq : g = (1/2 : ℝ) • (Real.log ∘ ((fun v : ℂ ↦ ‖v‖ ^ 2) ∘ fun w : ℂ ↦ w-a)) := by
    funext w
    simp [g, Real.log_pow]
  rw [heq, hg'.fderiv]
  simp [innerSL_apply_apply, Complex.inner, Complex.mul_re]
  have hn := (z-a).sq_norm_sub_sq_re
  simp only [Complex.sub_re, Complex.sub_im] at hn
  field_simp
  congr 1
  linarith

end Escaping
