/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-! # Poisson comparison of logarithmic moduli on a half disk -/

@[expose] public section
namespace Escaping
open Complex InnerProductSpace Metric Real Set

/-- The Poisson kernel on a half disk bounds a nonnegative harmonic function
between one third and three times its value at the center. -/
theorem harmonic_halfDisk_comparison {h : ℂ → ℝ} {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : HarmonicOnNhd h (closedBall c r)) (hp : ∀ z ∈ sphere c r, 0 ≤ h z)
    (hw : w ∈ ball c (r/2)) : h c ≤ 3 * h w ∧ h w ≤ 3 * h c := by
  have hw' := ball_subset_ball (by linarith : r/2 ≤ r) hw
  have hd := mem_ball_iff_norm.mp hw
  have bounds (z : ℂ) (hz : z ∈ sphere c r) :
      1/3 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ 3 := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp only [Function.comp_apply, herglotzRieszKernel_def]
    constructor
    · apply le_trans _ (le_re_herglotzRieszKernel hz hw')
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    · apply (re_herglotzRieszKernel_le hz hw').trans
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
  have hc := hh.continuousOn.mono sphere_subset_closedBall
  have hk : ContinuousOn (poissonKernel c w) (sphere c r) := by
    intro z hz
    have hn : z - c - (w - c) ≠ 0 := by
      have H := mem_sphere_iff_norm.mp hz
      intro e
      have : z = w := by linear_combination e
      subst w
      linarith
    rw [show poissonKernel c w = fun v ↦ (‖v-c‖^2 - ‖w-c‖^2) / ‖(v-c)-(w-c)‖^2 by
      funext v; exact poissonKernel_def _ _ _]
    fun_prop (disch := positivity)
  have hK := (hk.smul hc).circleIntegrable hr.le
  have lower := circleAverage_mono (f₁ := (1/3 : ℝ) • h) (f₂ := poissonKernel c w • h)
    ((continuousOn_const.smul hc).circleIntegrable hr.le) hK (fun z hz ↦
      mul_le_mul_of_nonneg_right (bounds z (by simpa [abs_of_pos hr] using hz)).1
        (hp z (by simpa [abs_of_pos hr] using hz)))
  have upper := circleAverage_mono (f₂ := (3 : ℝ) • h) hK
    ((continuousOn_const.smul hc).circleIntegrable hr.le) (fun z hz ↦
      mul_le_mul_of_nonneg_right (bounds z (by simpa [abs_of_pos hr] using hz)).2
        (hp z (by simpa [abs_of_pos hr] using hz)))
  have hmean : circleAverage h c r = h c := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa [abs_of_pos hr] using hh)
  rw [circleAverage_smul, hmean, hh.circleAverage_poissonKernel_smul hw'] at lower upper
  exact ⟨by change 1/3 * h c ≤ h w at lower; linarith, upper⟩

/-- Uniform constants for the logarithms of the moduli of entire iterates on
a disk on which every member of the family has modulus greater than one. -/
theorem logNorm_halfDisk_comparison {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {c w : ℂ} {r : ℝ} (hr : 0 < r) (hbig : ∀ z ∈ closedBall c r, 1 < ‖g z‖)
    (hw : w ∈ ball c (r/2)) :
    Real.log ‖g c‖ ≤ 3 * Real.log ‖g w‖ ∧ Real.log ‖g w‖ ≤ 3 * Real.log ‖g c‖ :=
  harmonic_halfDisk_comparison hr (fun z hz ↦ (hg.analyticAt z).harmonicAt_log_norm
    (norm_pos_iff.mp (zero_lt_one.trans (hbig z hz))))
    (fun z hz ↦ (Real.log_pos (hbig z (sphere_subset_closedBall hz))).le) hw

end Escaping
