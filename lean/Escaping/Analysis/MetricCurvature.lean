/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.MetricDefs
public import Escaping.Analysis.MetricRadial
public import Escaping.Analysis.MetricEstimate
import Mathlib.Tactic

/-! # Curvature of the explicit densities on their domains -/

@[expose] public section
noncomputable section
namespace Escaping
open Filter InnerProductSpace Laplacian Set
open scoped Topology ContDiff

private def profile (s : ℝ) : ℝ := (1/4) * Real.log (1 + Real.exp (s/2)) - (3/4)*s

private def profileDeriv (s : ℝ) : ℝ := (1/4) * (Real.exp (s/2)/2 / (1 + Real.exp (s/2))) - 3/4

private theorem hasDerivAt_profile (s : ℝ) : HasDerivAt profile (profileDeriv s) s := by
  have he := ((hasDerivAt_id s).div_const 2).exp
  have hl := (he.const_add 1).log (by dsimp; positivity)
  convert (hl.const_mul (1/4)).sub ((hasDerivAt_id s).const_mul (3/4)) using 1
  · funext t
    rfl
  · dsimp [profileDeriv]
    ring

private theorem hasDerivAt_profileDeriv (s : ℝ) :
    HasDerivAt profileDeriv (Real.exp (s/2) / (16 * (1 + Real.exp (s/2))^2)) s := by
  have he := ((hasDerivAt_id s).div_const 2).exp
  have hd := (he.div_const 2).div (he.const_add 1) (by dsimp; positivity)
  convert ((hd.const_mul (1/4)).sub_const (3/4)) using 1
  · funext t
    rfl
  · dsimp
    field_simp
    ring

private def logFactor (a w : ℂ) := profile (Real.log ‖w-a‖)

private theorem logFactor_smooth {z a : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ 2 (logFactor a) z := by
  have h : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log ‖w-a‖) z :=
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hz)).log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  unfold logFactor profile
  fun_prop (disch := positivity)

private theorem laplacian_logFactor {z a : ℂ} (hz : z ≠ a) :
    Δ (logFactor a) z = 1 / (16 * (Real.sqrt ‖z-a‖)^3 * (1 + Real.sqrt ‖z-a‖)^2) := by
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  change Δ (fun w : ℂ ↦ profile (Real.log ‖w-a‖)) z = _
  rw [laplacian_comp_log_norm_sub hz (.of_forall hasDerivAt_profile)
    (hasDerivAt_profileDeriv _)]
  rw [show Real.exp (Real.log ‖z-a‖ / 2) = Real.sqrt ‖z-a‖ by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; congr 1; ring]
  have hX := Real.sq_sqrt hr.le
  have hpos := Real.sqrt_pos.2 hr
  generalize Real.sqrt ‖z-a‖ = x at *
  rw [← hX]
  field_simp

private theorem log_sigmaMid {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    Real.log (sigmaMid z) = logFactor 0 z + logFactor 1 z - Real.log 25 := by
  have h₀ := norm_pos_iff.mpr hz.1
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have e {r : ℝ} (hr : 0 < r) : Real.exp (Real.log r / 2) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; congr 1; ring
  simp only [logFactor, profile, sub_zero, e h₀, e h₁, sigmaMid]
  rw [Real.log_div (by positivity) (by positivity)]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_rpow h₀, Real.log_rpow h₁,
    Real.log_rpow (show 0 < 1 + Real.sqrt ‖z‖ by positivity),
    Real.log_rpow (show 0 < 1 + Real.sqrt ‖z-1‖ by positivity)]
  ring

/-- The exact planar Laplacian of the logarithm of the middle density. -/
theorem laplacian_log_sigmaMid {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    Δ (Real.log ∘ sigmaMid) z =
      1 / (16 * (Real.sqrt ‖z‖)^3 * (1 + Real.sqrt ‖z‖)^2) +
      1 / (16 * (Real.sqrt ‖z-1‖)^3 * (1 + Real.sqrt ‖z-1‖)^2) := by
  have he : Real.log ∘ sigmaMid =ᶠ[𝓝 z] (logFactor 0 + logFactor 1) - (fun _ ↦ Real.log 25) := by
    filter_upwards [isOpen_twicePuncturedPlane.mem_nhds hz] with w hw using log_sigmaMid hw
  have hs : ContDiffAt ℝ 2 (logFactor 0 + logFactor 1) z :=
    (logFactor_smooth hz.1).add (logFactor_smooth hz.2)
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ Real.log 25) z := contDiffAt_const
  rw [(laplacian_congr_nhds he).eq_of_nhds, hs.laplacian_sub hc,
    (logFactor_smooth hz.1).laplacian_add (logFactor_smooth hz.2),
    laplacian_const, laplacian_logFactor hz.1, laplacian_logFactor hz.2]
  simp

theorem sigmaMid_curvature {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    sigmaMid z ^ 2 ≤ Δ (Real.log ∘ sigmaMid) z := by
  have h₀ := norm_pos_iff.mpr hz.1
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.2)
  have hgap : 1 ≤ ‖z‖ + ‖z-1‖ := by
    have h := norm_sub_le z (z-1)
    simpa using h
  have h₄ {r : ℝ} (hr : 0 ≤ r) : (r ^ (1/4 : ℝ)) ^ 2 = Real.sqrt r := by
    rw [← Real.rpow_mul_natCast hr, Real.sqrt_eq_rpow]; norm_num
  have h₃ {r : ℝ} (hr : 0 ≤ r) : (r ^ (3/4 : ℝ)) ^ 2 = (Real.sqrt r)^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hr, ← Real.rpow_mul_natCast hr]; norm_num
  rw [laplacian_log_sigmaMid hz, sigmaMid, div_pow, mul_pow, mul_pow, mul_pow,
    h₄ (by positivity), h₄ (by positivity), h₃ h₀.le, h₃ h₁.le]
  rw [show (25 : ℝ)^2 = 625 by norm_num]
  apply metric_radius_estimate (Real.sqrt_pos.2 h₀) (Real.sqrt_pos.2 h₁)
  simpa [Real.sq_sqrt h₀.le, Real.sq_sqrt h₁.le] using hgap

/-- The outer cusp has constant curvature minus one. -/
theorem sigmaInfty_curvature {z : ℂ} (hz : 1 < ‖z‖) :
    Δ (Real.log ∘ sigmaInfty) z = sigmaInfty z ^ 2 := by
  let h := fun s : ℝ ↦ -s - Real.log (s+100)
  let p := fun s : ℝ ↦ -1 - (s+100)⁻¹
  have hr : 0 < ‖z‖ := by linarith
  have ht := Real.log_pos hz
  have he : Real.log ∘ sigmaInfty =ᶠ[𝓝 z] (fun w : ℂ ↦ h (Real.log ‖w-0‖)) := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz] with w hw
    have hw' : 0 < ‖w‖ := lt_trans zero_lt_one hw
    have ht' := Real.log_pos hw
    change Real.log (1 / (‖w‖ * (Real.log ‖w‖ + 100))) = h (Real.log ‖w-0‖)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_mul hw'.ne' (by positivity)]
    simp [h]
    ring
  have hp : ∀ᶠ s in 𝓝 (Real.log ‖z-0‖), HasDerivAt h (p s) s := by
    simp only [sub_zero]
    filter_upwards [lt_mem_nhds ht] with s hs
    have H := ((hasDerivAt_id s).add_const 100).log (by dsimp; positivity)
    convert (hasDerivAt_id s).neg.sub H using 1
    · funext t; rfl
    · simp [p, one_div]
  have hp' (s : ℝ) (hs : 0 < s) : HasDerivAt p (1/(s+100)^2) s := by
    have H := ((hasDerivAt_id s).add_const 100).inv (by dsimp; positivity)
    convert H.const_sub (-1) using 1
    · funext t; rfl
    · simp [neg_div, one_div]
  rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_comp_log_norm_sub (norm_pos_iff.mp hr) hp
    (hp' _ (by simpa using ht)), sub_zero, sigmaInfty]
  field_simp

end Escaping
