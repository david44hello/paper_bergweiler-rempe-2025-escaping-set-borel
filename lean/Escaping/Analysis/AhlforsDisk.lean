/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.AhlforsCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! # Curvature of the disk comparison density -/

@[expose] public section
namespace Escaping

open Complex InnerProductSpace Filter
open scoped Topology Laplacian

private theorem log_quadratic_second (a c : ℝ) (h : c - a ^ 2 ≠ 0) :
    deriv (deriv (fun t : ℝ ↦ Real.log (c - (a + t) ^ 2))) 0 =
      (-2 * (c - a ^ 2) - 4 * a ^ 2) / (c - a ^ 2) ^ 2 := by
  let q := fun t : ℝ ↦ c - (a + t) ^ 2
  have hq (t : ℝ) : HasDerivAt q (-2 * (a + t)) t := by
    convert! ((((hasDerivAt_id t).const_add a).pow 2).const_sub c) using 1
    simp
  have hn : q 0 ≠ 0 := by simpa [q] using h
  have he : deriv (fun t ↦ Real.log (q t)) =ᶠ[𝓝 0] fun t ↦ -2 * (a + t) / q t := by
    filter_upwards [(hq 0).continuousAt.eventually_ne hn] with t ht using ((hq t).log ht).deriv
  change deriv (deriv (fun t ↦ Real.log (q t))) 0 = _
  rw [he.deriv_eq]
  calc
    _ = _ := (((((hasDerivAt_id (0 : ℝ)).const_add a).const_mul (-2)).div (hq 0) hn)).deriv
    _ = _ := by simp [q]; ring

/-- The logarithm of the reciprocal disk density has Laplacian minus the density squared.
The constant numerator disappears after differentiation. -/
theorem laplacian_log_disk_gap {R : ℝ} {z : ℂ} (h : 0 < R ^ 2 - ‖z‖ ^ 2) :
    Δ (fun w : ℂ ↦ Real.log (R ^ 2 - ‖w‖ ^ 2)) z =
      -(2 * R / (R ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
  let f := fun w : ℂ ↦ Real.log (R ^ 2 - ‖w‖ ^ 2)
  have hf : ContDiffAt ℝ 2 f z := (contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).log h.ne'
  have hnorm (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx : (fun t : ℝ ↦ f (z + t • (1 : ℂ))) =
      (fun t : ℝ ↦ Real.log ((R ^ 2 - z.im ^ 2) - (z.re + t) ^ 2)) := by
    funext t; dsimp [f]; rw [hnorm]; congr 1; simp; ring
  have hy : (fun t : ℝ ↦ f (z + t • I)) =
      (fun t : ℝ ↦ Real.log ((R ^ 2 - z.re ^ 2) - (z.im + t) ^ 2)) := by
    funext t; dsimp [f]; rw [hnorm]; congr 1; simp; ring
  have dx : (R ^ 2 - z.im ^ 2) - z.re ^ 2 = R ^ 2 - ‖z‖ ^ 2 := by rw [hnorm]; ring
  have dy : (R ^ 2 - z.re ^ 2) - z.im ^ 2 = R ^ 2 - ‖z‖ ^ 2 := by rw [hnorm]; ring
  change Δ f z = _
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hessian_along_line hf, hessian_along_line hf, hx, hy,
    log_quadratic_second _ _ (dx.trans_ne h.ne'), log_quadratic_second _ _ (dy.trans_ne h.ne'),
    dx, dy]
  field_simp
  rw [hnorm]
  ring

/-- The Poincaré density of the radius-`R` disk has curvature exactly minus one. -/
theorem laplacian_log_disk_density {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) :
    Δ (fun w : ℂ ↦ Real.log (2 * R / (R ^ 2 - ‖w‖ ^ 2))) z =
      (2 * R / (R ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
  have hR := (norm_nonneg z).trans_lt hz
  let D := fun w : ℂ ↦ R ^ 2 - ‖w‖ ^ 2
  have hp : 0 < D z := by
    dsimp [D]
    nlinarith only [mul_pos (sub_pos.mpr hz) (show 0 < R + ‖z‖ by positivity)]
  have hd : ContDiffAt ℝ 2 D z := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have he : (fun w ↦ Real.log (2 * R / D w)) =ᶠ[𝓝 z]
      (fun _ ↦ Real.log (2 * R)) - (Real.log ∘ D) := by
    filter_upwards [hd.continuousAt.eventually_ne hp.ne'] with w hw
    exact Real.log_div (by positivity) hw
  change Δ (fun w ↦ Real.log (2 * R / D w)) z = _
  have hdlog : ContDiffAt ℝ 2 (Real.log ∘ D) z := hd.log hp.ne'
  rw [(laplacian_congr_nhds he).eq_of_nhds,
    contDiffAt_const.laplacian_sub hdlog, laplacian_const]
  have hgap : Δ (Real.log ∘ D) z = -(2 * R / D z) ^ 2 := laplacian_log_disk_gap hp
  rw [hgap]
  simp [D]

end Escaping
