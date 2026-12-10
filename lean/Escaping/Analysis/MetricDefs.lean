/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # The two densities and their gluing along the circle of radius two -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter
open scoped Topology ContDiff

def twicePuncturedPlane : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

theorem isOpen_twicePuncturedPlane : IsOpen twicePuncturedPlane :=
  (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).inter isOpen_ne

def sigmaMid (z : ℂ) : ℝ :=
  (1 + Real.sqrt ‖z‖) ^ (1/4 : ℝ) * (1 + Real.sqrt ‖z - 1‖) ^ (1/4 : ℝ) /
    (25 * ‖z‖ ^ (3/4 : ℝ) * ‖z - 1‖ ^ (3/4 : ℝ))

def sigmaInfty (z : ℂ) : ℝ := 1 / (‖z‖ * (Real.log ‖z‖ + 100))

def sigma (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 2 then sigmaMid z else max (sigmaMid z) (sigmaInfty z)

theorem sigmaMid_pos {z : ℂ} (hz : z ∈ twicePuncturedPlane) : 0 < sigmaMid z := by
  obtain ⟨h₀, h₁⟩ := hz
  have hr := norm_pos_iff.mpr h₀
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  unfold sigmaMid
  positivity

theorem sigmaMid_contDiffAt {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    ContDiffAt ℝ ∞ sigmaMid z := by
  obtain ⟨h₀, h₁⟩ := hz
  have hr := norm_pos_iff.mpr h₀
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hR : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm ℝ h₀
  have hS : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w-1‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr h₁)
  unfold sigmaMid
  apply ContDiffAt.div
  · apply ContDiffAt.mul
    · exact (contDiffAt_const.add (hR.sqrt hr.ne')).rpow_const_of_ne (by positivity)
    · exact (contDiffAt_const.add (hS.sqrt hs.ne')).rpow_const_of_ne (by positivity)
  · exact (contDiffAt_const.mul (hR.rpow_const_of_ne hr.ne')).mul (hS.rpow_const_of_ne hs.ne')
  · positivity

theorem sigmaInfty_pos {z : ℂ} (hz : 1 < ‖z‖) : 0 < sigmaInfty z := by
  have h := Real.log_pos hz
  have hr : 0 < ‖z‖ := by linarith
  unfold sigmaInfty
  positivity

theorem sigmaInfty_contDiffAt {z : ℂ} (hz : 1 < ‖z‖) : ContDiffAt ℝ ∞ sigmaInfty z := by
  have hr : 0 < ‖z‖ := by linarith
  have hR : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm ℝ (norm_pos_iff.mp hr)
  have h := Real.log_pos hz
  exact contDiffAt_const.div (hR.mul ((hR.log hr.ne').add contDiffAt_const)) (by dsimp; positivity)

theorem sigma_strict_seam {z : ℂ} (hz : ‖z‖ = 2) :
    sigmaInfty z < 1/200 ∧ (1/200 : ℝ) < 1/100 ∧ 1/100 < sigmaMid z := by
  have hs : ‖z - 1‖ ≤ 3 := by
    have h := norm_sub_le z 1
    norm_num [hz] at h
    exact h
  have hn : z ≠ 1 := by rintro rfl; simp at hz
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hd : (2 : ℝ) ^ (3/4 : ℝ) * ‖z-1‖ ^ (3/4 : ℝ) < 4 := by
    rw [← Real.mul_rpow (by norm_num) ht.le]
    apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖z-1‖)
      (by linarith : 2 * ‖z-1‖ ≤ 6) 3
    linarith
  have hN : 1 ≤ (1 + Real.sqrt 2) ^ (1/4 : ℝ) * (1 + Real.sqrt ‖z-1‖) ^ (1/4 : ℝ) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith [Real.sqrt_nonneg 2]) (by norm_num))
      (Real.one_le_rpow (by linarith [Real.sqrt_nonneg ‖z-1‖]) (by norm_num))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, by norm_num, ?_⟩
  · rw [sigmaInfty, hz, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [sigmaMid, hz, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith

theorem sigmaMid_le_sigma (z : ℂ) : sigmaMid z ≤ sigma z := by
  unfold sigma
  split_ifs <;> simp

theorem sigma_pos {z : ℂ} (hz : z ∈ twicePuncturedPlane) : 0 < sigma z :=
  (sigmaMid_pos hz).trans_le (sigmaMid_le_sigma z)

theorem sigmaInfty_le_sigma {z : ℂ} (hz : 2 ≤ ‖z‖) : sigmaInfty z ≤ sigma z := by
  rcases hz.eq_or_lt with he | hl
  · obtain ⟨h₁, h₂, h₃⟩ := sigma_strict_seam he.symm
    exact ((h₁.trans (h₂.trans h₃)).le).trans (sigmaMid_le_sigma z)
  · simp [sigma, hl.not_ge]

theorem sigma_continuousOn : ContinuousOn sigma twicePuncturedPlane := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hm := (sigmaMid_contDiffAt hz).continuousAt
  rcases lt_trichotomy ‖z‖ 2 with h | h | h
  · apply hm.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const h] with w hw
    simp [sigma, hw.le]
  · have hg := (sigmaInfty_contDiffAt (z := z) (by linarith)).continuousAt
    obtain ⟨h₁, h₂, h₃⟩ := sigma_strict_seam h
    apply hm.congr_of_eventuallyEq
    filter_upwards [hg.eventually_lt hm (h₁.trans (h₂.trans h₃))] with w hw
    simp [sigma, max_eq_left hw.le]
  · have hg := (sigmaInfty_contDiffAt (z := z) (by linarith)).continuousAt
    apply ContinuousAt.congr_of_eventuallyEq (f := fun w ↦ max (sigmaMid w) (sigmaInfty w)) (hm.max hg)
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt h] with w hw
    simp [sigma, hw.not_ge]

end Escaping
