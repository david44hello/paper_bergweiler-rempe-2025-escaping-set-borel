/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.MetricCurvature
public import Escaping.Analysis.AhlforsSupport
import Mathlib.Tactic

/-! # Smooth local supporting metrics for the twice-punctured plane -/

@[expose] public section
namespace Escaping
open Set Filter InnerProductSpace Laplacian
open scoped Topology ContDiff

/-- On an open neighborhood of every point, one of the two explicit branches is a
positive smooth lower support, and satisfies the curvature bound on the whole neighborhood. -/
theorem sigma_exists_smooth_support {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    ∃ (V : Set ℂ) (τ : ℂ → ℝ), IsOpen V ∧ z ∈ V ∧ V ⊆ twicePuncturedPlane ∧
      (τ = sigmaMid ∨ τ = sigmaInfty) ∧ τ z = sigma z ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ τ w ∧ 0 < τ w ∧ τ w ≤ sigma w ∧
        τ w ^ 2 ≤ Δ (Real.log ∘ τ) w := by
  by_cases he : sigmaMid z = sigma z
  · refine ⟨twicePuncturedPlane, sigmaMid, isOpen_twicePuncturedPlane, hz, Subset.rfl,
      Or.inl rfl, he, ?_⟩
    exact fun w hw ↦ ⟨sigmaMid_contDiffAt hw, sigmaMid_pos hw, sigmaMid_le_sigma w,
      sigmaMid_curvature hw⟩
  · have h : 2 < ‖z‖ := by
      by_contra! h
      exact he (by simp [sigma, h])
    have he' : sigmaInfty z = sigma z := by
      rcases le_total (sigmaMid z) (sigmaInfty z) with hl | hl
      · simp [sigma, h.not_ge, max_eq_right hl]
      · exact False.elim (he (by simp [sigma, h.not_ge, max_eq_left hl]))
    refine ⟨twicePuncturedPlane ∩ {w : ℂ | 2 < ‖w‖}, sigmaInfty,
      isOpen_twicePuncturedPlane.inter (isOpen_lt continuous_const continuous_norm),
      ⟨hz, h⟩, inter_subset_left, Or.inr rfl, he', ?_⟩
    intro w hw
    have h₂ : 2 < ‖w‖ := hw.2
    have h₁ : 1 < ‖w‖ := by linarith
    exact ⟨sigmaInfty_contDiffAt h₁, sigmaInfty_pos h₁, sigmaInfty_le_sigma h₂.le,
      (sigmaInfty_curvature h₁).ge⟩

/-- The glued density meets the support hypothesis of the Ahlfors disk lemma. -/
theorem sigma_hasAhlforsSupportAt {z : ℂ} (hz : z ∈ twicePuncturedPlane) :
    HasAhlforsSupportAt sigma z := by
  obtain ⟨V, τ, hV, hzV, _, _, he, h⟩ := sigma_exists_smooth_support hz
  obtain ⟨hs, hp, _, hcurv⟩ := h z hzV
  refine ⟨τ, hs.of_le (by simp), hp, he, ?_, hcurv⟩
  filter_upwards [hV.mem_nhds hzV] with w hw using (h w hw).2.2.1

end Escaping
