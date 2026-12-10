/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Metric

/-! # The explicit supporting metric on the twice-punctured plane -/

@[expose] public section
namespace Escaping
open Set InnerProductSpace
open scoped Laplacian Topology ContDiff

/-- The explicit continuous density dominates the cusp density outside radius
two and at each point has a smooth supporting branch of curvature at most −1. -/
theorem explicit_punctured_metric :
    ContinuousOn sigma twicePuncturedPlane ∧ (∀ z ∈ twicePuncturedPlane, 0 < sigma z) ∧
    (∀ z : ℂ, 2 ≤ ‖z‖ → 1/(‖z‖*(Real.log ‖z‖+100)) ≤ sigma z) ∧
    ∀ z ∈ twicePuncturedPlane, ∃ V : Set ℂ, ∃ τ : ℂ → ℝ,
      IsOpen V ∧ z ∈ V ∧ V ⊆ twicePuncturedPlane ∧ (τ = sigmaMid ∨ τ = sigmaInfty) ∧ τ z = sigma z ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ τ w ∧ 0 < τ w ∧ τ w ≤ sigma w ∧ τ w ^ 2 ≤ Δ (Real.log ∘ τ) w := by
  exact ⟨sigma_continuousOn,fun _ => sigma_pos,fun _ => sigmaInfty_le_sigma,
    fun _ => sigma_exists_smooth_support⟩

end Escaping
