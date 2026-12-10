/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Ahlfors
public import Escaping.Analysis.Metric
public import Escaping.Analysis.SchottkyRadial

/-! # Quantitative Schottky–Ahlfors inequality for a map omitting zero and one -/

@[expose] public section
namespace Escaping
open Set Metric

/-- The explicit twice-punctured-plane metric bounds the derivative on the unit disk. -/
theorem schottky_derivative {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (homit : MapsTo g (ball 0 1) twicePuncturedPlane) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    sigma (g z) * ‖deriv g z‖ ≤ 2 / (1 - ‖z‖ ^ 2) :=
  ahlfors_schwarz isOpen_twicePuncturedPlane sigma_continuousOn
    (fun _ hw ↦ sigma_hasAhlforsSupportAt hw) hg homit hz

/-- Both explicit estimates in the Schottky–Ahlfors corollary of Appendix A. -/
theorem schottky_distance {g : ℂ → ℂ} {ζ : ℂ} {A : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (homit : MapsTo g (ball 0 1) twicePuncturedPlane)
    (hζ : ‖ζ‖ < 1) (hA : 2 ≤ A) (h0 : A < ‖g 0‖) (h1 : ‖g ζ‖ ≤ A) :
    Real.log ((Real.log ‖g 0‖ + 100) / (Real.log A + 100)) ≤
      Real.log ((1 + ‖ζ‖) / (1 - ‖ζ‖)) ∧
    1 - ‖ζ‖ ≤ 2 * (Real.log A + 100) / (Real.log ‖g 0‖ + 100) := by
  apply schottky_radial_comparison hg hζ hA h0 h1
  intro z hz hz₂
  exact (mul_le_mul_of_nonneg_right (sigmaInfty_le_sigma hz₂) (norm_nonneg _)).trans
    (schottky_derivative hg homit hz)

end Escaping
