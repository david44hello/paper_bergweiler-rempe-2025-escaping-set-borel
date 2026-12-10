/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Schottky
public import Escaping.Analysis.DipTwoTarget
public import Escaping.Analysis.DipJulia
import Mathlib.Tactic

/-! # The entire-function two-target dip lemma -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Metric Filter
open scoped Topology

/-- The project's unconditional Schottky–Ahlfors theorem supplies the disk estimate. -/
theorem schottkyLoss : SchottkyLoss := fun hg homit hζ hA h0 h1 ↦
  (schottky_distance hg homit hζ hA h0 h1).2

/-- Every disk about the center contains a bounded image. For entire iterates
at an escaping center this is equivalent to Julia membership. Only the target
values at time zero need to lie above the threshold. -/
theorem entire_two_target_dip {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {p₁ p₂ q : ℂ} {B : ℝ} {W : Set ℂ} (hW : W ∈ 𝓝 q)
    (hp : p₁ ≠ p₂) (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖)
    (hq : ∀ t : ℕ, B < ‖f^[t] q‖) (hg : ∀ t : ℕ, Real.exp (2^(t+1) : ℝ) ≤ ‖f^[t] q‖)
    (hj : EveryDiskDrops (fun t ↦ f^[t]) q B) :
    ∃ w ∈ W, ∃ n : ℕ, (∀ t ≤ n, B < ‖f^[t] w‖) ∧ (f^[n] w = p₁ ∨ f^[n] w = p₂) :=
  safeHit_of_schottky schottkyLoss (hf.iterate) hW hq hp h₁ h₂ hg hj

/-- The frozen lemma for entire functions, with the Julia hypothesis written
as failure of spherical normality on every neighborhood of the center. -/
theorem entire_two_target_dip_of_not_normalAt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {p₁ p₂ q : ℂ} {R : ℝ} {W : Set ℂ} (hW : W ∈ 𝓝 q)
    (hR : 0 < R) (hp : p₁ ≠ p₂) (h₁ : R + 1/2 < ‖p₁‖) (h₂ : R + 1/2 < ‖p₂‖)
    (hg : ∀ t : ℕ, max (2 * (max ‖p₁‖ ‖p₂‖ + 2)) (Real.exp (2^(t+1) : ℝ)) ≤ ‖f^[t] q‖)
    (hj : ¬ SphericallyNormalAt (fun t ↦ f^[t]) (fun t ↦ (hf.iterate t).continuous) q) :
    ∃ w ∈ W, ∃ n : ℕ, (∀ t ≤ n, R + 1/2 < ‖f^[t] w‖) ∧ (f^[n] w = p₁ ∨ f^[n] w = p₂) := by
  have hq (t : ℕ) : R + 1/2 < ‖f^[t] q‖ := by
    have := (le_max_left ..).trans (hg t)
    linarith [le_max_left ‖p₁‖ ‖p₂‖, norm_nonneg p₁]
  have hg' (t : ℕ) : Real.exp (2^(t+1) : ℝ) ≤ ‖f^[t] q‖ := (le_max_right ..).trans (hg t)
  have he : Tendsto (fun t : ℕ ↦ ‖f^[t] q‖) atTop atTop := by
    apply tendsto_atTop_mono hg'
    exact Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : 1 < (2:ℝ))).comp (tendsto_add_atTop_nat 1))
  exact entire_two_target_dip hf hW hp h₁ h₂ hq hg'
    ((everyDiskDrops_iff_not_normalAt hf.iterate (by linarith) hq he).mpr hj)

end Escaping.Dip
