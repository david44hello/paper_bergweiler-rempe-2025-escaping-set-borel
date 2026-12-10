/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.FatouSelection
public import Escaping.Dynamics.FatouSigned
public import Escaping.Dynamics.TargetsAnalytic
import Mathlib.Tactic

/-! # Fast escaping Julia targets for a transcendental entire function -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set

/-- Every nonnegative level at every sufficiently large radius contains a point
of spherical nonnormality of the actual iterates. -/
theorem julia_fast_levels_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, z ∈ Julia.julia f hf.continuous ∧
      ∀ n : ℕ, (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖ := by
  filter_upwards [Targets.fast_levels_entire hf hn, eventually_iterated_radii hf hn,
    eventually_gt_atTop (1 : ℝ)] with R hseed hr hR
  intro L
  let r := fun n : ℕ ↦ (circleMaximum f)^[n+L] R
  have hlow (n : ℕ) : R + n ≤ r n := by
    have H := (hr (n+L)).1
    push_cast at H
    dsimp [r]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono hlow
    (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop)
  obtain ⟨z, hz⟩ := hseed (L+1)
  have hs : z ∈ level f 0 (fun n ↦ r (n+1)) := by
    intro n
    simpa [r, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hz n
  have hr' (n : ℕ) : 1 < r n := by linarith [hlow n, Nat.cast_nonneg (α := ℝ) n]
  have step (n : ℕ) : r (n+1) = circleMaximum f (r n) := by
    change (circleMaximum f)^[n+1+L] R = circleMaximum f ((circleMaximum f)^[n+L] R)
    rw [show n+1+L = (n+L)+1 by omega, Function.iterate_succ_apply']
  obtain ⟨w, hw, hnon⟩ := exists_nonnormal_in_level hf hn hr' ht step ⟨z, hs⟩
  exact ⟨w, hnon, fun n ↦ by simpa [r] using hw n⟩

/-- Three distinct Julia points in the classical fast escaping set at a common
radius, with the frozen lower bounds along each entire forward orbit. -/
theorem fast_escaping_julia_target_triple {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ p₁ p₂ p₃ : ℂ, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ∀ z ∈ ({p₁, p₂, p₃} : Set ℂ), z ∈ Julia.julia f hf.continuous ∧
        z ∈ Entire.fast f (fun n ↦ (circleMaximum f)^[n] R) ∧
        ∀ n : ℕ, B+1 < ‖f^[n] z‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖f^[n] z‖ :=
  target_triple_of_julia_levels hf hn (julia_fast_levels_entire hf hn) B

/-- At any fixed admissible comparison radius, the same three targets belong to
the classical fast escaping set and to the Julia set. -/
theorem exists_fast_escaping_julia_targets {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {R₀ : ℝ} (h₀ : 0 ≤ R₀) (B : ℝ) :
    ∃ p₁ p₂ p₃ : ℂ, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ∀ z ∈ ({p₁,p₂,p₃} : Set ℂ), z ∈ Julia.julia f hf.continuous ∧
        z ∈ Entire.fast f (fun n ↦ (circleMaximum f)^[n] R₀) ∧
        ∀ n : ℕ, B+1 < ‖f^[n] z‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖f^[n] z‖ :=
  targets_of_julia_levels hf hn (julia_fast_levels_entire hf hn) h₀ B

end Escaping.Fatou
