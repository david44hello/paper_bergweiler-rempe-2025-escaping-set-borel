/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.FatouComponent
public import Escaping.Dynamics.FatouRadii
import Mathlib.Tactic

/-! # The Fatou-component comparison at every integer level -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set

/-- The paper's integer level: a negative index delays the orbit and a
positive index advances the maximum-modulus comparison sequence. -/
def signedLevel (f : ℂ → ℂ) (R : ℝ) (L : ℤ) : Set ℂ :=
  level f (-L).toNat (fun n ↦ (circleMaximum f)^[n+L.toNat] R)

/-- A connected set of Fatou points meeting level L is contained in level L−1,
for any integer L and any radius whose iterates stay above one and escape. -/
theorem fatou_component_level_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {R : ℝ}
    (hr : ∀ n : ℕ, 1 < (circleMaximum f)^[n] R)
    (ht : Tendsto (fun n : ℕ ↦ (circleMaximum f)^[n] R) atTop atTop)
    (L : ℤ) {U : Set ℂ} (hU : IsPreconnected U)
    (hu : ∀ z ∈ U, Julia.normal f hf.continuous z) (hs : (U ∩ signedLevel f R L).Nonempty) :
    U ⊆ signedLevel f R (L-1) := by
  let K := (L-1).toNat
  let T := (-(L-1)).toNat
  let r := fun n : ℕ ↦ (circleMaximum f)^[n+K] R
  change U ⊆ level f T r
  refine component_level hf hn (fun n ↦ hr (n+K)) (ht.comp (tendsto_add_atTop_nat K))
    (fun n ↦ ?_) hU (fun z hz ↦ hu z hz.1) ?_
  · rw [show n+1+K = (n+K)+1 by omega, Function.iterate_succ_apply']
  · obtain ⟨z, hzU, hz⟩ := hs
    refine ⟨z, hzU, fun n ↦ ?_⟩
    let d := T - (-L).toNat
    have H := hz (n+d)
    change (circleMaximum f)^[(n+d)+L.toNat] R ≤ ‖f^[(n+d)+(-L).toNat] z‖ at H
    change (circleMaximum f)^[n+1+K] R ≤ ‖f^[n+T] z‖
    have h₁ : n+d+L.toNat = n+1+K := by dsimp [d, T, K]; omega
    have h₂ : n+d+(-L).toNat = n+T := by dsimp [d, T]; omega
    rwa [h₁, h₂] at H

/-- All sufficiently large radii satisfy the Fatou component comparison for
every integer level, simultaneously. -/
theorem eventually_fatou_component_level_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop, ∀ (L : ℤ) (U : Set ℂ), IsPreconnected U →
      (∀ z ∈ U, Julia.normal f hf.continuous z) → (U ∩ signedLevel f R L).Nonempty →
      U ⊆ signedLevel f R (L-1) := by
  filter_upwards [eventually_iterated_radii hf hn, eventually_gt_atTop (1 : ℝ)] with R h hR
  intro L U hU
  refine fatou_component_level_entire hf hn ?_ ?_ L hU
  · intro n
    linarith [(h n).1, Nat.cast_nonneg (α := ℝ) n]
  · exact tendsto_atTop_mono (fun n ↦ (h n).1)
      (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop)

end Escaping.Fatou
