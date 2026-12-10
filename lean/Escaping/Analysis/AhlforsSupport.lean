/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Supporting submetrics in the Ahlfors lemma -/

@[expose] public section
namespace Escaping

open Filter InnerProductSpace
open scoped Topology Laplacian

/-- A positive local lower support touching the density, with curvature at most minus one
at the point of contact. All regularity and inequalities are local on the plane. -/
def HasAhlforsSupportAt (σ : ℂ → ℝ) (w : ℂ) : Prop :=
  ∃ τ : ℂ → ℝ, ContDiffAt ℝ 2 τ w ∧ 0 < τ w ∧ τ w = σ w ∧
    (∀ᶠ u in 𝓝 w, τ u ≤ σ u) ∧ τ w ^ 2 ≤ Δ (Real.log ∘ τ) w

end Escaping
