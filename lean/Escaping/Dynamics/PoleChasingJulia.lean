/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Orbits
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Spherical normality on open sets of live orbits -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Filter Orbit
open scoped Topology OnePoint

/-- Normality of the actual iterates on U, in the compact-open topology on continuous maps
to the sphere. For the compact metrizable sphere this is local uniform spherical convergence. -/
def NormalIteratesOn (f : ℂ → Sphere) (U : Set ℂ) : Prop :=
  ∃ F : ℕ → C(U, Sphere), (∀ n z, F n z = atTime f n z.val) ∧
    ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(U, Sphere),
      Tendsto (fun n => F (u (v n))) atTop (𝓝 g)

/-- The Fatou set is the union of the open prepole-free regions of spherical normality. -/
def fatou (f : ℂ → Sphere) : Set ℂ :=
  ⋃₀ {U : Set ℂ | IsOpen U ∧ U ⊆ live f ∧ NormalIteratesOn f U}

def julia (f : ℂ → Sphere) : Set ℂ := (fatou f)ᶜ

/-- This inclusion follows from the prepole guard in the definition of the Fatou set. -/
theorem prepole_closure_subset_julia (f : ℂ → Sphere) : closure ((live f)ᶜ) ⊆ julia f := by
  have hF : IsOpen (fatou f) := isOpen_sUnion fun _ h => h.1
  apply closure_minimal _ hF.isClosed_compl
  apply compl_subset_compl.mpr
  exact sUnion_subset fun _ h => h.2.1

/-- The shifted super-exponential escaping skeleton from Section 2. -/
def skeleton (f : ℂ → Sphere) : Set ℂ :=
  {z | z ∈ escaping f ∩ julia f ∧ ∃ M : ℕ, ∀ t : ℕ, ∃ w : ℂ,
    atTime f (M + t) z = w ∧ Real.exp ((2 : ℝ) ^ (t + 1)) ≤ ‖w‖}

end Escaping.PoleChasing
