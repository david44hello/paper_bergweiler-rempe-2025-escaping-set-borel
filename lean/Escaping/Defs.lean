/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.InductiveDimension.Classes

/-! # Finite Borel classes and the canonical sequence tests -/

@[expose] public section
namespace Escaping
open Set Filter

abbrev BaireSeq := ℕ → ℕ
abbrev CantorSeq := ℕ → Bool

def C₃ : Set BaireSeq := {x | Tendsto x atTop atTop}
def C₂ : Set CantorSeq := {x | ∃ N, ∀ n ≥ N, x n = false}

variable {X : Type*} [TopologicalSpace X]

def Sigma₂ (s : Set X) : Prop := ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n
def Pi₃ (s : Set X) : Prop := ∃ F : ℕ → Set X, (∀ n, Sigma₂ (F n)) ∧ s = ⋂ n, F n
def Sigma₃ (s : Set X) : Prop := ∃ G : ℕ → Set X, (∀ n, IsGδ (G n)) ∧ s = ⋃ n, G n

def Reduces {Y : Type*} [TopologicalSpace Y] (s : Set X) (t : Set Y) : Prop :=
  ∃ f : X → Y, Continuous f ∧ f ⁻¹' t = s

end Escaping
