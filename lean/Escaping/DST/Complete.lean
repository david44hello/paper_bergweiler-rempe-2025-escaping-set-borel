/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Reduction
public import Escaping.DST.SecondDiagonal

/-! # Sharp Wadge completeness of the canonical tests -/

@[expose] public section
namespace Escaping
open Set Topology

theorem C₃_not_sigma₃ : ¬ Sigma₃ C₃ := by
  obtain ⟨f,hf,he⟩ := reduces_C₃_of_pi₃ diagonal₃_pi₃
  intro h
  exact diagonal₃_not_sigma₃ (he ▸ h.preimage hf)

theorem C₂_not_isGδ : ¬ IsGδ C₂ := by
  obtain ⟨f,hf,he⟩ := reduces_C₂_of_sigma₂ diagonal₂_sigma₂
  intro h
  exact diagonal₂_not_isGδ (he ▸ h.preimage hf)

/-- Divergence of a sequence of naturals to infinity and its failure are
respectively complete for the third multiplicative and additive Borel classes. -/
theorem third_level_completeness.{u} :
    Pi₃ C₃ ∧ ¬ Sigma₃ C₃ ∧ Sigma₃ C₃ᶜ ∧ ¬ Pi₃ C₃ᶜ ∧
    ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X] (s : Set X),
      (Pi₃ s → Reduces s C₃) ∧ (Sigma₃ s → Reduces s C₃ᶜ) := by
  refine ⟨pi₃_C₃,C₃_not_sigma₃,pi₃_C₃.compl_sigma₃,fun h => C₃_not_sigma₃ (by simpa using h.compl_sigma₃),?_⟩
  intro X _ _ _ s
  exact ⟨reduces_C₃_of_pi₃,fun h => by simpa using (reduces_C₃_of_pi₃ h.compl_pi₃).compl⟩

/-- Eventual zero on Cantor space and its complement are complete for the
second additive and multiplicative classes, including their strictness. -/
theorem second_level_completeness.{u} :
    Sigma₂ C₂ ∧ ¬ IsGδ C₂ ∧ IsGδ C₂ᶜ ∧ ¬ Sigma₂ C₂ᶜ ∧
    ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X] (s : Set X),
      (Sigma₂ s → Reduces s C₂) ∧ (IsGδ s → Reduces s C₂ᶜ) := by
  refine ⟨sigma₂_C₂,C₂_not_isGδ,sigma₂_C₂.compl_isGδ,fun h => C₂_not_isGδ (by simpa using h.compl_isGδ),?_⟩
  intro X _ _ _ s
  exact ⟨reduces_C₂_of_sigma₂,fun h => by simpa using (reduces_C₂_of_sigma₂ (sigma₂_compl_of_isGδ h)).compl⟩

end Escaping
