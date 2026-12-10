/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Defs

/-! # Complement and continuous preimage in the first three Borel levels -/

@[expose] public section
namespace Escaping
open Set
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X}

theorem Sigma₂.compl_isGδ (h : Sigma₂ s) : IsGδ sᶜ := by
  obtain ⟨F,hF,rfl⟩ := h
  rw [compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hF n).isOpen_compl

theorem sigma₂_compl_of_isGδ (h : IsGδ s) : Sigma₂ sᶜ := by
  obtain ⟨U,hU,e⟩ := h.eq_iInter_nat
  exact ⟨fun n => (U n)ᶜ,fun n => (hU n).isClosed_compl,by rw [e,compl_iInter]⟩

theorem Pi₃.compl_sigma₃ (h : Pi₃ s) : Sigma₃ sᶜ := by
  obtain ⟨F,hF,rfl⟩ := h
  exact ⟨fun n => (F n)ᶜ,fun n => (hF n).compl_isGδ,compl_iInter _⟩

theorem Sigma₃.compl_pi₃ (h : Sigma₃ s) : Pi₃ sᶜ := by
  obtain ⟨G,hG,rfl⟩ := h
  exact ⟨fun n => (G n)ᶜ,fun n => sigma₂_compl_of_isGδ (hG n),compl_iUnion _⟩

theorem Sigma₂.preimage {f : Y → X} (h : Sigma₂ s) (hf : Continuous f) : Sigma₂ (f ⁻¹' s) := by
  obtain ⟨F,hF,rfl⟩ := h
  exact ⟨fun n => f ⁻¹' F n,fun n => (hF n).preimage hf,preimage_iUnion⟩

theorem Pi₃.preimage {f : Y → X} (h : Pi₃ s) (hf : Continuous f) : Pi₃ (f ⁻¹' s) := by
  obtain ⟨F,hF,rfl⟩ := h
  exact ⟨fun n => f ⁻¹' F n,fun n => (hF n).preimage hf,preimage_iInter⟩

theorem Sigma₃.preimage {f : Y → X} (h : Sigma₃ s) (hf : Continuous f) : Sigma₃ (f ⁻¹' s) := by
  obtain ⟨G,hG,rfl⟩ := h
  exact ⟨fun n => f ⁻¹' G n,fun n => (hG n).preimage hf,preimage_iUnion⟩

theorem Reduces.trans {Z : Type*} [TopologicalSpace Z] {t : Set Y} {u : Set Z}
    (h : Reduces s t) (h' : Reduces t u) : Reduces s u := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := h'
  exact ⟨g ∘ f,hg.comp hf,rfl⟩

theorem Reduces.compl {t : Set Y} (h : Reduces s t) : Reduces sᶜ tᶜ := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,hf,rfl⟩

end Escaping
