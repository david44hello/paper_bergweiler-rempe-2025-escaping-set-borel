/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Complete
public import Escaping.DST.Hurewicz

/-! # Local exact complexity of dense meager Fσ sets -/

@[expose] public section
namespace Escaping
open Set Topology

/-- Every open patch of the closed support admits a closed Cantor
embedding witnessing full second-level hardness and failure of Gδ. -/
theorem local_hurewicz_completeness.{u,v} {X : Type u} [MetricSpace X] [CompleteSpace X]
    (J S U : Set X) (hJ : IsClosed J) (hd : Dense ((↑) ⁻¹' S : Set J))
    (hm : IsMeagre ((↑) ⁻¹' S : Set J)) (hσ : Sigma₂ ((↑) ⁻¹' S : Set J))
    (hU : IsOpen U) (hne : (U ∩ J).Nonempty) :
    (∃ f : CantorSeq → X, IsClosedEmbedding f ∧ range f ⊆ U ∩ J ∧ f ⁻¹' S = C₂) ∧
      ¬ IsGδ (U ∩ (J ∩ S)) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] [SecondCountableTopology Z] [ZeroDimensionalSpace Z]
        (E : Set Z), Sigma₂ E → Reduces E (U ∩ (J ∩ S)) := by
  obtain ⟨f,hf,hr,hpre⟩ := hurewicz_embedding hJ hd hm hσ hU hne
  have he : f ⁻¹' (U ∩ (J ∩ S)) = C₂ := by
    rw [← hpre]
    ext a
    have h := hr (mem_range_self a)
    exact ⟨fun h => h.2.2,fun ha => ⟨h.1,h.2,ha⟩⟩
  refine ⟨⟨f,hf,hr,hpre⟩,fun h => C₂_not_isGδ (he ▸ h.preimage hf.continuous),?_⟩
  intro Z _ _ _ E hE
  exact (reduces_C₂_of_sigma₂ hE).trans ⟨f,hf.continuous,he⟩

end Escaping
