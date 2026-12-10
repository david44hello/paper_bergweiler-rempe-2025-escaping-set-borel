/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeromorphicClassification

/-! # Continuous reductions to escaping and bungee points inside every Julia patch -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology

private theorem sigma₂_inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : Sigma₂ s) (ht : Sigma₂ t) : Sigma₂ (s ∩ t) := by
  obtain ⟨F,hF,rfl⟩ := hs
  obtain ⟨G,hG,rfl⟩ := ht
  refine ⟨fun n => F n.unpair.1 ∩ G n.unpair.2,fun n => (hF _).inter (hG _),?_⟩
  ext x
  simp only [mem_inter_iff,mem_iUnion]
  constructor
  · rintro ⟨⟨i,hi⟩,j,hj⟩
    exact ⟨Nat.pair i j,by simpa using And.intro hi hj⟩
  · rintro ⟨n,hi,hj⟩
    exact ⟨⟨_,hi⟩,_,hj⟩

private theorem pi₃_local {s J U : Set ℂ} (hs : Pi₃ s) (hJ : IsClosed J) (hU : IsOpen U) :
    Pi₃ (U ∩ J ∩ s) := by
  obtain ⟨F,hF,rfl⟩ := hs
  have u : Sigma₂ U := by simpa using sigma₂_compl_of_isGδ hU.isClosed_compl.isGδ
  have j : Sigma₂ J := by
    refine ⟨fun _ => J,fun _ => hJ,Set.ext fun x => ?_⟩
    exact ⟨fun hx => mem_iUnion.mpr ⟨0,hx⟩,fun hx => (mem_iUnion.mp hx).choose_spec⟩
  exact ⟨fun n => (U ∩ J) ∩ F n,fun n => sigma₂_inter (sigma₂_inter u j) (hF n),by ext; simp [forall_and]⟩

private theorem sigma₃_local {s J U : Set ℂ} (hs : Sigma₃ s) (hJ : IsClosed J) (hU : IsOpen U) :
    Sigma₃ (U ∩ J ∩ s) := by
  obtain ⟨F,hF,rfl⟩ := hs
  exact ⟨fun n => (U ∩ J) ∩ F n,fun n => (hU.isGδ.inter hJ.isGδ).inter (hF n),inter_iUnion ..⟩

open Orbit Dip PoleChasing

/-- Local membership and full continuous hardness, uniformly over second-countable
zero-dimensional domains of arbitrary universe. -/
theorem meromorphic_local_wadge_complete.{u} {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {U : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) :
    let f := sphericalValue g
    let I := U ∩ julia f ∩ escaping f
    let B := U ∩ julia f ∩ bungee f
    Pi₃ I ∧ ¬ Sigma₃ I ∧ Sigma₃ B ∧ ¬ Pi₃ B ∧
      ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
        (S : Set X), (Pi₃ S → Reduces S I) ∧ (Sigma₃ S → Reduces S B) := by
  let f := sphericalValue g
  have hf := (sphericalMeromorphic_of_meromorphicOn hg).continuous
  have hJ : IsClosed (julia f) :=
    (show IsOpen (fatou f) from isOpen_sUnion fun _ h => h.1).isClosed_compl
  obtain ⟨Φ,emb,loc,_,ee,bb,hI,hB⟩ := meromorphic_local_embedding hg he
    (rate := fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop hU hmeet
  have pre (s : Set ℂ) : Φ ⁻¹' (U ∩ julia f ∩ s) = Φ ⁻¹' s :=
    ext fun a => ⟨And.right,fun h => ⟨(loc (mem_range_self a)).1.1,h⟩⟩
  refine ⟨pi₃_local (escaping_pi₃ f hf) hJ hU,hI,sigma₃_local (bungee_sigma₃ f hf) hJ hU,hB,?_⟩
  intro X _ _ _ S
  have complete := (third_level_completeness.{u}).2.2.2.2 X S
  exact ⟨fun hs => (complete.1 hs).trans ⟨Φ,emb.continuous,(pre _).trans ee⟩,
    fun hs => (complete.2 hs).trans ⟨Φ,emb.continuous,(pre _).trans bb⟩⟩

end Escaping
