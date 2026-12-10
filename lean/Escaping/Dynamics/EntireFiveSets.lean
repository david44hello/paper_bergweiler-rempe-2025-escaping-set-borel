/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.EntireSpectrum
public import Escaping.Dynamics.BoundedJuliaEntire

/-! # The five orbit sets of a transcendental entire function -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology Julia Entire

/-- Exact second-level complexity, category, and a Cantor reduction in each Julia patch. -/
def LocalSecondLevel.{u} (J S : Set ℂ) : Prop :=
  Sigma₂ S ∧ Dense (Subtype.val ⁻¹' S : Set J) ∧ IsMeagre (Subtype.val ⁻¹' S : Set J) ∧
    ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
      (∃ φ : CantorSeq → ℂ, IsClosedEmbedding φ ∧ range φ ⊆ U ∩ J ∧ φ ⁻¹' S = C₂) ∧
      ¬ IsGδ (U ∩ (J ∩ S)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
        (E : Set X), Sigma₂ E → Reduces E (U ∩ (J ∩ S))

/-- Uniformly on all sufficiently large radii, the five orbit sets have their
respective exact Wadge classes in every Julia patch. The fast escaping set uses
the actual maximum-modulus iterates. -/
theorem entire_five_set_classification.{u} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop,
      let rate := fun n : ℕ => (circleMaximum f)^[n] R
      let J := julia f hf.continuous
      let I := escaping f
      let S := slow f rate
      let B := bungee f
      LocalSecondLevel.{u} J (fast f rate) ∧ LocalSecondLevel.{u} J (bounded f) ∧
        Pi₃ I ∧ Pi₃ S ∧ Sigma₃ B ∧
        Dense (Subtype.val ⁻¹' I : Set J) ∧ IsMeagre (Subtype.val ⁻¹' I : Set J) ∧
        Dense (Subtype.val ⁻¹' S : Set J) ∧ IsMeagre (Subtype.val ⁻¹' S : Set J) ∧
        Dense (Subtype.val ⁻¹' B : Set J) ∧ (Subtype.val ⁻¹' B : Set J) ∈ residual _ ∧
        ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
          ¬ Sigma₃ (U ∩ J ∩ I) ∧ ¬ Sigma₃ (U ∩ J ∩ S) ∧ ¬ Pi₃ (U ∩ J ∩ B) ∧
          ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
            (E : Set X), (Pi₃ E → Reduces E (U ∩ J ∩ S) ∧ Reduces E (U ∩ J ∩ I)) ∧
              (Sigma₃ E → Reduces E (U ∩ J ∩ B)) := by
  let J := julia f hf.continuous
  have closedJ := isClosed_julia f hf.continuous
  have : CompleteSpace J := closedJ.completeSpace_coe
  have kd := dense_bounded_on_julia hf hn
  have km := entire_bounded_meagre hf hn
  filter_upwards [Fatou.eventually_iterated_radii hf hn,eventually_ge_atTop (0:ℝ)] with R hR hpos
  let rate := fun n : ℕ => (circleMaximum f)^[n] R
  have gr : Tendsto rate atTop atTop := tendsto_atTop_mono (fun n => (hR n).1)
    (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop)
  have af := entire_fast_classification.{u} hf hn hpos gr
  have ⟨piI,sigmaK,sigmaB,_,piS⟩ := upper_bounds f hf.continuous rate
  have boundedLocal : LocalSecondLevel.{u} J (bounded f) := ⟨sigmaK,kd,km,fun U op hm =>
    local_hurewicz_completeness J (bounded f) U closedJ kd km (sigmaK.preimage continuous_subtype_val) op hm⟩
  obtain ⟨ds,ms,di,mi,res,reduce⟩ := entire_orbit_spectrum.{u} hf hn gr
  refine ⟨af,boundedLocal,piI,piS,sigmaB,di,mi,ds,ms,dense_of_mem_residual res,res,?_⟩
  intro U hU hm
  obtain ⟨_,_,_,_,_,_,hi,hb,hs⟩ := entire_wadge_embedding hf hn rate gr hU hm
  exact ⟨hi,hs,hb,reduce U hU hm⟩

end Escaping
