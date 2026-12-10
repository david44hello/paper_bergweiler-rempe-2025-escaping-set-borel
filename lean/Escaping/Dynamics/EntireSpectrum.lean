/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.EntireCategory
public import Escaping.Dynamics.EntireClassicalRate

/-! # Category and local completeness of the classical slow escaping set -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology Julia Entire

/-- Slow escaping orbits are dense and meagre on the Julia set. Every patch
receives all third-level reductions, with one Baire embedding working for
slow escape, unrestricted escape and bungee behavior. -/
theorem entire_orbit_spectrum.{u} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z)
    {rate : ℕ → ℝ} (grow : Tendsto rate atTop atTop) :
    let J := julia f hf.continuous
    Dense (Subtype.val ⁻¹' slow f rate : Set J) ∧
    IsMeagre (Subtype.val ⁻¹' slow f rate : Set J) ∧
    Dense (Subtype.val ⁻¹' escaping f : Set J) ∧
    IsMeagre (Subtype.val ⁻¹' escaping f : Set J) ∧
    (Subtype.val ⁻¹' bungee f : Set J) ∈ residual _ ∧
    ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
      ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
        (S : Set X),
        (Pi₃ S → Reduces S (U ∩ J ∩ slow f rate) ∧ Reduces S (U ∩ J ∩ escaping f)) ∧
        (Sigma₃ S → Reduces S (U ∩ J ∩ bungee f)) := by
  let J := julia f hf.continuous
  have ds : Dense (Subtype.val ⁻¹' slow f rate : Set J) := by
    apply dense_on_support
    intro U hU hm
    obtain ⟨Φ,_,loc,_,_,sl,_⟩ := entire_wadge_embedding hf hn rate grow hU hm
    have idS : (id : ℕ → ℕ) ∈ C₃ := tendsto_id
    exact ⟨Φ id,(loc (mem_range_self id)).1,show id ∈ Φ ⁻¹' slow f rate from sl ▸ idS⟩
  have meag := entire_escaping_meagre hf hn
  have sub : (Subtype.val ⁻¹' slow f rate : Set J) ⊆ Subtype.val ⁻¹' escaping f := fun _ h => h.1
  refine ⟨ds,meag.mono sub,ds.mono sub,meag,entire_bungee_residual hf hn,?_⟩
  intro U hU hm X _ _ _ S
  obtain ⟨Φ,emb,loc,ii,bb,sl,_⟩ := entire_wadge_embedding hf hn rate grow hU hm
  have pre (s : Set ℂ) : Φ ⁻¹' (U ∩ J ∩ s) = Φ ⁻¹' s :=
    ext fun a => ⟨And.right,fun h => ⟨(loc (mem_range_self a)).1,h⟩⟩
  have H := (third_level_completeness.{u}).2.2.2.2 X S
  exact ⟨fun h => ⟨(H.1 h).trans ⟨Φ,emb.continuous,(pre _).trans sl⟩,
    (H.1 h).trans ⟨Φ,emb.continuous,(pre _).trans ii⟩⟩,
    fun h => (H.2 h).trans ⟨Φ,emb.continuous,(pre _).trans bb⟩⟩

end Escaping
