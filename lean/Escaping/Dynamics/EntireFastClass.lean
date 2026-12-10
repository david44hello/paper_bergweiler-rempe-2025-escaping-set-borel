/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.EntireWadge
public import Escaping.DST.HurewiczComplete
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Exact second Borel level for the classical fast escaping set -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology Julia Entire

theorem dense_on_support {X : Type*} [TopologicalSpace X] {J S : Set X}
    (patch : ∀ U : Set X, IsOpen U → (U ∩ J).Nonempty → (U ∩ J ∩ S).Nonempty) :
    Dense (Subtype.val ⁻¹' S : Set J) := by
  apply dense_iff_inter_open.mpr
  rintro V hV ⟨x,hx⟩
  obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨y,⟨hyU,hyJ⟩,hyS⟩ := patch U hU ⟨x.val,hx,x.property⟩
  exact ⟨⟨y,hyJ⟩,hyU,hyS⟩

theorem meagre_of_sigma₂_dense_compl {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : Sigma₂ S) (hc : Dense Sᶜ) : IsMeagre S := by
  obtain ⟨F,hF,rfl⟩ := h
  exact isMeagre_iUnion fun i => (isClosed_isNowhereDense_iff_compl.mpr
    ⟨(hF i).isOpen_compl,hc.mono (compl_subset_compl.mpr (subset_iUnion F i))⟩).2.isMeagre

theorem openMap_of_transcendental_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) : IsOpenMap f :=
  (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).is_constant_or_isOpenMap.resolve_left (by
    rintro ⟨c,h⟩; exact hn ⟨Polynomial.C c,fun z => by simp [h z]⟩)

theorem dense_fast_on_julia {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {R : ℝ} (hR : 0 ≤ R) :
    Dense (Subtype.val ⁻¹' fast f (fun n : ℕ => (circleMaximum f)^[n] R) : Set (julia f hf.continuous)) := by
  let rate := fun n : ℕ => (circleMaximum f)^[n] R
  let E := julia f hf.continuous ∩ fast f rate
  obtain ⟨a,b,c,hab,_,_,hp⟩ := Fatou.exists_fast_escaping_julia_targets hf hn hR 0
  have ha := hp a (by simp)
  have hb := hp b (by simp)
  have back (z : ℂ) (h : f z ∈ E) : z ∈ E := by
    obtain ⟨hj,L,hL⟩ := h
    refine ⟨(invariant hf.continuous (openMap_of_transcendental_entire hf hn) z).mp hj,L+1,fun n => ?_⟩
    rw [show n+(L+1)=(n+L)+1 by omega,Function.iterate_succ_apply]
    exact hL n
  apply dense_on_support
  rintro U hU ⟨q,hqU,hqJ⟩
  have clo := Dip.mem_closure_of_not_normalAt_iterates hf back
    (show a ∈ E from ⟨ha.1,ha.2.1⟩) (show b ∈ E from ⟨hb.1,hb.2.1⟩) hab hqJ
  obtain ⟨p,hpU,hpJ,hpF⟩ := mem_closure_iff.mp clo U hU hqU
  exact ⟨p,⟨hpU,hpJ⟩,hpF⟩

/-- For an admissible radius, the fast escaping set is dense and meagre on
the Julia set. Every Julia patch contains a closed Cantor embedding coding
eventual zero, so the patch is Σ⁰₂-hard and fails to be Gδ. -/
theorem entire_fast_classification.{u} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {R : ℝ} (hR : 0 ≤ R)
    (gr : Tendsto (fun n : ℕ => (circleMaximum f)^[n] R) atTop atTop) :
    let J := julia f hf.continuous
    let A := fast f (fun n : ℕ => (circleMaximum f)^[n] R)
    Sigma₂ A ∧ Dense (Subtype.val ⁻¹' A : Set J) ∧ IsMeagre (Subtype.val ⁻¹' A : Set J) ∧
    ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
      (∃ φ : CantorSeq → ℂ, IsClosedEmbedding φ ∧ range φ ⊆ U ∩ J ∧ φ ⁻¹' A = C₂) ∧
      ¬ IsGδ (U ∩ (J ∩ A)) ∧
      ∀ (Z : Type u) [TopologicalSpace Z] [SecondCountableTopology Z] [ZeroDimensionalSpace Z]
        (S : Set Z), Sigma₂ S → Reduces S (U ∩ (J ∩ A)) := by
  let J := julia f hf.continuous
  let rate := fun n : ℕ => (circleMaximum f)^[n] R
  let A := fast f rate
  have σ := fast_sigma₂ hf.continuous rate
  have σJ : Sigma₂ (Subtype.val ⁻¹' A : Set J) := σ.preimage continuous_subtype_val
  have hd := dense_fast_on_julia hf hn hR
  have hc : Dense (Subtype.val ⁻¹' Aᶜ : Set J) := by
    apply dense_on_support
    intro U hU hm
    obtain ⟨φ,_,hφ,_⟩ := entire_wadge_embedding hf hn rate gr hU hm
    have w := hφ (mem_range_self (fun _ : ℕ => 0))
    exact ⟨_,w.1,fun h => w.2 (.inr h)⟩
  have hmeag := meagre_of_sigma₂_dense_compl σJ hc
  exact ⟨σ,hd,hmeag,fun U hU hm =>
    local_hurewicz_completeness J A U (isClosed_julia ..) hd hmeag σJ hU hm⟩

end Escaping
