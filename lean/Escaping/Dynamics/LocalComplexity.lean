/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Entire
public import Escaping.Dynamics.Pullback
public import Escaping.DST.Complete

/-! # Local simultaneous Wadge classification from the analytic landing data -/

@[expose] public section
noncomputable section
namespace Escaping.Itinerary
open Set Filter Topology

theorem local_complexity_from_dips (f : ℂ → ℂ) (hf : Continuous f) (ho : IsOpenMap f)
    (J E : Set ℂ) (hJ : IsClosed J) (sub : E ⊆ J) (inv : ∀ z, f z ∈ E ↔ z ∈ E)
    (growth r rate : ℕ → ℝ) (gmono : Monotone growth) (gg : Tendsto growth atTop atTop)
    (rm : Monotone r) (rt : Tendsto r atTop atTop) (rg : Tendsto rate atTop atTop)
    (fast : ∀ z ∈ E, dominates f growth z) (dip : dips f E growth r)
    (U : Set ℂ) (hU : IsOpen U) (hne : (U ∩ E).Nonempty) :
    ∃ Φ : BaireSeq → ℂ, IsEmbedding Φ ∧ range Φ ⊆ (U ∩ J) \ (Entire.bounded f ∪ Entire.fast f rate) ∧
      Φ ⁻¹' Entire.escaping f = C₃ ∧ Φ ⁻¹' Entire.bungee f = C₃ᶜ ∧
      Φ ⁻¹' Entire.slow f rate = C₃ ∧
      ¬ Sigma₃ (U ∩ J ∩ Entire.escaping f) ∧ ¬ Pi₃ (U ∩ J ∩ Entire.bungee f) ∧
      ¬ Sigma₃ (U ∩ J ∩ Entire.slow f rate) := by
  let _ : CompleteSpace J := hJ.completeSpace_coe
  obtain ⟨z,hzu,hz⟩ := hne
  obtain ⟨L,hL⟩ := fast z hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp (gg.eventually (eventually_gt_atTop (r 0)))
  let p : State J := ⟨⟨z,sub hz⟩,L+N,0⟩
  have good : landingState f E J r p := by
    refine ⟨hz,fun n hn => ?_⟩
    change L+N ≤ n at hn
    have he : L+(n-L)=n := by omega
    have h := hL (n-L)
    rw [he] at h
    exact (hN _ (by omega : N ≤ n-L)).trans_le h
  obtain ⟨φ,hφ,whereφ,esc,ub,nf⟩ := embedding_from_landings
    (fun n (x : J) => ‖f^[n] x.val‖) (fun _ => (hf.iterate _).norm.comp continuous_subtype_val)
    r rate rm rt _ (land_of_dips f hf ho J E sub inv growth r rate gmono gg rm rg fast dip)
    (hU.preimage continuous_subtype_val) p good hzu
  let Φ (a : BaireSeq) : ℂ := (φ a).val
  have emb : IsEmbedding Φ := IsEmbedding.subtypeVal.comp hφ
  have loc (a) : Φ a ∈ U ∩ J := ⟨whereφ (mem_range_self a),(φ a).property⟩
  have bounded' (a) : Φ a ∉ Entire.bounded f := ub a
  have fast' (a) : Φ a ∉ Entire.fast f rate := nf a
  have e : Φ ⁻¹' Entire.escaping f = C₃ := ext fun a => esc a
  have b : Φ ⁻¹' Entire.bungee f = C₃ᶜ := by
    ext a
    change (¬ (Φ a ∈ Entire.escaping f ∨ Φ a ∈ Entire.bounded f)) ↔ a ∉ C₃
    have ea : Φ a ∈ Entire.escaping f ↔ a ∈ C₃ := esc a
    simp [ea,bounded' a]
  have sl : Φ ⁻¹' Entire.slow f rate = C₃ := by
    ext a
    change (Φ a ∈ Entire.escaping f ∧ Φ a ∉ Entire.fast f rate) ↔ a ∈ C₃
    rw [and_iff_left (fast' a)]
    exact esc a
  have patch (s : Set ℂ) : Φ ⁻¹' (U ∩ J ∩ s) = Φ ⁻¹' s := by
    ext a; exact ⟨And.right,fun h => ⟨loc a,h⟩⟩
  refine ⟨Φ,emb,?_,e,b,sl,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩; exact ⟨loc a,fun h => h.elim (bounded' a) (fast' a)⟩
  · intro H
    have pre := H.preimage emb.continuous
    rw [patch,e] at pre; exact C₃_not_sigma₃ pre
  · intro H
    have pre := H.preimage emb.continuous
    rw [patch,b] at pre; exact (third_level_completeness.{0}).2.2.2.1 pre
  · intro H
    have pre := H.preimage emb.continuous
    rw [patch,sl] at pre; exact C₃_not_sigma₃ pre

end Escaping.Itinerary
