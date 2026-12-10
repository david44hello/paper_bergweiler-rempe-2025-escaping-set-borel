/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.EntireFastClass

/-! # Baire category of actual entire orbits on the Julia set -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Metric Topology Julia Entire
open scoped Topology

/-- Every Julia patch hits one of two prescribed Julia points after any given time.
The preimage belongs to the Julia set by complete invariance. -/
theorem entire_late_hit {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : IsOpenMap f)
    {a b : ℂ} (ha : a ∈ julia f hf.continuous) (hb : b ∈ julia f hf.continuous)
    (hne : a ≠ b) {U : Set ℂ} (hU : IsOpen U) (hm : (U ∩ julia f hf.continuous).Nonempty) (N : ℕ) :
    ∃ x ∈ U ∩ julia f hf.continuous, ∃ k ≥ N, f^[k] x = a ∨ f^[k] x = b := by
  have inv (j : ℕ) (z : ℂ) : f^[j] z ∈ julia f hf.continuous ↔ z ∈ julia f hf.continuous := by
    induction j generalizing z with
    | zero => rfl
    | succ j ih => exact (ih (f z)).trans (invariant hf.continuous ho z)
  have op (j : ℕ) : IsOpenMap (f^[j]) := by
    induction j with
    | zero => intro V hV; simpa using hV
    | succ j ih => exact ih.comp ho
  obtain ⟨q,hqU,hqJ⟩ := hm
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (op N U hU) _ (mem_image_of_mem _ hqU)
  obtain ⟨j,y,hy,hit⟩ := Dip.hits_one_of_two_of_not_normalAt (fun j => hf.continuous.iterate j)
    hδ (fun j => (hf.iterate j).differentiableOn) ((inv N q).mpr hqJ) hne
  obtain ⟨x,hx,rfl⟩ := hsub hy
  have endpt : f^[j+N] x = a ∨ f^[j+N] x = b := by simpa only [Function.iterate_add_apply] using hit
  refine ⟨x,⟨hx,(inv _ _).mp (endpt.elim (fun e => e ▸ ha) (fun e => e ▸ hb))⟩,j+N,by omega,endpt⟩

theorem entire_escaping_meagre {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    IsMeagre (Subtype.val ⁻¹' escaping f : Set (julia f hf.continuous)) := by
  let J := julia f hf.continuous
  obtain ⟨a,b,c,hab,_,_,hp⟩ := Fatou.exists_fast_escaping_julia_targets hf hn (R₀ := 1) zero_le_one 0
  let M := max ‖a‖ ‖b‖ + 1
  let F (N : ℕ) : Set ℂ := ⋂ j ≥ N, {x : ℂ | M ≤ ‖f^[j] x‖}
  have closedF (N : ℕ) : IsClosed (F N) := isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (hf.continuous.iterate j).norm
  have denseF (N : ℕ) : Dense (Subtype.val ⁻¹' (F N)ᶜ : Set J) := by
    apply dense_on_support
    intro U hU hm
    obtain ⟨x,hx,k,hk,hit⟩ := entire_late_hit hf (openMap_of_transcendental_entire hf hn)
      (hp a (by simp)).1 (hp b (by simp)).1 hab hU hm N
    refine ⟨x,hx,fun h => ?_⟩
    have small : M ≤ ‖f^[k] x‖ := mem_iInter.mp (mem_iInter.mp h k) hk
    rcases hit with e|e <;> rw [e] at small <;> dsimp [M] at small <;>
      linarith [le_max_left ‖a‖ ‖b‖,le_max_right ‖a‖ ‖b‖]
  have meag (N : ℕ) : IsMeagre (Subtype.val ⁻¹' F N : Set J) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨((closedF N).preimage continuous_subtype_val).isOpen_compl,
      denseF N⟩).2.isMeagre
  apply (isMeagre_iUnion meag).mono
  intro x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp (show Tendsto (fun j => ‖f^[j] x.val‖) atTop atTop from hx) M)
  exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun j => mem_iInter.mpr (hN j)⟩

theorem entire_bounded_meagre {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    IsMeagre (Subtype.val ⁻¹' bounded f : Set (julia f hf.continuous)) := by
  have hc : Dense (Subtype.val ⁻¹' (bounded f)ᶜ : Set (julia f hf.continuous)) := by
    apply dense_on_support
    intro U hU hm
    obtain ⟨φ,_,hφ,_⟩ := entire_wadge_embedding hf hn (fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop hU hm
    have w := hφ (mem_range_self (fun _ : ℕ => 0))
    exact ⟨_,w.1,fun h => w.2 (.inl h)⟩
  exact meagre_of_sigma₂_dense_compl (((upper_bounds f hf.continuous (fun _ => 0)).2.1).preimage continuous_subtype_val) hc

theorem entire_bungee_residual {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    (Subtype.val ⁻¹' bungee f : Set (julia f hf.continuous)) ∈ residual _ :=
  (entire_escaping_meagre hf hn).union (entire_bounded_meagre hf hn)

end Escaping
