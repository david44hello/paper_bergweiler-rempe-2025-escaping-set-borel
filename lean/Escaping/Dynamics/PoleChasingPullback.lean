/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Orbits

/-! # Nested compact pullbacks with prepoles as finite endpoints -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Filter Orbit
open scoped Topology OnePoint

variable {f : ℂ → Sphere}

private theorem prepole_before {z w : ℂ} (he : f z = (w : Sphere)) (hw : w ∉ live f) :
    z ∉ live f := by
  intro hz
  apply hw
  intro j
  have h := hz (j + 1)
  simpa only [atTime, Function.iterate_succ_apply, show step f (z : Sphere) = f z from rfl, he]
    using h

private def survivors (f : ℂ → Sphere) (K : ℕ → Set ℂ) (i : ℕ) : ℕ → Set ℂ
  | 0 => K i ∩ closure ((live f)ᶜ)
  | m + 1 => (K i ∩ closure ((live f)ᶜ)) ∩ f ⁻¹' (OnePoint.some '' survivors f K (i + 1) m)

/-- A compact chain whose members contain prepoles and cover their successors carries a
finite-valued infinite orbit. Every iterate of the resulting point belongs to the closure
of the prepoles. The absorbing extension is only iterated along finite values. -/
theorem compact_prepole_pullback (hf : Continuous f) (K : ℕ → Set ℂ)
    (hc : ∀ i, IsCompact (K i)) (hend : ∀ i, ∃ w ∈ K i, w ∉ live f)
    (hcover : ∀ i w, w ∈ K (i + 1) → ∃ z ∈ K i, f z = (w : Sphere)) :
    ∃ z : ℂ, ∃ a : ℕ → ℂ, (∀ i, atTime f i z = (a i : Sphere)) ∧
      ∀ i, a i ∈ K i ∩ closure ((live f)ᶜ) := by
  let E := survivors f K
  have sub (i m : ℕ) : E i m ⊆ K i ∩ closure ((live f)ᶜ) := by
    cases m with
    | zero => exact Subset.rfl
    | succ m => exact inter_subset_left
  have comp (i m : ℕ) : IsCompact (E i m) := by
    induction m generalizing i with
    | zero => exact (hc i).inter_right isClosed_closure
    | succ m ih =>
      exact ((hc i).inter_right isClosed_closure).inter_right
        (((ih (i + 1)).image OnePoint.continuous_coe).isClosed.preimage hf)
  have liftEnd (i m : ℕ) (w : ℂ) (hw : w ∈ K (i + m)) (hp : w ∉ live f) :
      ∃ z ∈ E i m, z ∉ live f := by
    induction m generalizing i with
    | zero => exact ⟨w, ⟨hw, subset_closure hp⟩, hp⟩
    | succ m ih =>
      have hw' : w ∈ K ((i + 1) + m) := by
        rwa [show (i + 1) + m = i + (m + 1) by omega]
      obtain ⟨v, hv, hvp⟩ := ih (i + 1) hw'
      obtain ⟨z, hz, he⟩ := hcover i v (sub _ _ hv).1
      have hzp := prepole_before he hvp
      exact ⟨z, ⟨⟨hz, subset_closure hzp⟩, v, hv, he.symm⟩, hzp⟩
  have nonempty (m : ℕ) : (E 0 m).Nonempty := by
    obtain ⟨w, hw, hp⟩ := hend (0 + m)
    obtain ⟨z, hz, _⟩ := liftEnd 0 m w hw hp
    exact ⟨z, hz⟩
  have dec (i m : ℕ) : E i (m + 1) ⊆ E i m := by
    induction m generalizing i with
    | zero => exact inter_subset_left
    | succ m ih => exact inter_subset_inter_right _ (preimage_mono (image_mono (ih (i + 1))))
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (E 0) (dec 0) nonempty (comp 0 0) (fun m => (comp 0 m).isClosed)
  have orbit (i : ℕ) : ∃ w : ℂ, atTime f i z = w ∧ ∀ m, w ∈ E i m := by
    induction i with
    | zero => exact ⟨z, rfl, mem_iInter.mp hz⟩
    | succ i ih =>
      obtain ⟨v, hv, hall⟩ := ih
      obtain ⟨w, _, he⟩ := (hall 1).2
      refine ⟨w, ?_, ?_⟩
      · change (step f)^[i + 1] (z : Sphere) = _
        rw [Function.iterate_succ_apply']
        change step f (atTime f i z) = _
        rw [hv]
        exact he.symm
      · intro m
        obtain ⟨u, hu, heu⟩ := (hall (m + 1)).2
        exact OnePoint.coe_injective (heu.trans he.symm) ▸ hu
  choose a ha hall using orbit
  exact ⟨z, a, ha, fun i => hall i 0⟩

end Escaping.PoleChasing
