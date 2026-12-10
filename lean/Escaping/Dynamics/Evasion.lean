/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Complete
public import Escaping.Dynamics.Entire
import Mathlib.Data.Nat.Pairing

/-! # Simultaneous evasion of countably many Gδ tests along the forward orbit -/

@[expose] public section
namespace Escaping.Entire
open Filter Set

theorem escaping_iterate_iff (f : ℂ → ℂ) (z : ℂ) (j : ℕ) :
    f^[j] z ∈ escaping f ↔ z ∈ escaping f := by
  change Tendsto (fun n => ‖f^[n] (f^[j] z)‖) atTop atTop ↔ _
  simp only [← Function.iterate_add_apply]
  exact tendsto_add_atTop_iff_nat (f := fun n => ‖f^[n] z‖) (l := atTop) j

/-- A continuous reduction detects a point in the patch whose full forward
orbit avoids the specified countable union of Gδ subsets of the escaping set. -/
theorem orbit_evasion_of_reduction {f : ℂ → ℂ} (hf : Continuous f) {P : Set ℂ} {Φ : BaireSeq → ℂ}
    (hc : Continuous Φ) (patch : range Φ ⊆ P) (pre : Φ ⁻¹' escaping f = C₃)
    {B : Set ℂ} (hB : Sigma₃ B) (sub : B ⊆ escaping f) :
    ∃ z ∈ P, z ∈ escaping f ∧ ∀ n : ℕ, f^[n] z ∉ B := by
  classical
  obtain ⟨G,hG,h⟩ := hB
  let E := ⋃ n : ℕ, (f^[n]) ⁻¹' B
  have hE : Sigma₃ E := by
    refine ⟨fun i => (f^[i.unpair.1]) ⁻¹' G i.unpair.2,fun i =>
      (hG _).preimage (hf.iterate _),?_⟩
    ext x
    simp only [E,h,mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨n,i,hi⟩; exact ⟨Nat.pair n i,by simpa using hi⟩
    · rintro ⟨k,hk⟩; exact ⟨_,_,hk⟩
  by_contra! miss
  have e : Φ ⁻¹' E = C₃ := by
    rw [← pre]
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp (show Φ x ∈ E from hx)
      exact (escaping_iterate_iff f (Φ x) n).mp (sub hn)
    · intro hesc
      obtain ⟨n,hn⟩ := miss (Φ x) (patch (mem_range_self x)) hesc
      exact mem_iUnion.mpr ⟨n,hn⟩
  exact C₃_not_sigma₃ (e ▸ hE.preimage hc)

end Escaping.Entire
