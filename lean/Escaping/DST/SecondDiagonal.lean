/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Diagonal

/-! # Diagonal separation at the second Borel level -/

@[expose] public section
noncomputable section
namespace Escaping
open Set

def diagonal₂ : Set BaireSeq :=
  (fun x : BaireSeq => (x,x)) ⁻¹' (⋂ j : ℕ, Universal.openSection (X := BaireSeq) 0 j)ᶜ

theorem diagonal₂_sigma₂ : Sigma₂ diagonal₂ := by
  exact (sigma₂_compl_of_isGδ (IsGδ.iInter_of_isOpen (Universal.openSection_open 0))).preimage
    (continuous_id.prodMk continuous_id)

theorem diagonal₂_not_isGδ : ¬ IsGδ diagonal₂ := by
  classical
  intro h
  obtain ⟨U,hU,eq⟩ := h.eq_iInter_nat
  let B := Universal.basis BaireSeq
  let c : BaireSeq := fun n =>
    let a := (Nat.unpair n).2.unpair
    if B a.2 ⊆ U a.1 then 1 else 0
  have sectionEq (j) : (c,c) ∈ Universal.openSection 0 j ↔ c ∈ U j := by
    simp only [Universal.openSection,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_preimage,c,Nat.unpair_pair]
    constructor
    · rintro ⟨i,hi,hmem⟩
      by_cases sub : B i ⊆ U j
      · exact sub hmem
      · simp [sub] at hi
    · intro hx
      obtain ⟨t,⟨i,rfl⟩,hi,hsub⟩ := (Universal.basis_spec BaireSeq).exists_subset_of_mem_open hx (hU j)
      exact ⟨i,by simp [B,hsub],hi⟩
  have flip : c ∈ diagonal₂ ↔ c ∉ diagonal₂ := by
    conv_lhs => unfold diagonal₂
    change (¬ (c,c) ∈ ⋂ j : ℕ, Universal.openSection 0 j) ↔ _
    rw [eq]
    simp only [mem_iInter,sectionEq]
  by_cases h : c ∈ diagonal₂
  · exact flip.mp h h
  · exact h (flip.mpr h)

end Escaping
