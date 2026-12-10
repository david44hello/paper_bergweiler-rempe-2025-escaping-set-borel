/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Hierarchy
import Mathlib.Data.Nat.Pairing

/-! # Universal third-level Borel codes and their diagonal -/

@[expose] public section
noncomputable section
namespace Escaping
open Set TopologicalSpace
namespace Universal
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

def basis (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] : ℕ → Set X :=
  (TopologicalSpace.exists_seq_basis X).choose

theorem basis_spec (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    IsTopologicalBasis (range (basis X)) := (TopologicalSpace.exists_seq_basis X).choose_spec

def openSection (k j : ℕ) : Set (BaireSeq × X) :=
  ⋃ i : ℕ, {p | p.1 (Nat.pair k (Nat.pair j i)) ≠ 0} ∩ Prod.snd ⁻¹' basis X i

theorem openSection_open (k j : ℕ) : IsOpen (openSection (X := X) k j) := by
  apply isOpen_iUnion
  intro i
  apply IsOpen.inter
  · exact isOpen_ne_fun ((continuous_apply _).comp continuous_fst) continuous_const
  · exact ((basis_spec X).isOpen (mem_range_self _)).preimage continuous_snd

def third (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] : Set (BaireSeq × X) :=
  ⋃ k : ℕ, ⋂ j : ℕ, openSection k j

theorem third_sigma₃ : Sigma₃ (third X) :=
  ⟨_,fun k => IsGδ.iInter_of_isOpen (openSection_open k),rfl⟩

theorem code_exists {s : Set X} (hs : Sigma₃ s) : ∃ c : BaireSeq, ∀ x, x ∈ s ↔ (c,x) ∈ third X := by
  classical
  obtain ⟨G,hG,e⟩ := hs
  choose U hU eqU using fun k => (hG k).eq_iInter_nat
  let c : BaireSeq := fun n =>
    let a := Nat.unpair n
    let b := Nat.unpair a.2
    if basis X b.2 ⊆ U a.1 b.1 then 1 else 0
  refine ⟨c,fun x => ?_⟩
  have obs (k j : ℕ) : (c,x) ∈ openSection k j ↔ x ∈ U k j := by
    simp only [openSection,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_preimage,c,Nat.unpair_pair]
    constructor
    · rintro ⟨i,hi,hx⟩
      by_cases h : basis X i ⊆ U k j
      · exact h hx
      · simp [h] at hi
    · intro hx
      obtain ⟨t,⟨i,rfl⟩,hi,hsub⟩ := (basis_spec X).exists_subset_of_mem_open hx (hU k j)
      exact ⟨i,by simp [hsub],hi⟩
  rw [e]
  simp only [third,mem_iUnion,mem_iInter,obs,eqU]

end Universal

def diagonal₃ : Set BaireSeq := (fun x : BaireSeq => (x,x)) ⁻¹' (Universal.third BaireSeq)ᶜ

theorem diagonal₃_pi₃ : Pi₃ diagonal₃ :=
  Universal.third_sigma₃.compl_pi₃.preimage (continuous_id.prodMk continuous_id)

theorem diagonal₃_not_sigma₃ : ¬ Sigma₃ diagonal₃ := by
  intro h
  obtain ⟨c,hc⟩ := Universal.code_exists h
  have he : (c,c) ∉ Universal.third BaireSeq ↔ (c,c) ∈ Universal.third BaireSeq := hc c
  by_cases H : (c,c) ∈ Universal.third BaireSeq
  · exact (he.mpr H) H
  · exact H (he.mp H)

end Escaping
