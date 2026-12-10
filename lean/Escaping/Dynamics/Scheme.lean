/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.CantorScheme

/-! # Embedding Baire space by disjoint open sets of shrinking diameter -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology PiNat

variable {X A : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace A] [DiscreteTopology A]

/-- The open sets at any finite level read off the initial word of the
branch from its image. This works for infinitely many siblings as well. -/
theorem embedding_of_open_scheme (V : List A → Set X)
    (nest : CantorScheme.ClosureAntitone V) (sep : CantorScheme.Disjoint V)
    (small : CantorScheme.VanishingDiam V) (op : ∀ l, IsOpen (V l))
    (ne : ∀ l, (V l).Nonempty) :
    ∃ f : (ℕ → A) → X, IsEmbedding f ∧ ∀ x n, f x ∈ V (res x n) := by
  classical
  let D := CantorScheme.inducedMap V
  have allD : D.1 = univ := nest.map_of_vanishingDiam small ne
  let lift (x : ℕ → A) : D.1 := ⟨x,allD.symm ▸ mem_univ x⟩
  let f (x : ℕ → A) := D.2 (lift x)
  have mem (x) (n : ℕ) : f x ∈ V (res x n) := CantorScheme.map_mem (lift x) n
  have cont : Continuous f := small.map_continuous.comp (continuous_id.subtype_mk _)
  have mono (x : ℕ → A) : Antitone (fun n => V (res x n)) :=
    antitone_nat_of_succ_le fun n => nest.antitone (res x n) (x n)
  have readback (x y : ℕ → A) (n : ℕ) (hy : f y ∈ V (res x n)) : res y n = res x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prev := ih (mono x (Nat.le_succ n) hy)
      rw [res_succ,res_succ,prev,List.cons.injEq]
      refine ⟨?_,rfl⟩
      by_contra d
      have m := mem y (n+1)
      rw [res_succ,prev] at m
      exact Set.disjoint_left.mp (sep (res x n) d) m hy
  refine ⟨f,⟨isInducing_iff_nhds.mpr ?_, fun x y he =>
      congrArg Subtype.val (sep.map_injective (show D.2 (lift x)=D.2 (lift y) from he))⟩,mem⟩
  intro x
  refine le_antisymm (Filter.tendsto_iff_comap.mp cont.continuousAt) ?_
  intro U hU
  obtain ⟨C,⟨y,n,rfl⟩,hx,hsub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => A)).mem_nhds_iff.mp hU
  refine Filter.mem_comap.mpr ⟨V (res x n),(op _).mem_nhds (mem x n),?_⟩
  intro z hz
  apply hsub
  rw [cylinder_eq_res] at hx ⊢
  exact (readback x z n hz).trans hx

end Escaping
