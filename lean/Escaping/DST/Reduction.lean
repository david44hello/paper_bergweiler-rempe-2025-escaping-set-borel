/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Disjointed
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Clopen

/-! # Universal continuous reductions to the canonical sequence tests

Partition each open complement of an initial finite union of closed sets into countably
many clopen pieces. A binary coordinate records membership in one such piece. For the
third level, interleave these binary tests and output the row number at each positive test.
-/

@[expose] public section

namespace Escaping
open Set Filter TopologicalSpace

/-- Basic finite-coordinate boxes in Baire space are clopen. -/
instance baireSeq_zeroDimensionalSpace : ZeroDimensionalSpace BaireSeq := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis _ (isTopologicalBasis_pi
    fun _ : ℕ => isTopologicalBasis_opens (α := ℕ))
  rintro _ ⟨U, F, _, rfl⟩
  exact ⟨isClosed_set_pi fun _ _ => isClosed_discrete _,
    isOpen_set_pi F.finite_toSet fun _ _ => isOpen_discrete _⟩

/-- Eventually-zero binary sequences form a countable union of closed tails. -/
theorem sigma₂_C₂ : Sigma₂ C₂ := by
  refine ⟨fun N => (Ici N).pi (fun _ => {false}), fun _ =>
    isClosed_set_pi fun _ _ => isClosed_singleton, ?_⟩
  ext x
  simp [C₂, Set.mem_pi]

/-- Divergence to infinity is a countable intersection of countable unions of closed tails. -/
theorem pi₃_C₃ : Pi₃ C₃ := by
  let tail (M N : ℕ) : Set BaireSeq := (Ici N).pi fun _ => Ici M
  refine ⟨fun M => ⋃ N, tail M N, fun M => ⟨tail M, fun _ =>
    isClosed_set_pi fun _ _ => isClosed_discrete _, rfl⟩, ?_⟩
  ext x
  simp [C₃, tendsto_atTop, eventually_atTop, tail, Set.mem_pi]

private theorem mem_C₂_iff_finite (a : CantorSeq) :
    a ∈ C₂ ↔ {n | a n = true}.Finite := by
  change (∃ N, ∀ n ≥ N, a n = false) ↔ _
  rw [← eventually_atTop, ← Nat.cofinite_eq_atTop, eventually_cofinite]
  simp

variable {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X] [SecondCountableTopology X]

/-- Assign each point of an open set to the first clopen piece containing it. -/
private theorem partition_open {u : Set X} (hu : IsOpen u) :
    ∃ V : ℕ → Set X, (∀ m, IsClopen (V m)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ u = ⋃ m, V m := by
  obtain ⟨s, hs, hc, he⟩ := isTopologicalBasis_isClopen.exists_countable_biUnion_of_isOpen hu
  obtain ⟨B, hB⟩ := (hc.insert (∅ : Set X)).exists_eq_range (insert_nonempty _ _)
  have hcl (i : ℕ) : IsClopen (B i) := by
    have hi : B i ∈ insert (∅ : Set X) s := hB ▸ mem_range_self i
    rcases mem_insert_iff.mp hi with hi | hi
    · rw [hi]
      exact isClopen_empty
    · exact hs hi
  refine ⟨disjointed B, fun i => ?_, disjoint_disjointed B, ?_⟩
  · rw [disjointed_eq_inter_compl]
    exact (hcl i).inter ((finite_lt_nat i).isClopen_biInter fun j _ => (hcl j).compl)
  · rw [iUnion_disjointed, ← sUnion_range, ← hB, sUnion_insert, empty_union, sUnion_eq_biUnion]
    exact he

/-- Every Fσ set in a second-countable zero-dimensional space reduces continuously to C₂. -/
theorem reduces_C₂_of_sigma₂ {s : Set X} (hs : Sigma₂ s) : Reduces s C₂ := by
  classical
  obtain ⟨F, hF, rfl⟩ := hs
  let U (j : ℕ) := (⋃ i ∈ Iic j, F i)ᶜ
  have hU (j : ℕ) : IsOpen (U j) :=
    ((finite_Iic j).isClosed_biUnion fun i _ => hF i).isOpen_compl
  choose V hcl hd hcover using fun j => partition_open (hU j)
  let f (x : X) (n : ℕ) := (V n.unpair.1 n.unpair.2).boolIndicator x
  refine ⟨f, continuous_pi fun n => (continuous_boolIndicator_iff_isClopen _).2 (hcl _ _), ?_⟩
  ext x
  change f x ∈ C₂ ↔ x ∈ ⋃ i, F i
  constructor
  · rintro ⟨N, hN⟩
    by_contra hout
    have hx : x ∈ U N := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h
      exact hout (mem_iUnion.mpr ⟨i, hi⟩)
    rw [hcover N] at hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    have hfalse := hN (N.pair m) (Nat.left_le_pair N m)
    simp only [f, Nat.unpair_pair] at hfalse
    exact ((V N m).notMem_iff_boolIndicator x).2 hfalse hm
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hrow (i : ℕ) : {m | x ∈ V i m}.Subsingleton := by
      intro a ha b hb
      by_contra hab
      exact Set.disjoint_left.mp (hd i hab) ha hb
    apply (mem_C₂_iff_finite _).2
    apply ((finite_lt_nat j).biUnion (fun i _ => (hrow i).finite.image (Nat.pair i))).subset
    intro n hn
    have hm := ((V n.unpair.1 n.unpair.2).mem_iff_boolIndicator x).2 hn
    have hi : n.unpair.1 < j := by
      by_contra! h
      have hu : x ∈ U n.unpair.1 := hcover _ ▸ mem_iUnion.mpr ⟨_, hm⟩
      exact hu (mem_iUnion₂.mpr ⟨j, h, hj⟩)
    exact mem_iUnion₂.mpr ⟨_, hi, _, hm, Nat.pair_unpair n⟩

/-- Every Fσδ set in a second-countable zero-dimensional space reduces continuously to C₃. -/
theorem reduces_C₃_of_pi₃ {s : Set X} (hs : Pi₃ s) : Reduces s C₃ := by
  classical
  obtain ⟨S, hS, rfl⟩ := hs
  choose row hcont hpre using fun k => reduces_C₂_of_sigma₂ (hS k)
  let code (x : X) (n : ℕ) := if row n.unpair.1 x n.unpair.2 then n.unpair.1 else n
  have hcode (n : ℕ) : Continuous (fun x => code x n) := by
    let read (b : Bool) := if b then n.unpair.1 else n
    exact (continuous_of_discreteTopology (f := read)).comp
      ((continuous_apply n.unpair.2).comp (hcont n.unpair.1))
  refine ⟨code, continuous_pi hcode, ?_⟩
  ext x
  change Tendsto (code x) atTop atTop ↔ x ∈ ⋂ k, S k
  constructor
  · intro hx
    apply mem_iInter.mpr
    intro k
    rw [← hpre k]
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hx) (k + 1))
    refine ⟨N, fun m hm => ?_⟩
    have h := hN (k.pair m) (hm.trans (Nat.right_le_pair k m))
    cases hb : row k x m <;> simp_all [code]
  · intro hx
    have hf (k : ℕ) : {m | row k x m = true}.Finite := by
      apply (mem_C₂_iff_finite _).1
      change x ∈ row k ⁻¹' C₂
      rw [hpre k]
      exact mem_iInter.mp hx k
    rw [← Nat.cofinite_eq_atTop]
    apply Tendsto.cofinite_of_finite_preimage_singleton
    intro k
    apply (((hf k).image (Nat.pair k)).union (finite_singleton k)).subset
    intro n hn
    change code x n = k at hn
    by_cases hb : row n.unpair.1 x n.unpair.2 = true
    · have hk : n.unpair.1 = k := by simpa [code, hb] using hn
      rw [← hk]
      exact Or.inl ⟨_, hb, Nat.pair_unpair n⟩
    · exact Or.inr (by simpa [code, hb] using hn)

end Escaping
