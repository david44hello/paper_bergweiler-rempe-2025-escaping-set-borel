/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Entire
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # A bounded orbit from positive returns to a compact set -/

@[expose] public section
namespace Escaping.Entire
open Set Metric

/-- If positive iterates of an open subset of K cover K ∩ J, compactness bounds
the return times. Pulling back finite orbit segments gives one orbit in J with
all its iterates in a fixed disk. -/
theorem bounded_point_of_compact_returns {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f)
    {K J O : Set ℂ} (hK : IsCompact K) (hJ : IsClosed J) (hmeet : (K ∩ J).Nonempty)
    (back : ∀ (n : ℕ) (y : ℂ), f^[n] y ∈ J → y ∈ J) (hO : IsOpen O) (hOK : O ⊆ K)
    (returns : ∀ w ∈ K ∩ J, ∃ j : ℕ, 0 < j ∧ w ∈ f^[j] '' O) :
    ∃ x ∈ K ∩ J, x ∈ bounded f := by
  let S := K ∩ J
  have hS : IsCompact S := hK.inter_right hJ
  have op (j : ℕ) : IsOpenMap (f^[j]) := by
    induction j with
    | zero => intro s hs; simpa using hs
    | succ j ih => exact ih.comp ho
  let V (N : ℕ) := ⋃ j ∈ Ioc 0 N, f^[j] '' O
  have hV (N : ℕ) : IsOpen (V N) := isOpen_iUnion fun j => isOpen_iUnion fun _ => op j _ hO
  have hmono : Monotone V := by
    intro N N' hNN w hw
    obtain ⟨j, ⟨hj,hjN⟩, hit⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨j, ⟨hj,hjN.trans hNN⟩, hit⟩
  have cover : S ⊆ ⋃ N, V N := by
    intro w hw
    obtain ⟨j,hj,hit⟩ := returns _ hw
    exact mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨j, ⟨hj, le_rfl⟩, hit⟩⟩
  obtain ⟨N, hN⟩ := hS.elim_directed_cover V hV cover hmono.directed_le
  have ret (w : ℂ) (hw : w ∈ S) :
      ∃ y ∈ S, ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ f^[j] y = w := by
    obtain ⟨j, ⟨hj,hjN⟩, y, hy, e⟩ := mem_iUnion₂.mp (hN hw)
    exact ⟨y, ⟨hOK hy, back j y (e ▸ hw.2)⟩, j, hj, hjN, e⟩
  let C := ⋃ j ∈ Iic N, f^[j] '' S
  have hC : IsCompact C := (finite_Iic N).isCompact_biUnion fun j _ => hS.image (hf.iterate j)
  obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨M, hM⟩ := exists_nat_ge B
  have seg {y : ℂ} (hy : y ∈ S) (j : ℕ) (hj : j ≤ N) : ‖f^[j] y‖ ≤ (M:ℝ) := by
    have hc : f^[j] y ∈ C := mem_iUnion₂.mpr ⟨j,hj,y,hy,rfl⟩
    exact (show ‖f^[j] y‖ ≤ B by simpa [mem_closedBall] using hB hc).trans hM
  let E (n : ℕ) := S ∩ ⋂ j ∈ Iic n, {x : ℂ | ‖f^[j] x‖ ≤ (M:ℝ)}
  have memE {x : ℂ} {n : ℕ} : x ∈ E n ↔ x ∈ S ∧ ∀ j ≤ n, ‖f^[j] x‖ ≤ (M:ℝ) := by simp [E]
  have cl (n : ℕ) : IsClosed (E n) := hS.isClosed.inter
    (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (hf.iterate j).norm continuous_const)
  have ne (n : ℕ) : (E n).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := hmeet
      exact ⟨x, memE.mpr ⟨hx, fun j hj => seg hx j (hj.trans (Nat.zero_le _))⟩⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨hwS, hwseg⟩ := memE.mp hw
      obtain ⟨y,hy,j,hj,hjN,land⟩ := ret w hwS
      refine ⟨y, memE.mpr ⟨hy, fun t ht => ?_⟩⟩
      rcases le_or_gt t j with h | h
      · exact seg hy t (h.trans hjN)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
        rw [hk, Nat.add_comm j k, Function.iterate_add_apply, land]
        exact hwseg k (by omega)
  have dec (n : ℕ) : E (n+1) ⊆ E n := fun x hx =>
    memE.mpr ⟨(memE.mp hx).1, fun j hj => (memE.mp hx).2 j (hj.trans (Nat.le_succ n))⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    E dec ne (hS.of_isClosed_subset (cl 0) inter_subset_left) cl
  exact ⟨x, (memE.mp (mem_iInter.mp hx 0)).1, M,
    fun n => (memE.mp (mem_iInter.mp hx n)).2 n le_rfl⟩

end Escaping.Entire
