/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Defs
public import Mathlib.Order.SetAccumulate
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! # The disk construction in the local Hurewicz embedding theorem -/

@[expose] public section

namespace Escaping

open Set Metric

variable {X : Type*} [MetricSpace X]

/-- The disks are in the ambient metric space. The most recent bit is at the head of the list.
The closed approximants exhaust the trace of the target on the closed set. -/
structure HurewiczDiskTree (J S U : Set X) where
  approx : ℕ → Set X
  approx_closed : ∀ n, IsClosed (approx n)
  approx_mono : Monotone approx
  approx_union : (⋃ n, approx n) = J ∩ S
  center : List Bool → X
  radius : List Bool → ℝ
  center_mem : ∀ l, center l ∈ J ∩ S
  radius_pos : ∀ l, 0 < radius l
  small : ∀ l, 2 * radius l < (1 / 2 : ℝ) ^ l.length
  root_subset : closedBall (center []) (radius []) ⊆ U
  nested : ∀ l b, closedBall (center (b :: l)) (radius (b :: l)) ⊆ ball (center l) (radius l)
  separated : ∀ l, Disjoint (closedBall (center (false :: l)) (radius (false :: l)))
    (closedBall (center (true :: l)) (radius (true :: l)))
  zero_center : ∀ l, center (false :: l) = center l
  one_avoids : ∀ l, Disjoint (closedBall (center (true :: l)) (radius (true :: l)))
    (approx l.length)

private structure Disk (J S : Set X) (n : ℕ) where
  center : J
  mem_target : (center : X) ∈ S
  radius : ℝ
  pos : 0 < radius
  small : 2 * radius < (1 / 2 : ℝ) ^ n

private abbrev Disk.openBall {J S : Set X} {n : ℕ} (d : Disk J S n) :=
  ball (d.center : X) d.radius

private abbrev Disk.closedDisk {J S : Set X} {n : ℕ} (d : Disk J S n) :=
  closedBall (d.center : X) d.radius

private theorem smallDisk {J S V : Set X} (n : ℕ) (w : J) (hw : (w : X) ∈ S)
    (hV : IsOpen V) (hwV : (w : X) ∈ V) :
    ∃ d : Disk J S n, d.center = w ∧ d.closedDisk ⊆ V := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hwV)
  let δ := (1 / 2 : ℝ) ^ n
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨⟨w, hw, min r (δ / 4), lt_min hr (by positivity), ?_⟩, rfl, ?_⟩
  · change 2 * min r (δ / 4) < δ
    linarith [min_le_right r (δ / 4)]
  · exact (closedBall_subset_closedBall (min_le_left _ _)).trans hsub

private theorem splitDisk {J S E : Set X} {n : ℕ} (d : Disk J S n)
    (hd : Dense ((↑) ⁻¹' S : Set J)) (hc : Dense (((↑) ⁻¹' S : Set J)ᶜ))
    (hE : IsClosed E) (hES : E ⊆ S) :
    ∃ child : Bool → Disk J S (n + 1),
      (∀ b, (child b).closedDisk ⊆ d.openBall) ∧
      Disjoint (child false).closedDisk (child true).closedDisk ∧
      (child false).center = d.center ∧ Disjoint (child true).closedDisk E := by
  let V := d.openBall \ (E ∪ {(d.center : X)})
  have hV : IsOpen V := isOpen_ball.sdiff (hE.union isClosed_singleton)
  have hparent : (d.center : X) ∈ d.openBall := mem_ball_self d.pos
  obtain ⟨z, hz, hzB⟩ := hc.exists_mem_open (isOpen_ball.preimage continuous_subtype_val)
    ⟨d.center, hparent⟩
  have hzV : (z : X) ∈ V := by
    refine ⟨hzB, ?_⟩
    rintro (he | he)
    · exact hz (hES he)
    · exact hz (show (z : X) ∈ S from (mem_singleton_iff.mp he) ▸ d.mem_target)
  obtain ⟨w, hw, hwV⟩ := hd.exists_mem_open (hV.preimage continuous_subtype_val) ⟨z, hzV⟩
  obtain ⟨one, _, hOne⟩ := smallDisk (J := J) (S := S) (n + 1) w hw hV hwV
  have hcenter : (d.center : X) ∉ one.closedDisk :=
    fun h => (hOne h).2 (Or.inr (mem_singleton _))
  obtain ⟨zero, heq, hZero⟩ := smallDisk (J := J) (S := S) (n + 1) d.center d.mem_target
    (isOpen_ball.sdiff isClosed_closedBall) (show (d.center : X) ∈ d.openBall \ one.closedDisk
      from ⟨hparent, hcenter⟩)
  refine ⟨(fun b => if b then one else zero), ?_, ?_, heq, ?_⟩
  · rintro (_ | _) x hx
    · exact (hZero hx).1
    · exact (hOne hx).1
  · exact disjoint_left.mpr fun _ hx => (hZero hx).2
  · exact disjoint_left.mpr fun _ hx he => (hOne hx).2 (Or.inl he)

/-- Construct the binary disk tree locally from density, relative meagerness and a relative
closed exhaustion. Completeness gives the density of the complement by the Baire theorem. -/
theorem exists_hurewiczDiskTree [CompleteSpace X] {J S U : Set X} (hJ : IsClosed J)
    (hd : Dense ((↑) ⁻¹' S : Set J)) (hm : IsMeagre ((↑) ⁻¹' S : Set J))
    (hσ : Sigma₂ ((↑) ⁻¹' S : Set J)) (hU : IsOpen U) (hne : (U ∩ J).Nonempty) :
    Nonempty (HurewiczDiskTree J S U) := by
  classical
  let : IsClosed J := hJ
  have hc : Dense (((↑) ⁻¹' S : Set J)ᶜ) := dense_of_mem_residual hm
  obtain ⟨F, hF, hcover⟩ := hσ
  let E : ℕ → Set X := accumulate (fun n => Subtype.val '' F n)
  have hE : ∀ n, IsClosed (E n) := by
    intro n
    induction n with
    | zero => simpa [E] using hJ.isClosedMap_subtype_val (F 0) (hF 0)
    | succ n ih =>
      simpa only [E, accumulate_succ] using
        ih.union (hJ.isClosedMap_subtype_val (F (n + 1)) (hF _))
  have hcoverE : (⋃ n, E n) = J ∩ S := by
    simp only [E, iUnion_accumulate, ← image_iUnion, ← hcover]
    ext x
    exact ⟨fun ⟨w, hw, he⟩ => he ▸ ⟨w.property, hw⟩,
      fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  have hES (n : ℕ) : E n ⊆ S := (subset_iUnion E n).trans (hcoverE ▸ inter_subset_right)
  obtain ⟨z, hzU, hzJ⟩ := hne
  obtain ⟨w, hw, hwU⟩ := hd.exists_mem_open (hU.preimage continuous_subtype_val) ⟨⟨z, hzJ⟩, hzU⟩
  obtain ⟨root, _, hroot⟩ := smallDisk (J := J) (S := S) 0 w hw hU hwU
  choose child hchild using fun (n : ℕ) (d : Disk J S n) => splitDisk d hd hc (hE n) (hES n)
  let node : (l : List Bool) → Disk J S l.length :=
    List.rec (motive := fun l : List Bool => Disk J S l.length) root
      (fun b l parent => child l.length parent b)
  exact ⟨{
    approx := E
    approx_closed := hE
    approx_mono := monotone_accumulate
    approx_union := hcoverE
    center := fun l => (node l).center
    radius := fun l => (node l).radius
    center_mem := fun l => ⟨(node l).center.property, (node l).mem_target⟩
    radius_pos := fun l => (node l).pos
    small := fun l => (node l).small
    root_subset := hroot
    nested := fun l => (hchild l.length (node l)).1
    separated := fun l => (hchild l.length (node l)).2.1
    zero_center := fun l => congrArg Subtype.val (hchild l.length (node l)).2.2.1
    one_avoids := fun l => (hchild l.length (node l)).2.2.2 }⟩

end Escaping
