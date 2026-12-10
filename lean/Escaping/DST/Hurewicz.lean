/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.HurewiczTree
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Perfect

/-! # The local Hurewicz embedding and its exact preimage -/

@[expose] public section

namespace Escaping

open Set Metric Filter CantorScheme PiNat
open scoped Topology

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {J S U : Set X}

/-- Intersecting each disk with the closed set gives a total Cantor scheme. Its branch map
lies in every branch disk, and its preimage of the target is exactly the eventually-zero test. -/
theorem HurewiczDiskTree.exists_embedding (T : HurewiczDiskTree J S U) (hJ : IsClosed J) :
    ∃ f : CantorSeq → X, Topology.IsClosedEmbedding f ∧ range f ⊆ U ∩ J ∧
      f ⁻¹' S = C₂ ∧ ∀ x n, f x ∈ closedBall (T.center (res x n)) (T.radius (res x n)) := by
  let D (l : List Bool) := closedBall (T.center l) (T.radius l) ∩ J
  have hcenter (l) : T.center l ∈ D l :=
    ⟨mem_closedBall_self (T.radius_pos l).le, (T.center_mem l).1⟩
  have hanti : CantorScheme.Antitone D := by
    intro l b x hx
    exact ⟨ball_subset_closedBall (T.nested l b hx.1), hx.2⟩
  have hclosed := hanti.closureAntitone (fun _ => isClosed_closedBall.inter hJ)
  have hdisj : CantorScheme.Disjoint D := by
    rintro l (_ | _) (_ | _) h <;> try contradiction
    · exact (T.separated l).mono inter_subset_left inter_subset_left
    · exact (T.separated l).symm.mono inter_subset_left inter_subset_left
  have hdiam : VanishingDiam D := by
    intro x
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) by
        simpa using ENNReal.tendsto_ofReal hlim)
    · exact fun _ => bot_le
    · intro n
      apply ediam_le_of_forall_dist_le
      intro y hy z hz
      have hy' := mem_closedBall.mp hy.1
      have hz' := mem_closedBall.mp hz.1
      have h := T.small (res x n)
      rw [res_length] at h
      linarith [dist_triangle_right y z (T.center (res x n))]
  have hdom (x : CantorSeq) : x ∈ (inducedMap D).1 := by
    rw [hclosed.map_of_vanishingDiam hdiam fun l => ⟨_, hcenter l⟩]
    exact mem_univ _
  let f (x : CantorSeq) := (inducedMap D).2 ⟨x, hdom x⟩
  have hmem (x : CantorSeq) (n : ℕ) : f x ∈ D (res x n) := map_mem ⟨x, hdom x⟩ n
  have hcont : Continuous f := hdiam.map_continuous.comp (continuous_id.subtype_mk hdom)
  have hinj : Function.Injective f := fun x y h =>
    congrArg Subtype.val (hdisj.map_injective (a₁ := ⟨x, hdom x⟩) (a₂ := ⟨y, hdom y⟩) h)
  refine ⟨f, hcont.isClosedEmbedding hinj, ?_, ?_, fun x n => (hmem x n).1⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨T.root_subset (hmem x 0).1, (hmem x 0).2⟩
  ext x
  constructor
  · intro hx
    have ht : f x ∈ ⋃ n, T.approx n := by
      rw [T.approx_union]
      exact ⟨(hmem x 0).2, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    refine ⟨i, fun n hn => ?_⟩
    cases hb : x n with
    | false => rfl
    | true =>
      have hone := (hmem x (n + 1)).1
      rw [res_succ, hb] at hone
      exact False.elim (disjoint_left.mp (T.one_avoids (res x n)) hone
        (T.approx_mono (by simpa only [res_length] using hn) hi))
  · rintro ⟨N, hzero⟩
    have heq (m : ℕ) (hm : N ≤ m) : T.center (res x m) = T.center (res x N) := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih => rw [res_succ, hzero m hm, T.zero_center, ih]
    have hbranch : _root_.Antitone (fun n => D (res x n)) := antitone_nat_of_succ_le
      fun n => hanti (res x n) (x n)
    have hall (n : ℕ) : T.center (res x N) ∈ D (res x n) := by
      have hc := hcenter (res x (max n N))
      rw [heq _ (le_max_right n N)] at hc
      exact hbranch (le_max_left n N) hc
    have hequal : f x = T.center (res x N) := by
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨n, hn⟩ := hdiam.dist_lt ε hε x
      exact (hn _ (hmem x n) _ (hall n)).le
    change f x ∈ S
    rw [hequal]
    exact (T.center_mem (res x N)).2

/-- Appendix B, local Hurewicz embedding. The trace on a closed set of any complete metric
space suffices. In particular this applies to a perfect closed subset of the complex plane. -/
theorem hurewicz_embedding (hJ : IsClosed J)
    (hd : Dense ((↑) ⁻¹' S : Set J)) (hm : IsMeagre ((↑) ⁻¹' S : Set J))
    (hσ : Sigma₂ ((↑) ⁻¹' S : Set J)) (hU : IsOpen U) (hne : (U ∩ J).Nonempty) :
    ∃ f : CantorSeq → X, Topology.IsClosedEmbedding f ∧ range f ⊆ U ∩ J ∧ f ⁻¹' S = C₂ := by
  obtain ⟨T⟩ := exists_hurewiczDiskTree hJ hd hm hσ hU hne
  obtain ⟨f, hf, hr, hp, _⟩ := T.exists_embedding hJ
  exact ⟨f, hf, hr, hp⟩

/-- The codomain-restricted version of the local embedding for a perfect closed set. -/
theorem hurewicz_embedding_into_inter (hJ : Perfect J)
    (hd : Dense ((↑) ⁻¹' S : Set J)) (hm : IsMeagre ((↑) ⁻¹' S : Set J))
    (hσ : Sigma₂ ((↑) ⁻¹' S : Set J)) (hU : IsOpen U) (hne : (U ∩ J).Nonempty) :
    ∃ f : CantorSeq → ↥(U ∩ J), Topology.IsEmbedding f ∧
      (fun x => (f x : X)) ⁻¹' S = C₂ := by
  obtain ⟨f, hf, hr, hp⟩ := hurewicz_embedding hJ.closed hd hm hσ hU hne
  exact ⟨_, hf.isEmbedding.codRestrict (U ∩ J) (fun x => hr (mem_range_self x)), hp⟩

end Escaping
