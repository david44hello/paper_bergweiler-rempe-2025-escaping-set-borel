/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! # The maximal safe disks through a finite orbit segment -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Metric

variable (F : ℕ → ℂ → ℂ) (q : ℂ) (δ B : ℝ)

/-- Points in the initial disk that stay above the threshold through time (n). -/
def safeSet (n : ℕ) : Set ℂ :=
  ball q δ ∩ {z | ∀ t ≤ n, B < ‖F t z‖}

/-- Distance to the first obstruction, including the cap on the initial disk. -/
def safeRadius (n : ℕ) : ℝ := infDist q (safeSet F q δ B n)ᶜ

variable {F q δ B}

theorem safeSet_open_of_open (ho : ∀ t, IsOpen {z | B < ‖F t z‖}) (n : ℕ) :
    IsOpen (safeSet F q δ B n) := by
  have e : {z | ∀ t ≤ n, B < ‖F t z‖} = ⋂ t ∈ Finset.range (n+1), {z | B < ‖F t z‖} := by
    ext z
    simp
  exact isOpen_ball.inter (e ▸ isOpen_biInter_finset fun t _ ↦ ho t)

theorem safeSet_open (hc : ∀ t, Continuous (F t)) (n : ℕ) :
    IsOpen (safeSet F q δ B n) :=
  safeSet_open_of_open (fun t ↦ isOpen_lt continuous_const (hc t).norm) n

private theorem capPoint (q : ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∃ z : ℂ, dist z q = δ := NormedSpace.sphere_nonempty.mpr hd.le

private theorem outside_nonempty (hd : 0 < δ) (n : ℕ) : (safeSet F q δ B n)ᶜ.Nonempty := by
  obtain ⟨z, hz⟩ := capPoint q hd
  exact ⟨z, fun h ↦ (mem_ball.mp h.1).ne hz⟩

theorem safeRadius_pos_of_open (hd : 0 < δ)
    (hq : ∀ t, B < ‖F t q‖) (n : ℕ) (ho : IsOpen (safeSet F q δ B n)) :
    0 < safeRadius F q δ B n :=
  (ho.isClosed_compl.notMem_iff_infDist_pos (outside_nonempty hd n)).mp
    (fun h ↦ h ⟨mem_ball_self hd, fun t _ ↦ hq t⟩)

theorem safeRadius_pos (hc : ∀ t, Continuous (F t)) (hd : 0 < δ)
    (hq : ∀ t, B < ‖F t q‖) (n : ℕ) : 0 < safeRadius F q δ B n :=
  safeRadius_pos_of_open hd hq n (safeSet_open hc n)

theorem safeRadius_le_cap (hd : 0 < δ) (n : ℕ) : safeRadius F q δ B n ≤ δ := by
  obtain ⟨z, hz⟩ := capPoint q hd
  have h : z ∈ (safeSet F q δ B n)ᶜ := fun hs ↦ (mem_ball.mp hs.1).ne hz
  simpa [safeRadius, dist_comm q z, hz] using infDist_le_dist_of_mem (x := q) h

theorem ball_safeRadius_subset (n : ℕ) :
    ball q (safeRadius F q δ B n) ⊆ safeSet F q δ B n := ball_infDist_compl_subset

theorem safeRadius_antitone (hd : 0 < δ) : Antitone (safeRadius F q δ B) := by
  intro i j hij
  apply infDist_le_infDist_of_subset _ (outside_nonempty hd i)
  exact compl_subset_compl.mpr (fun _ h ↦ ⟨h.1, fun t ht ↦ h.2 t (ht.trans hij)⟩)

/-- This is exactly the supremum used in the dip lemma. Its open disk is safe
even when an orbit first touches the threshold on the boundary. -/
theorem safeRadius_eq_sSup (hd : 0 < δ)
    (hq : ∀ t, B < ‖F t q‖) (n : ℕ) (ho : IsOpen (safeSet F q δ B n)) :
    safeRadius F q δ B n = sSup {r : ℝ | 0 < r ∧ r ≤ δ ∧
      ∀ z ∈ ball q r, ∀ t ≤ n, B < ‖F t z‖} := by
  apply Eq.symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨safeRadius_pos_of_open hd hq n ho, safeRadius_le_cap hd n,
    fun z hz ↦ (ball_safeRadius_subset n hz).2⟩, ?_⟩
  rintro r ⟨_, hrδ, hr⟩
  obtain ⟨z, hz, he⟩ := ho.isClosed_compl.exists_infDist_eq_dist
    (outside_nonempty (F := F) (q := q) (B := B) hd n) q
  by_contra! h
  have hin : z ∈ ball q r := by rwa [mem_ball, dist_comm, ← he]
  exact hz ⟨ball_subset_ball hrδ hin, hr z hin⟩

/-- A strict decrease has an actual boundary witness at the new time. -/
theorem exists_drop_of_safeRadius_lt (hd : 0 < δ) {n : ℕ}
    (ho : IsOpen (safeSet F q δ B (n+1)))
    (hlt : safeRadius F q δ B (n+1) < safeRadius F q δ B n) :
    ∃ z ∈ ball q (safeRadius F q δ B n),
      dist z q = safeRadius F q δ B (n+1) ∧ ‖F (n+1) z‖ ≤ B := by
  obtain ⟨z, hz, he⟩ := ho.isClosed_compl.exists_infDist_eq_dist
    (outside_nonempty (F := F) (q := q) (B := B) hd _) q
  have he' : dist z q = safeRadius F q δ B (n+1) := (dist_comm ..).trans he.symm
  have hin : z ∈ ball q (safeRadius F q δ B n) := mem_ball.mpr (he' ▸ hlt)
  refine ⟨z, hin, he', le_of_not_gt fun h ↦ hz ?_⟩
  have hs := ball_safeRadius_subset n hin
  refine ⟨hs.1, fun t ht ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le ht with hlt' | rfl
  · exact hs.2 t (Nat.le_of_lt_succ hlt')
  · exact h

/-- Every disk contains a point at which some member enters the closed
threshold disk. At escaping centers of entire iterates this detects nonnormality. -/
def EveryDiskDrops (F : ℕ → ℂ → ℂ) (q : ℂ) (B : ℝ) : Prop :=
  ∀ r > (0:ℝ), ∃ z ∈ ball q r, ∃ n, ‖F n z‖ ≤ B

/-- If the initial disk is safe at time zero, the capped radius starts at the cap. -/
theorem safeRadius_zero_eq_cap (hd : 0 < δ) (hq : ∀ t, B < ‖F t q‖)
    (ho : IsOpen (safeSet F q δ B 0)) (hs : ∀ z ∈ ball q δ, B < ‖F 0 z‖) :
    safeRadius F q δ B 0 = δ := by
  apply le_antisymm (safeRadius_le_cap hd 0)
  rw [safeRadius_eq_sSup hd hq 0 ho]
  apply le_csSup
  · exact ⟨δ, fun _ h ↦ h.2.1⟩
  · exact ⟨hd, le_rfl, fun z hz t ht ↦ Nat.eq_zero_of_le_zero ht ▸ hs z hz⟩

/-- An open safe locus at time zero supplies the initial closed disk of the
frozen proof, even if the neighborhood W is given as a neighborhood filter. -/
theorem exists_initial_cap {W : Set ℂ} (hW : W ∈ nhds q)
    (h0 : IsOpen {z | B < ‖F 0 z‖}) (hq : B < ‖F 0 q‖) :
    ∃ δ > (0:ℝ), closedBall q δ ⊆ W ∧ ∀ z ∈ closedBall q δ, B < ‖F 0 z‖ := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hW (h0.mem_nhds hq))
  have inc := (closedBall_subset_ball (show r/2 < r by linarith)).trans hs
  exact ⟨r/2, by linarith, fun _ h ↦ (inc h).1, fun _ h ↦ (inc h).2⟩

/-- The actual nested radii tend to zero under the elementary disk test. -/
theorem safeRadius_tendsto_zero (hd : 0 < δ) (hj : EveryDiskDrops F q B) :
    Filter.Tendsto (safeRadius F q δ B) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z, hz, n, hn⟩ := hj ε hε
  have hbad : z ∈ (safeSet F q δ B n)ᶜ := fun h ↦ hn.not_gt (h.2 n le_rfl)
  have hlt : safeRadius F q δ B n < ε := (infDist_le_dist_of_mem hbad).trans_lt (mem_ball'.mp hz)
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  have hpos : 0 ≤ safeRadius F q δ B m := infDist_nonneg
  simpa [Real.dist_eq, abs_of_nonneg hpos] using (safeRadius_antitone hd hm).trans_lt hlt

end Escaping.Dip
