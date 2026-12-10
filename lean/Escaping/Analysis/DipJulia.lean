/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipNormality
public import Escaping.Analysis.DipRadii
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # An elementary nonnormality test at an escaping center -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric
open scoped Topology OnePoint

variable {F : ℕ → ℂ → ℂ} {q : ℂ} {B : ℝ}

/-- Points approaching the escaping center with bounded images rule out
compact-open convergence of a sequence of sphere-valued maps on every disk. -/
theorem EveryDiskDrops.not_normalAt (hj : EveryDiskDrops F q B) (hc : ∀ n, Continuous (F n))
    (hq : ∀ n, B < ‖F n q‖) (he : Tendsto (fun n ↦ ‖F n q‖) atTop atTop) :
    ¬ SphericallyNormalAt F hc q := by
  rintro ⟨r, hr, hnormal⟩
  let K := closedBall q r
  let c : K := ⟨q, mem_closedBall_self hr.le⟩
  obtain ⟨a, _, ha, ha0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0:ℝ) < 1)
  have bad (j : ℕ) : ∃ z : K, ∃ n, j < n ∧ dist (z:ℂ) q < a j ∧ ‖F n z‖ ≤ B := by
    obtain ⟨z, hz, n, small⟩ := hj (min (safeRadius F q r B j) (a j))
      (lt_min (safeRadius_pos hc hr hq j) (ha j).1)
    have hs := ball_safeRadius_subset j (ball_subset_ball (min_le_left ..) hz)
    exact ⟨⟨z, ball_subset_closedBall hs.1⟩, n, lt_of_not_ge (fun hn ↦ small.not_gt (hs.2 n hn)),
      (mem_ball.mp hz).trans_le (min_le_right ..), small⟩
  choose z u hu hz hzB using bad
  obtain ⟨v, hv, g, hg⟩ := hnormal u
  have hu' : Tendsto u atTop atTop := tendsto_atTop_mono (fun j ↦ (hu j).le) tendsto_id
  have hcenter : Tendsto (fun j ↦ (F (u (v j)) q : OnePoint ℂ)) atTop (𝓝 ∞) := by
    change Tendsto (OnePoint.some ∘ (fun j ↦ F (u (v j)) q)) _ _
    rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.mp ((he.comp hu').comp hv.tendsto_atTop)
  have gc : g c = ∞ := tendsto_nhds_unique (hg.eval (tendsto_const_nhds (x := c))) hcenter
  have hzlim : Tendsto z atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hz j).le) ha0
  have hnear := hg.eval (hzlim.comp hv.tendsto_atTop)
  rw [gc] at hnear
  let S := OnePoint.some '' closedBall (0:ℂ) B
  have hS : IsClosed S := ((isCompact_closedBall ..).image OnePoint.continuous_coe).isClosed
  have him : (∞ : OnePoint ℂ) ∈ S := hS.mem_of_tendsto hnear
    (.of_forall fun j ↦ ⟨_, by simpa [mem_closedBall] using hzB (v j), rfl⟩)
  simp [S] at him

/-- For an entire family with an escaping center above a positive threshold,
this elementary disk test is equivalent to spherical nonnormality on every
neighborhood. For iterates the right side defines membership in the Julia set. -/
theorem everyDiskDrops_iff_not_normalAt (hf : ∀ n, Differentiable ℂ (F n)) (hB : 0 < B)
    (hq : ∀ n, B < ‖F n q‖) (he : Tendsto (fun n ↦ ‖F n q‖) atTop atTop) :
    EveryDiskDrops F q B ↔ ¬ SphericallyNormalAt F (fun n ↦ (hf n).continuous) q := by
  refine ⟨fun hj ↦ hj.not_normalAt _ hq he, fun hj ↦ ?_⟩
  intro r hr
  by_contra! h
  exact hj (normalAt_of_avoids_ball _ hr hB (fun n ↦ (hf n).differentiableOn)
    (fun n z hz ↦ h z hz n))

end Escaping.Dip
