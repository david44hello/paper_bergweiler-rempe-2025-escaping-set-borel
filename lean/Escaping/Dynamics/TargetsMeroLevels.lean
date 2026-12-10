/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.TargetsAnalytic
public import Escaping.Dynamics.TargetsBoundary
public import Escaping.Dynamics.FatouHarnack
public import Escaping.Analysis.DipRadii

/-! # Safe-exterior Harnack comparison and boundary extraction at a finite-pole fast level -/

@[expose] public section
noncomputable section
namespace Escaping.Targets
open Set Filter Metric
open scoped Topology

/-- The whole orbit stays outside the inner boundary, with eventual logarithmic comparison
to the next level. This guard is needed for backward propagation in the presence of poles. -/
private def safeComparable (g : ℂ → ℂ) (c : ℝ) (r : ℕ → ℝ) : Set ℂ :=
  {x | (∀ n, c < ‖g^[n] x‖) ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, Real.log (r (n+1)) ≤ C*Real.log ‖g^[n] x‖}

private theorem safeComparable_subset {g : ℂ → ℂ} {P c : ℝ} {r : ℕ → ℝ}
    (hf : DifferentiableOn ℂ g {z | P < ‖z‖}) (hg : MaximumModulusGrowth g P)
    (hc : 1 < c) (hP : P < c) (hr : ∀ n, c < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum g (r n))
    (inner : ∀ n, circleMaximum g c ≤ r (n+1)) :
    safeComparable g c r ⊆ {x | ∀ n, r n ≤ ‖g^[n] x‖} := by
  rintro x ⟨hs, C, hC, hlog⟩ k
  obtain ⟨d, _, hd⟩ := hg.powers (C+1)
  have high : ∀ᶠ n in atTop, r n < ‖g^[n] x‖ := by
    filter_upwards [hlog, ht.eventually_ge_atTop d] with n hl hn
    have hpos := (zero_lt_one.trans hc).trans (hr n)
    have H := Real.log_le_log (Real.rpow_pos_of_pos hpos _) (hd _ hn)
    rw [Real.log_rpow hpos, ← step] at H
    apply (Real.log_lt_log_iff hpos ((zero_lt_one.trans hc).trans (hs n))).mp
    apply (mul_lt_mul_iff_right₀ hC).mp
    nlinarith [Real.log_pos (hc.trans (hr n))]
  by_contra! small
  have bounded (n : ℕ) (hn : k ≤ n) : ‖g^[n] x‖ ≤ r n := by
    induction n, hn using Nat.le_induction with
    | base => exact small.le
    | succ n _ ih =>
      rw [Function.iterate_succ_apply', step]
      rcases lt_or_eq_of_le ih with h | h
      · exact norm_le_circleMaximum_annulus hf (zero_lt_one.trans hc) hP (step n ▸ inner n) (hs n) h
      · have pos := (zero_lt_one.trans hc).trans (hr n)
        exact (isGreatest_circleMaximum pos.le (continuousOn_growthSphere hf (hP.trans (hr n)))).2
          ⟨_, by simpa [mem_sphere] using h, rfl⟩
  obtain ⟨n, hkn, hhi⟩ := ((eventually_ge_atTop k).and high).exists
  exact hhi.not_ge (bounded n hkn)

private theorem analyticAt_safe_iterate {g : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ g {z | P < ‖z‖}) {x : ℂ} (hs : ∀ n : ℕ, P < ‖g^[n] x‖) :
    ∀ n : ℕ, AnalyticAt ℂ (g^[n]) x := by
  intro n
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact ((hf.analyticOnNhd (isOpen_lt continuous_const continuous_norm)) _ (hs n)).comp ih

private theorem interior_safeComparable {g : ℂ → ℂ} {P c : ℝ} {r : ℕ → ℝ} {q : ℂ}
    (hf : DifferentiableOn ℂ g {z | P < ‖z‖}) (hc : 1 < c) (hP : P < c)
    (hq : q ∈ closure (safeComparable g c r))
    (safe : ¬ Dip.EveryDiskDrops (fun n => g^[n]) q c) : q ∈ interior (safeComparable g c r) := by
  obtain ⟨δ, hδ, hsafe⟩ : ∃ δ > (0:ℝ), ∀ x ∈ ball q δ, ∀ n : ℕ, c < ‖g^[n] x‖ := by
    by_contra! h
    exact safe h
  let s := δ/2
  have hs : 0 < s := half_pos hδ
  have hsub : closedBall q s ⊆ ball q δ := closedBall_subset_ball (by dsimp [s]; linarith)
  obtain ⟨y, ⟨_, C, hC, hy⟩, hqy⟩ := Metric.mem_closure_iff.mp hq (s/2) (half_pos hs)
  have hyb : y ∈ ball q (s/2) := by simpa [mem_ball, dist_comm] using hqy
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds q (half_pos hs))
  intro w hw
  have hwδ : w ∈ ball q δ := ball_subset_ball (by dsimp [s]; linarith : s/2 ≤ δ) hw
  refine ⟨hsafe _ hwδ, 9*C, by positivity, ?_⟩
  filter_upwards [hy] with n hn
  have cmp (v : ℂ) (hv : v ∈ ball q (s/2)) :=
    harmonic_halfDisk_comparison (h := fun x => Real.log ‖g^[n] x‖) hs
      (fun x hx => (analyticAt_safe_iterate hf (fun k => hP.trans (hsafe _ (hsub hx) k)) n).harmonicAt_log_norm
        (norm_pos_iff.mp ((zero_lt_one.trans hc).trans (hsafe _ (hsub hx) n))))
      (fun x hx => (Real.log_pos (hc.trans (hsafe _ (hsub (sphere_subset_closedBall hx)) n))).le) hv
  have log_le : Real.log ‖g^[n] y‖ ≤ 9 * Real.log ‖g^[n] w‖ := by
    linarith [(cmp y hyb).2, (cmp w hw).1]
  exact hn.trans (by linarith only [mul_le_mul_of_nonneg_left log_le hC.le])

/-- In a connected region, a safe orbit at the next level forces the lower level on the
whole region if every lower-level point has a neighborhood uniformly beyond the pole disk. -/
theorem safe_component_level {g : ℂ → ℂ} {P c : ℝ} {r : ℕ → ℝ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ g {z | P < ‖z‖}) (hg : MaximumModulusGrowth g P)
    (hc : 1 < c) (hP : P < c) (hr : ∀ n, c < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum g (r n))
    (inner : ∀ n, circleMaximum g c ≤ r (n+1)) (hU : IsPreconnected U)
    (regular : ∀ q ∈ U, (∀ n, r n ≤ ‖g^[n] q‖) → ¬ Dip.EveryDiskDrops (fun n => g^[n]) q c)
    (seed : ∃ z ∈ U, ∀ n, r (n+1) ≤ ‖g^[n] z‖) :
    ∀ q ∈ U, ∀ n, r n ≤ ‖g^[n] q‖ := by
  let S := safeComparable g c r
  have sub : S ⊆ {x | ∀ n, r n ≤ ‖g^[n] x‖} := safeComparable_subset hf hg hc hP hr ht step inner
  have clos := closure_minimal sub (closed_exterior_level hf.continuousOn r (fun n => hP.trans (hr n)))
  have loc {q : ℂ} (hq : q ∈ closure S) (hUq : q ∈ U) : q ∈ interior S :=
    interior_safeComparable hf hc hP hq (regular _ hUq (clos hq))
  obtain ⟨z, hzU, hz⟩ := seed
  have hzS : z ∈ S := by
    refine ⟨fun n => (hr (n+1)).trans_le (hz n), 1, zero_lt_one, .of_forall fun n => ?_⟩
    simpa using Real.log_le_log ((zero_lt_one.trans hc).trans (hr (n+1))) (hz n)
  exact (hU.subset_of_closure_inter_subset isOpen_interior ⟨z, hzU, loc (subset_closure hzS) hzU⟩
    (fun _ h => loc (closure_mono interior_subset h.1) h.2)).trans (interior_subset.trans sub)

/-- Some fast point has a bounded image in every neighborhood. The initial lower bound
excludes zero and prevents the entire connected plane from lying in the lower level. -/
theorem exists_fast_point_with_drops {g : ℂ → ℂ} {P c : ℝ} {r : ℕ → ℝ}
    (hf : DifferentiableOn ℂ g {z | P < ‖z‖}) (hg : MaximumModulusGrowth g P)
    (hc : 1 < c) (hP : P < c) (hr : ∀ n, c < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum g (r n))
    (inner : ∀ n, circleMaximum g c ≤ r (n+1)) (seed : ∃ z : ℂ, ∀ n, r (n+1) ≤ ‖g^[n] z‖) :
    ∃ q : ℂ, (∀ n, r n ≤ ‖g^[n] q‖) ∧ Dip.EveryDiskDrops (fun n => g^[n]) q c := by
  by_contra h
  have H := safe_component_level hf hg hc hP hr ht step inner isPreconnected_univ
    (fun q _ hq hd => h ⟨q, hq, hd⟩) (by simpa using seed) 0 (mem_univ _) 0
  simp at H
  linarith [hr 0]

end Escaping.Targets
