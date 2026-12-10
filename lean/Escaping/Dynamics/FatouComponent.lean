/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.FatouLevels
public import Escaping.Dynamics.FatouHarnack
public import Escaping.Analysis.DipJulia
public import Escaping.Dynamics.Julia
import Mathlib.Tactic

/-! # One level of loss across an entire Fatou component -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set Metric
open scoped Topology

/-- Normality at an escaping point whose tail stays outside the unit disk gives
a single neighborhood on which the whole tail avoids that disk. -/
theorem normal_disk_above_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} {T : ℕ}
    (hn : Julia.normal f hf.continuous z) (hb : ∀ n, 1 < ‖f^[n+T] z‖)
    (he : Tendsto (fun n ↦ ‖f^[n+T] z‖) atTop atTop) :
    ∃ δ > (0 : ℝ), ∀ w ∈ ball z δ, ∀ n : ℕ, 1 < ‖f^[n+T] w‖ := by
  by_contra! bad
  have drop : Dip.EveryDiskDrops (fun n ↦ f^[n+T]) z 1 := bad
  apply drop.not_normalAt (fun n ↦ hf.continuous.iterate (n+T)) hb he
  obtain ⟨r, hr, H⟩ := hn
  exact ⟨r, hr, fun u ↦ H (fun j ↦ u j + T)⟩

/-- A normal point in the closure of the comparison set is already interior.
The lower level is closed, so the escape test applies even before comparison
at the closure point is known. -/
theorem normal_closure_comparable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {r : ℕ → ℝ}
    (hr : ∀ n, 1 < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum f (r n)) {T : ℕ} {z : ℂ}
    (hz : z ∈ closure (comparable f T (fun n ↦ Real.log (r (n+1)))))
    (hnorm : Julia.normal f hf.continuous z) :
    z ∈ interior (comparable f T (fun n ↦ Real.log (r (n+1)))) := by
  have lev : z ∈ level f T r := (isClosed_level hf.continuous T r).closure_subset_iff.mpr
    (comparable_subset_level hf hn hr ht step T) hz
  obtain ⟨δ, hd, hball⟩ := normal_disk_above_one hf hnorm
    (fun n ↦ (hr n).trans_le (lev n)) (tendsto_atTop_mono lev ht)
  let s := δ/2
  have hs : 0 < s := half_pos hd
  have hin : closedBall z s ⊆ ball z δ := closedBall_subset_ball (by dsimp [s]; linarith)
  obtain ⟨y, hy, hzy⟩ := Metric.mem_closure_iff.mp hz (s/2) (half_pos hs)
  obtain ⟨C, hC, hc⟩ := hy
  have hyb : y ∈ ball z (s/2) := by simpa [mem_ball, dist_comm] using hzy
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds z (half_pos hs))
  intro w hw
  refine ⟨9*C, by positivity, ?_⟩
  filter_upwards [hc] with n hn'
  have comp (u : ℂ) (hu : u ∈ ball z (s/2)) := logNorm_halfDisk_comparison
    (hf.iterate (n+T)) hs (fun v hv ↦ hball v (hin hv) n) hu
  have HB : Real.log ‖f^[n+T] y‖ ≤ 9 * Real.log ‖f^[n+T] w‖ := by
    linarith [(comp y hyb).2, (comp w hw).1]
  exact hn'.trans (by linarith only [mul_le_mul_of_nonneg_left HB hC.le])

/-- A connected Fatou region meeting the higher level lies in the next lower
level. Offsetting the orbit by T allows negative levels as well. -/
theorem component_level {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {r : ℕ → ℝ}
    (hr : ∀ n, 1 < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum f (r n)) {T : ℕ} {U : Set ℂ}
    (hU : IsPreconnected U)
    (hnorm : ∀ z ∈ U ∩ level f T r, Julia.normal f hf.continuous z)
    (seed : (U ∩ level f T (fun n ↦ r (n+1))).Nonempty) :
    U ⊆ level f T r := by
  let S := comparable f T (fun n ↦ Real.log (r (n+1)))
  have sub : S ⊆ level f T r := comparable_subset_level hf hn hr ht step T
  have clos : closure S ⊆ level f T r := (isClosed_level hf.continuous T r).closure_subset_iff.mpr sub
  have loc {z : ℂ} (hz : z ∈ closure S) (hu : z ∈ U) : z ∈ interior S :=
    normal_closure_comparable hf hn hr ht step hz (hnorm z ⟨hu, clos hz⟩)
  obtain ⟨z, hu, hz⟩ := seed
  have hzS : z ∈ S := by
    refine ⟨1, zero_lt_one, .of_forall fun n ↦ ?_⟩
    simpa using Real.log_le_log (zero_lt_one.trans (hr (n+1))) (hz n)
  exact (hU.subset_of_closure_inter_subset isOpen_interior ⟨z, hu, loc (subset_closure hzS) hu⟩
    (fun _ h ↦ loc (closure_mono interior_subset h.1) h.2)).trans (interior_subset.trans sub)

/-- At time zero the lower level omits the origin. Connectedness of the plane
therefore puts a genuinely nonnormal point in that closed level. -/
theorem exists_nonnormal_in_level {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {r : ℕ → ℝ}
    (hr : ∀ n, 1 < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum f (r n))
    (seed : (level f 0 (fun n ↦ r (n+1))).Nonempty) :
    ∃ z ∈ level f 0 r, ¬ Julia.normal f hf.continuous z := by
  by_contra! h
  have sub := component_level hf hn hr ht step (T := 0) isPreconnected_univ
    (fun z hz ↦ h z hz.2) (by simpa using seed)
  have hzero := sub (Set.mem_univ (0 : ℂ)) 0
  simp at hzero
  linarith [hr 0]

end Escaping.Fatou
