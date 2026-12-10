/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipRadii
public import Escaping.Dynamics.PoleChasingCharts
import Mathlib.Tactic

/-! # Finite-orbit charts and the meromorphic safe radii -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric Orbit PoleChasing
open scoped Topology OnePoint

/-- Complex coordinate on finite iterates. At a stopped orbit the value zero
makes every positive-threshold safety test fail. -/
def orbitValue (f : ℂ → Sphere) (n : ℕ) (z : ℂ) : ℂ := (atTime f n z).elim 0 id

variable {f : ℂ → Sphere} {B : ℝ} {q z : ℂ} {δ : ℝ}

theorem orbitValue_of_eq {n : ℕ} {w : ℂ} (h : atTime f n z = (w : Sphere)) :
    orbitValue f n z = w := by rw [orbitValue, h]; rfl

theorem orbitValue_large_iff (hB : 0 ≤ B) (n : ℕ) :
    B < ‖orbitValue f n z‖ ↔ ∃ w : ℂ, atTime f n z = w ∧ B < ‖w‖ := by
  rcases eq_or_ne (atTime f n z) ∞ with he | he
  · simp [orbitValue, he, hB.not_gt]
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp he
    simp [orbitValue_of_eq hw.symm, ← hw]

theorem orbit_safeSet_open (hf : Continuous f) (hB : 0 ≤ B) (n : ℕ) :
    IsOpen (safeSet (orbitValue f) q δ B n) := by
  apply safeSet_open_of_open _ n
  intro t
  convert open_pull f hf t (isOpen_lt continuous_const continuous_norm : IsOpen {w : ℂ | B < ‖w‖}) using 1
  ext z
  rw [mem_ofPred_eq, orbitValue_large_iff hB]
  exact exists_congr fun w ↦ by simp [and_comm, eq_comm]

/-- These are the paper's radii with the prepole guards at all times through n. -/
theorem orbit_safeRadius_eq_sSup (hf : Continuous f) (hd : 0 < δ) (hB : 0 ≤ B)
    (hq : ∀ t, B < ‖orbitValue f t q‖) (n : ℕ) :
    safeRadius (orbitValue f) q δ B n = sSup {r : ℝ | 0 < r ∧ r ≤ δ ∧
      ∀ z ∈ ball q r, ∀ t ≤ n, ∃ w : ℂ, atTime f t z = w ∧ B < ‖w‖} := by
  simpa only [← orbitValue_large_iff hB] using
    safeRadius_eq_sSup hd hq n (orbit_safeSet_open hf hB n)

theorem atTime_succ_of_eq {n : ℕ} {v : ℂ} (h : atTime f n z = (v : Sphere)) :
    atTime f (n+1) z = f v := by
  change (step f)^[n+1] (z : Sphere) = _
  rw [Function.iterate_succ_apply']
  change step f (atTime f n z) = _
  rw [h]; rfl

/-- A finite iterate of a spherical meromorphic map has a finite holomorphic
chart on a neighborhood of every point surviving to that time. -/
theorem analyticAt_orbitValue (hf : SphericalMeromorphic f) (n : ℕ)
    (hz : atTime f n z ≠ ∞) : AnalyticAt ℂ (orbitValue f n) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    have hprev : atTime f n z ≠ ∞ := by
      intro he
      apply hz
      change (step f)^[n+1] (z : Sphere) = ∞
      rw [Function.iterate_succ_apply']
      change step f (atTime f n z) = ∞
      rw [he]; rfl
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hprev
    have he := atTime_succ_of_eq hv.symm
    rcases hf v with ⟨g, hg, hfg⟩ | hp
    · have han := ih hprev
      have hv' := orbitValue_of_eq hv.symm
      have hcomp : AnalyticAt ℂ (g ∘ orbitValue f n) z := (hv' ▸ hg).comp han
      apply hcomp.congr
      have hfinite : ∀ᶠ y in 𝓝 z, atTime f n y ≠ ∞ :=
        (closed_prepoles f hf.continuous n).isOpen_compl.mem_nhds hprev
      have hlim : Tendsto (orbitValue f n) (𝓝 z) (𝓝 v) := hv' ▸ han.continuousAt
      filter_upwards [hfinite, hlim.eventually hfg] with y hy hfy
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hy
      have hw' := orbitValue_of_eq hw.symm
      change g (orbitValue f n y) = _
      rw [hw']
      exact (orbitValue_of_eq ((atTime_succ_of_eq hw.symm).trans (hw' ▸ hfy))).symm
    · exact False.elim (hz (he.trans hp.1))

end Escaping.Dip
