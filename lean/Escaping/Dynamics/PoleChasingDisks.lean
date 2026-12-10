/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingCharts

/-! # Shrinking pole disks covering the next disk -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Metric Filter Orbit
open scoped Topology OnePoint

/-- A bounded closed disk around an isolated pole, with its radius bounded by its depth. -/
structure PoleDisk (f : ℂ → Sphere) (n : ℕ) where
  center : ℂ
  pole : center ∈ poles f
  radius : ℝ
  pos : 0 < radius
  small : radius < (1 / 2 : ℝ) ^ (n + 1)
  isolated : ∀ z ∈ closedBall center radius, z ∈ poles f → z = center

abbrev PoleDisk.carrier {f : ℂ → Sphere} {n : ℕ} (d : PoleDisk f n) :=
  closedBall d.center d.radius

variable {f : ℂ → Sphere}

private theorem far_disk (hf : SphericalMeromorphic f) (hinf : (poles f).Infinite)
    (n : ℕ) (R : ℝ) : ∃ d : PoleDisk f n, ∀ z ∈ d.carrier, R < ‖z‖ := by
  obtain ⟨a, ha, hR⟩ := hf.exists_pole_gt hinf R
  obtain ⟨V, hV, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hf.discrete_poles a ha
  have haV : a ∈ V := ((he.symm ▸ mem_singleton a : a ∈ V ∩ poles f)).1
  have hW : IsOpen (V ∩ {z : ℂ | R < ‖z‖}) := hV.inter (isOpen_lt continuous_const continuous_norm)
  obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds ⟨haV, hR⟩)
  let δ := (1 / 2 : ℝ) ^ (n + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have sub := (closedBall_subset_closedBall (x := a) (min_le_left s (δ / 2))).trans hsub
  refine ⟨⟨a, ha, min s (δ / 2), lt_min hs (by positivity), ?_, ?_⟩, fun z hz => (sub hz).2⟩
  · exact (min_le_right ..).trans_lt (half_lt_self hδ)
  · intro z hz hp
    exact mem_singleton_iff.mp (he ▸ (show z ∈ V ∩ poles f from ⟨(sub hz).1, hp⟩))

/-- The compact pole disks move strictly outward, exceed the prescribed bounds and cover
the next disk from finite points in the punctured interior of the previous disk. -/
theorem exists_pole_disks (hf : SphericalMeromorphic f) (hinf : (poles f).Infinite)
    (B : ℕ → ℝ) : ∃ d : (n : ℕ) → PoleDisk f n,
      (∀ n z, z ∈ (d n).carrier → max (n : ℝ) (B n) < ‖z‖) ∧
      (∀ n, ∀ z ∈ (d n).carrier, ∀ w ∈ (d (n + 1)).carrier, ‖z‖ < ‖w‖) ∧
      ∀ n, ∀ w ∈ (d (n + 1)).carrier, ∃ z ∈ ball (d n).center (d n).radius,
        z ≠ (d n).center ∧ f z = (w : Sphere) := by
  classical
  let L (n : ℕ) := max (n : ℝ) (B n)
  have advance (n : ℕ) (d : PoleDisk f n) :
      ∃ e : PoleDisk f (n + 1), (∀ w ∈ e.carrier, L (n + 1) < ‖w‖) ∧
        (∀ z ∈ d.carrier, ∀ w ∈ e.carrier, ‖z‖ < ‖w‖) ∧
        ∀ w ∈ e.carrier, ∃ z ∈ ball d.center d.radius, z ≠ d.center ∧ f z = (w : Sphere) := by
    obtain ⟨ρ, hρ⟩ := (hf.poleChart d.pole).exterior (ball_mem_nhds _ d.pos)
    obtain ⟨e, h⟩ := far_disk hf hinf (n + 1) (max (L (n + 1)) (max (‖d.center‖ + d.radius) ρ))
    refine ⟨e, fun w hw => (le_max_left ..).trans_lt (h w hw), ?_, ?_⟩
    · intro z hz w hw
      have hz' := mem_closedBall.mp hz
      have ht := dist_triangle_right z 0 d.center
      rw [dist_zero_right, dist_zero_left] at ht
      have hb : ‖z‖ ≤ ‖d.center‖ + d.radius := by linarith
      exact ((hb.trans (le_max_left ..)).trans (le_max_right ..)).trans_lt (h w hw)
    · exact fun w hw => hρ w (((le_max_right ..).trans (le_max_right ..)).trans_lt (h w hw))
  obtain ⟨start, hs⟩ := far_disk hf hinf 0 (L 0)
  choose next hnext using advance
  let d : (n : ℕ) → PoleDisk f n := Nat.rec (motive := PoleDisk f) start next
  refine ⟨d, ?_, fun n => (hnext n (d n)).2.1, fun n => (hnext n (d n)).2.2⟩
  rintro (_ | n)
  · exact hs
  · exact (hnext n (d n)).1

end Escaping.PoleChasing
