/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.MontelBounds
public import Escaping.Analysis.MontelCharts
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic

/-! # The omitted-two-values Montel theorem on a disk -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Complex Metric Set Filter
open scoped Topology OnePoint

/-- Montel's theorem for omitted values zero and one, in the local compact-open
sphere-valued formulation. -/
theorem normalAt_of_omits_zero_one {F : ℕ → ℂ → ℂ} {q : ℂ} {δ : ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ))
    (ho : ∀ n, MapsTo (F n) (ball q δ) twicePuncturedPlane) : SphericallyNormalAt F hc q := by
  let A := schottkyHalfBound 2
  have hA : 2 ≤ A := le_max_left ..
  let M := schottkyHalfBound A
  have hM : A ≤ M := le_max_left ..
  let b : ℂ := (M + 2 : ℝ)
  let d := fun n ↦ if ‖F n q‖ ≤ A then b else 0
  apply normalAt_of_two_shifts (c := b) hc d (fun n ↦ by dsimp [d]; split <;> simp)
  apply normalAt_of_avoids_ball _ (show 0 < δ/4 by positivity) (show (0 : ℝ) < 1 by norm_num)
    (fun n ↦ ((hf n).mono (ball_subset_ball (by linarith))).add_const (d n))
  intro n z hz
  by_cases small : ‖F n q‖ ≤ A
  · have bound := (schottky_quarter_disk hd (hf n) (ho n) (ball_subset_closedBall hz) hA).2 small
    have hb : ‖b‖ = M + 2 := by simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M + 2)]
    have H := norm_le_add_norm_add' (F n z) b
    rw [hb] at H
    simp only [d, ite_eq_left small]
    linarith
  · have large : 2 < ‖F n z‖ := by
      by_contra! h
      exact small ((schottky_quarter_disk hd (hf n) (ho n) (ball_subset_closedBall hz)
        (by norm_num : (2 : ℝ) ≤ 2)).1 h)
    simpa [d, small] using (show 1 < ‖F n z‖ by linarith)

/-- A holomorphic family omitting any two distinct finite values on an open disk is
spherically normal at its center. The ambient continuity argument is the one used in
`SphericallyNormalAt`; all holomorphy and omission hypotheses are confined to the disk. -/
theorem montel_omitted_two_values {F : ℕ → ℂ → ℂ} {q a b : ℂ} {δ : ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ)) (hab : a ≠ b)
    (ha : ∀ n z, z ∈ ball q δ → F n z ≠ a)
    (hb : ∀ n z, z ∈ ball q δ → F n z ≠ b) : SphericallyNormalAt F hc q := by
  let G := fun n z ↦ (F n z - a) / (b - a)
  have den : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have gC (n : ℕ) : Continuous (G n) := ((hc n).sub continuous_const).div_const _
  have gD (n : ℕ) : DifferentiableOn ℂ (G n) (ball q δ) := ((hf n).sub_const _).div_const _
  have go (n : ℕ) : MapsTo (G n) (ball q δ) twicePuncturedPlane := by
    intro z hz
    refine ⟨div_ne_zero (sub_ne_zero.mpr (ha n z hz)) den, ?_⟩
    change (F n z - a) / (b - a) ≠ 1
    intro h
    exact hb n z hz (sub_left_inj.mp ((div_eq_one_iff_eq den).mp h))
  let e := (Homeomorph.mulRight₀ (b - a) den).trans (Homeomorph.addRight a)
  have H := (normalAt_of_omits_zero_one gC hd gD go).postcomp_homeomorph e
  have he : (fun n z ↦ e (G n z)) = F := by
    funext n z
    change (F n z - a) / (b - a) * (b - a) + a = _
    rw [div_mul_cancel₀ _ den, sub_add_cancel]
  simpa only [he] using H

/-- Every neighborhood of a point of spherical nonnormality contains a preimage of at
least one of any two prescribed distinct finite targets. -/
theorem hits_one_of_two_of_not_normalAt {F : ℕ → ℂ → ℂ} {q a b : ℂ} {δ : ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ)) (hn : ¬ SphericallyNormalAt F hc q)
    (hab : a ≠ b) : ∃ n z, z ∈ ball q δ ∧ (F n z = a ∨ F n z = b) := by
  by_contra! h
  exact hn (montel_omitted_two_values hc hd hf hab
    (fun n z hz ↦ (h n z hz).1) (fun n z hz ↦ (h n z hz).2))

/-- A backward-invariant set containing two distinct targets accumulates at every
point where the iterates of an entire map fail to be spherically normal. -/
theorem mem_closure_of_not_normalAt_iterates {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {E : Set ℂ} (hback : ∀ z, f z ∈ E → z ∈ E) {a b : ℂ}
    (ha : a ∈ E) (hb : b ∈ E) (hab : a ≠ b) {q : ℂ}
    (hn : ¬ SphericallyNormalAt (fun n ↦ f^[n]) (fun n ↦ (hf.iterate n).continuous) q) :
    q ∈ closure E := by
  have back (n : ℕ) (z : ℂ) : f^[n] z ∈ E → z ∈ E := by
    induction n generalizing z with
    | zero => exact id
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact fun h ↦ hback z (ih _ h)
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨n, z, hz, hit⟩ := hits_one_of_two_of_not_normalAt
    (fun n ↦ (hf.iterate n).continuous) hr (fun n ↦ (hf.iterate n).differentiableOn) hn hab
  exact ⟨z, back n z (hit.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)), by
    simpa [mem_ball, dist_comm] using hz⟩

end Escaping.Dip
