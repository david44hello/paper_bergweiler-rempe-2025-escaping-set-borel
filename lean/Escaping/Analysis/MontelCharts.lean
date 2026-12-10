/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipNormality
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-! # Changing affine charts in local spherical normality -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric
open scoped Topology OnePoint

/-- A plane homeomorphism extends over infinity and preserves spherical normality. -/
theorem SphericallyNormalAt.postcomp_homeomorph {F : ℕ → ℂ → ℂ} {q : ℂ}
    {hc : ∀ n, Continuous (F n)} (h : SphericallyNormalAt F hc q) (e : ℂ ≃ₜ ℂ) :
    SphericallyNormalAt (fun n z ↦ e (F n z)) (fun n ↦ e.continuous.comp (hc n)) q := by
  obtain ⟨r, hr, hs⟩ := h
  refine ⟨r, hr, fun u ↦ ?_⟩
  obtain ⟨v, hv, g, hg⟩ := hs u
  let E : C(OnePoint ℂ, OnePoint ℂ) := e.onePointCongr
  exact ⟨v, hv, E.comp g, (ContinuousMap.continuous_postcomp E).continuousAt.tendsto.comp hg⟩

/-- If two possible additive shifts place every member in one normal family, undo the
shift after passing to a subsequence on which its value is constant. -/
theorem normalAt_of_two_shifts {F : ℕ → ℂ → ℂ} {q c : ℂ} (hc : ∀ n, Continuous (F n))
    (d : ℕ → ℂ) (hd : ∀ n, d n = 0 ∨ d n = c)
    (h : SphericallyNormalAt (fun n z ↦ F n z + d n) (fun n ↦ (hc n).add continuous_const) q) :
    SphericallyNormalAt F hc q := by
  obtain ⟨r, hr, hs⟩ := h
  refine ⟨r, hr, fun u ↦ ?_⟩
  obtain ⟨v, hv, g, hg⟩ := hs u
  obtain ⟨w, hw⟩ := Nat.exists_subseq_of_forall_mem_union (s := {0}) (t := {c})
    (fun j ↦ d (u (v j))) (fun j ↦ hd _)
  obtain ⟨b, hb⟩ : ∃ b : ℂ, ∀ j, d (u (v (w j))) = b := by
    rcases hw with h | h
    · exact ⟨0, h⟩
    · exact ⟨c, h⟩
  let E : C(OnePoint ℂ, OnePoint ℂ) := (Homeomorph.addRight (-b)).onePointCongr
  refine ⟨v ∘ w, hv.comp w.strictMono, E.comp g, ?_⟩
  have H := (ContinuousMap.continuous_postcomp E).continuousAt.tendsto.comp
    (hg.comp w.strictMono.tendsto_atTop)
  apply H.congr
  intro j
  ext z
  change ((F (u (v (w j))) z + d (u (v (w j))) + -b : ℂ) : OnePoint ℂ) = _
  simp [hb]

/-- The bounded-family case of Cauchy–Arzelà–Ascoli, via a translation of the
avoided-disk theorem. -/
theorem normalAt_of_bounded_family {F : ℕ → ℂ → ℂ} {q : ℂ} {δ M : ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ))
    (hM : ∀ n z, z ∈ ball q δ → ‖F n z‖ ≤ M) : SphericallyNormalAt F hc q := by
  let b : ℂ := (max M 0 + 2 : ℝ)
  apply normalAt_of_two_shifts (c := b) hc (fun _ ↦ b) (fun _ ↦ Or.inr rfl)
  apply normalAt_of_avoids_ball _ hd (show (0 : ℝ) < 1 by norm_num)
    (fun n ↦ (hf n).add_const b)
  intro n z hz
  have hb : ‖b‖ = max M 0 + 2 := by simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ max M 0 + 2)]
  have H := norm_le_add_norm_add' (F n z) b
  rw [hb] at H
  linarith [hM n z hz, le_max_left M 0]

end Escaping.Dip
