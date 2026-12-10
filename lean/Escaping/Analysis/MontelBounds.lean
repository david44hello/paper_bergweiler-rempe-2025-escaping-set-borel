/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Schottky
import Mathlib.Tactic

/-! # Propagation of value bounds between nearby points of a disk -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Complex Set Metric Filter
open scoped Topology

/-- Uniform center bound from a value of modulus at most `A` on the half-radius disk. -/
def schottkyHalfBound (A : ℝ) := max A (Real.exp (4 * (Real.log A + 100)))

theorem norm_le_of_half_disk_value {f : ℂ → ℂ} {a b : ℂ} {R A : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball a R)) (ho : MapsTo f (ball a R) twicePuncturedPlane)
    (hb : dist b a ≤ R / 2) (hA : 2 ≤ A) (hval : ‖f b‖ ≤ A) :
    ‖f a‖ ≤ schottkyHalfBound A := by
  by_cases small : ‖f a‖ ≤ A
  · exact small.trans (le_max_left ..)
  have large := lt_of_not_ge small
  let φ := fun z : ℂ ↦ a + (R : ℂ) * z
  let w := (b - a) / (R : ℂ)
  have hRn : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw : φ w = b := by dsimp [φ, w]; rw [mul_div_cancel₀ _ hRn]; ring
  have hφ : MapsTo φ (ball 0 1) (ball a R) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [mem_ball] using hz
    simpa [φ, mem_ball, dist_eq_norm, abs_of_pos hR] using mul_lt_mul_of_pos_left hz' hR
  have wn : ‖w‖ ≤ 1/2 := by
    simp only [w, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr (by rw [dist_eq_norm] at hb; linarith)
  have dφ : Differentiable ℂ φ := by dsimp [φ]; fun_prop
  have large' : A < ‖(f ∘ φ) 0‖ := by simpa [φ] using large
  have hb' : ‖(f ∘ φ) w‖ ≤ A := by simpa [hw] using hval
  have H := (schottky_distance (hf.comp dφ.differentiableOn hφ) (ho.comp hφ)
    (by linarith : ‖w‖ < 1) hA large' hb').2
  simp only [Function.comp_apply, φ, mul_zero, add_zero] at H
  have pos : 0 < Real.log ‖f a‖ + 100 := by
    linarith [Real.log_nonneg (show 1 ≤ ‖f a‖ by linarith)]
  rw [le_div_iff₀ pos] at H
  apply le_trans _ (le_max_right ..)
  rw [← Real.log_le_iff_le_exp (by linarith : 0 < ‖f a‖)]
  nlinarith [mul_nonneg (show 0 ≤ 1/2 - ‖w‖ by linarith) pos.le]

/-- On the quarter-radius disk a bound at either endpoint gives a uniform bound at
the other. The two implications use opposite choices of center for Schottky. -/
theorem schottky_quarter_disk {f : ℂ → ℂ} {q z : ℂ} {δ A : ℝ} (hd : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball q δ)) (ho : MapsTo f (ball q δ) twicePuncturedPlane)
    (hz : z ∈ closedBall q (δ/4)) (hA : 2 ≤ A) :
    (‖f z‖ ≤ A → ‖f q‖ ≤ schottkyHalfBound A) ∧
    (‖f q‖ ≤ A → ‖f z‖ ≤ schottkyHalfBound A) := by
  have hdist : dist z q ≤ δ/4 := hz
  have subq : ball q (δ/2) ⊆ ball q δ := ball_subset_ball (by linarith)
  have subz : ball z (δ/2) ⊆ ball q δ := by
    intro w hw
    have h := dist_triangle w z q
    have hw' : dist w z < δ/2 := hw
    change dist w q < δ
    linarith
  exact ⟨norm_le_of_half_disk_value (by positivity) (hf.mono subq) (ho.mono_left subq)
      (by linarith) hA,
    norm_le_of_half_disk_value (by positivity) (hf.mono subz) (ho.mono_left subz)
      (by rw [dist_comm]; linarith) hA⟩

/-- Escape of the center values forces uniform escape on a fixed closed subdisk. -/
theorem uniform_escape_of_center {F : ℕ → ℂ → ℂ} {q : ℂ} {δ : ℝ} (hd : 0 < δ)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ))
    (ho : ∀ n, MapsTo (F n) (ball q δ) twicePuncturedPlane)
    (hcenter : Tendsto (fun n ↦ ‖F n q‖) atTop atTop) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall q (δ/4), M < ‖F n z‖ := by
  let A := max M 2
  filter_upwards [hcenter.eventually_gt_atTop (schottkyHalfBound A)] with n hn
  intro z hz
  by_contra! h
  exact hn.not_ge ((schottky_quarter_disk hd (hf n) (ho n) hz (le_max_right M 2)).1
    (h.trans (le_max_left ..)))

end Escaping.Dip
