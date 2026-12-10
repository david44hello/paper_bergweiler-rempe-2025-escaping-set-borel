/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Targets
public import Mathlib.Analysis.Complex.Liouville

/-! # Testing two omitted values on one disk inside the source annulus -/

@[expose] public section
namespace Escaping.Targets
open Set Metric

/-- The open source annulus in the omitted-diameter estimate. -/
def openAnnulus (r : ℝ) : Set ℂ := {z | r/2 < ‖z‖ ∧ ‖z‖ < 2*r}

theorem openAnnulus_subset_annulus (r : ℝ) : openAnnulus r ⊆ annulus r :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

/-- The one fixed-distance consequence of Schottky needed for the covering argument. -/
def HalfDiskBound (B : ℝ) : Prop :=
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
    (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0 ∧ g t ≠ 1) →
    ‖g (-1/2)‖ ≤ 102 → ‖g 0‖ ≤ B

/-- If the maximum on the outer test circle dwarfs the one on the inner circle, the
omitted part of the target disk has diameter at most half the inner maximum. -/
theorem omitted_diam_le_of_peak {f : ℂ → ℂ} {B r M : ℝ} (hB : HalfDiskBound B)
    (hBpos : 0 ≤ B) (hr : 0 < r) (hM : 0 < M) (hf : DifferentiableOn ℂ f (annulus r))
    (small : ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ = (5/4)*r) (peak : (100*B+50)*M < ‖f z‖) :
    diam (closedBall (0 : ℂ) (50*M) \ f '' openAnnulus r) ≤ M/2 := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro u hu v hv
  by_contra! far
  have hu' : ‖u‖ ≤ 50*M := by simpa [mem_closedBall] using hu.1
  have hv' : ‖v‖ ≤ 50*M := by simpa [mem_closedBall] using hv.1
  rw [dist_comm, dist_eq_norm] at far
  have hden : v-u ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity : 0 < M/2) far)
  let φ (t : ℂ) := (1 + (2/5 : ℂ)*t)*z
  have hφ (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : φ t ∈ openAnnulus r := by
    have ht' : ‖t‖ < 1 := by simpa [mem_ball] using ht
    have hδ : ‖φ t - z‖ ≤ r/2 := by
      rw [show φ t - z = (2/5 : ℂ)*t*z by dsimp [φ]; ring, norm_mul, norm_mul, hz]
      norm_num [norm_div]
      nlinarith [mul_lt_mul_of_pos_right ht' hr]
    have upper := norm_sub_norm_le (φ t) z
    have lower := norm_sub_norm_le z (φ t)
    rw [norm_sub_rev] at lower
    change r/2 < ‖φ t‖ ∧ ‖φ t‖ < 2*r
    constructor <;> linarith
  let g (t : ℂ) := (f (φ t) - u)/(v-u)
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    apply DifferentiableOn.div_const
    apply DifferentiableOn.sub _ (differentiableOn_const u)
    apply hf.comp _ (fun t ht => openAnnulus_subset_annulus r (hφ t ht))
    dsimp [φ]
    fun_prop
  have hom (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : g t ≠ 0 ∧ g t ≠ 1 := by
    have hu0 : f (φ t) ≠ u := fun e => hu.2 ⟨_, hφ t ht, e⟩
    have hv0 : f (φ t) ≠ v := fun e => hv.2 ⟨_, hφ t ht, e⟩
    exact ⟨div_ne_zero (sub_ne_zero.mpr hu0) hden,
      fun h => hv0 (sub_left_inj.mp ((div_eq_one_iff_eq hden).mp h))⟩
  have hw : ‖φ (-1/2)‖ = r := by
    dsimp [φ]
    rw [norm_mul, hz]
    norm_num [show (1 + (2/5 : ℂ)*(-1/2)) = 4/5 by norm_num, norm_div]
    ring
  have hs : ‖g (-1/2)‖ ≤ 102 := by
    rw [show ‖g (-1/2)‖ = ‖f (φ (-1/2)) - u‖ / ‖v-u‖ by simp [g], div_le_iff₀ (norm_pos_iff.mpr hden)]
    linarith [norm_sub_le (f (φ (-1/2))) u, small _ hw]
  have H := hB g hg hom hs
  have h0 : ‖f z-u‖ ≤ B*‖v-u‖ := by
    simpa [g, φ, div_le_iff₀ (norm_pos_iff.mpr hden)] using H
  have hd : ‖v-u‖ ≤ 100*M := by linarith [norm_sub_le v u]
  have fend := norm_sub_norm_le (f z) u
  nlinarith [mul_le_mul_of_nonneg_left hd hBpos]

end Escaping.Targets
