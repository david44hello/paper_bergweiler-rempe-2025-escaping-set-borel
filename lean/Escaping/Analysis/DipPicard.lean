/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Schottky
public import Escaping.Analysis.GrowthCircles
import Mathlib.Tactic

/-! # Great Picard at infinity from the quantitative disk estimate -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric
open scoped Topology

/-- An exterior holomorphic function omitting zero and one grows at most
polynomially. A logarithmic disk of radius log(r/S) connects each point of
modulus r to the fixed circle of radius eS in one Schottky comparison. -/
theorem exterior_power_bound_of_omit_zero_one {g : ℂ → ℂ} {P : ℝ}
    (hg : DifferentiableOn ℂ g {z | P < ‖z‖}) (hom : ∀ z, P < ‖z‖ → g z ≠ 0 ∧ g z ≠ 1) :
    ∀ m : ℕ, 2 * (Real.log (max (circleMaximum g ((max P 1 + 1)*Real.exp 1)) 2) + 100) < m →
      ∀ᶠ r : ℝ in atTop, circleMaximum g r ≤ r^(m+1) := by
  let S := max P 1 + 1
  have hS : 1 < S := by dsimp [S]; linarith [le_max_right P 1]
  have hSP : P < S := by dsimp [S]; linarith [le_max_left P 1]
  let b := S * Real.exp 1
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hSb : S < b := lt_mul_of_one_lt_right (by linarith) he
  let A := max (circleMaximum g b) 2
  have hA : 2 ≤ A := le_max_right ..
  have hC := Real.log_nonneg (by linarith : 1 ≤ A)
  intro m hm
  change 2*(Real.log A+100) < (m:ℝ) at hm
  filter_upwards [eventually_gt_atTop b, eventually_gt_atTop A] with r hr hrA
  have hr0 : 0 < r := by linarith
  obtain ⟨w, hw, hmax⟩ := (isGreatest_circleMaximum hr0.le
    (continuousOn_growthSphere hg (hSP.trans (hSb.trans hr)))).1
  have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
  rw [← hmax]
  rcases le_or_gt ‖g w‖ A with small | large
  · exact (small.trans hrA.le).trans (by
      rw [pow_succ]
      exact le_mul_of_one_le_left hr0.le (one_le_pow₀ (by linarith)))
  let L := Real.log (r/S)
  have eL : Real.exp L = r/S := Real.exp_log (div_pos hr0 (by linarith))
  have hL : 1 < L := by
    apply Real.exp_lt_exp.mp
    rw [eL, lt_div_iff₀ (by linarith : 0 < S)]
    simpa [b, mul_comm] using hr
  let φ := fun x : ℂ ↦ w * Complex.exp ((L:ℂ)*x)
  have hφ (x : ℂ) : ‖φ x‖ = r * Real.exp (L*x.re) := by
    simp [φ, Complex.norm_exp, hwr, Complex.mul_re]
  have hmin : r * Real.exp (-L) = S := by rw [Real.exp_neg, eL]; field_simp
  have hφP : MapsTo φ (ball 0 1) {z | P < ‖z‖} := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
    have hre : -1 < x.re := by linarith [neg_le_abs x.re, Complex.abs_re_le_norm x]
    change P < ‖φ x‖
    rw [hφ]
    rw [← hmin] at hSP
    exact hSP.trans (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hr0)
  let s := 1/L-1
  let ζ : ℂ := (s : ℂ)
  have hinv : 0 < 1/L := by positivity
  have hlt : 1/L < 1 := (div_lt_one (by linarith)).mpr hL
  have hζ : ‖ζ‖ = 1-1/L := by
    change ‖(s : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (show s < 0 from sub_neg.mpr hlt)]
    dsimp [s]; ring
  have hφζ : ‖φ ζ‖ = b := by
    rw [hφ]
    change r * Real.exp (L*(1/L-1)) = _
    rw [show L*(1/L-1) = 1-L by field_simp [show L ≠ 0 by linarith], Real.exp_sub, eL]
    dsimp [b]; field_simp
  have hsmall : ‖g (φ ζ)‖ ≤ A := le_trans ((isGreatest_circleMaximum (by linarith : 0 ≤ b)
    (continuousOn_growthSphere hg (hSP.trans hSb))).2 ⟨_, mem_sphere_zero_iff_norm.mpr hφζ, rfl⟩) (le_max_left ..)
  have hd : Differentiable ℂ φ := (differentiable_const w).mul
    (Complex.differentiable_exp.comp ((differentiable_const (L:ℂ)).mul differentiable_id))
  have h0 : φ 0 = w := by simp [φ]
  have H := (schottky_distance (hg.comp hd.differentiableOn hφP)
    (fun z hz ↦ hom _ (hφP hz)) (show ‖ζ‖ < 1 by rw [hζ]; linarith) hA
    (show A < (‖(g ∘ φ) 0‖) by simpa [h0] using large) hsmall).2
  simp only [Function.comp_apply, h0, hζ, sub_sub_cancel] at H
  have hlog := Real.log_nonneg (by linarith : 1 ≤ ‖g w‖)
  have hh := (div_le_div_iff₀ (by linarith : 0 < L) (by linarith : 0 < Real.log ‖g w‖+100)).mp H
  have hLr : L ≤ Real.log r := by
    rw [show L = Real.log r - Real.log S from Real.log_div hr0.ne' (by linarith)]
    linarith [Real.log_nonneg hS.le]
  apply (Real.log_le_log_iff (by linarith) (pow_pos hr0 _)).mp
  rw [Real.log_pow, Nat.cast_add_one]
  nlinarith only [hh, mul_le_mul_of_nonneg_left hLr (by linarith : 0 ≤ 2*(Real.log A+100)),
    mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg (by linarith : 1 ≤ r)),
    Real.log_nonneg (by linarith : 1 ≤ r)]

theorem meromorphicAt_infty_of_omit_zero_one {g : ℂ → ℂ} {P : ℝ}
    (hg : DifferentiableOn ℂ g {z | P < ‖z‖}) (hom : ∀ z, P < ‖z‖ → g z ≠ 0 ∧ g z ≠ 1) :
    MeromorphicAt (fun z : ℂ ↦ g z⁻¹) 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (Real.log (max (circleMaximum g ((max P 1 + 1)*Real.exp 1)) 2) + 100))
  exact meromorphicAt_inv_of_polynomial_bound hg (exterior_power_bound_of_omit_zero_one hg hom m hm)

end Escaping.Dip
