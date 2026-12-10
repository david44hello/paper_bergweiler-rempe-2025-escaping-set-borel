/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Algebraic estimate for the middle density in square-root radii -/

@[expose] public section
namespace Escaping

private theorem ordered_radius_estimate {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hgap : 1 ≤ x^2 + y^2) :
    Real.sqrt (1+x) * Real.sqrt (1+y) / 625 ≤ y^3 / (16 * (1+x)^2) := by
  have hy := hx.trans_le hxy
  have hY : 1 ≤ 2*y := by
    by_contra! h
    nlinarith [sq_le_sq' (by linarith : -y ≤ x) hxy,
      mul_pos (by linarith : 0 < 1 - 2*y) (by linarith : 0 < 1 + 2*y)]
  have hnum : Real.sqrt (1+x) * Real.sqrt (1+y) ≤ 3*y := calc
    _ ≤ Real.sqrt (1+y) * Real.sqrt (1+y) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ = 1+y := Real.mul_self_sqrt (by positivity)
    _ ≤ _ := by linarith
  have hden : (1+x)^2 ≤ (3*y)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  calc
    _ ≤ (3*y) * (16 * (3*y)^2) :=
      mul_le_mul hnum (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith [pow_pos hy 3]

theorem metric_radius_estimate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hgap : 1 ≤ x^2+y^2) :
    Real.sqrt (1+x) * Real.sqrt (1+y) / (625 * x^3 * y^3) ≤
      1 / (16 * x^3 * (1+x)^2) + 1 / (16 * y^3 * (1+y)^2) := by
  have H : Real.sqrt (1+x) * Real.sqrt (1+y) / 625 ≤
      y^3 / (16 * (1+x)^2) + x^3 / (16 * (1+y)^2) := by
    rcases le_total x y with h | h
    · exact (ordered_radius_estimate hx h hgap).trans (le_add_of_nonneg_right (by positivity))
    · have hc := ordered_radius_estimate hy h (by linarith : 1 ≤ y^2+x^2)
      rw [mul_comm (Real.sqrt (1+y))] at hc
      exact hc.trans (le_add_of_nonneg_left (by positivity))
  -- Divide the scaled estimate by the positive product of the cubic radii.
  convert div_le_div_of_nonneg_right H (by positivity : 0 ≤ x^3*y^3) using 1 <;>
    field_simp

end Escaping
