/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Circle maxima and growth of transcendental entire functions -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Metric
open scoped Topology

/-- The maximum of the norm on a circle, attained for continuous functions and nonnegative radii. -/
def circleMaximum (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' sphere 0 r)

theorem isGreatest_circleMaximum {f : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere 0 r)) :
    IsGreatest ((fun z ↦ ‖f z‖) '' sphere 0 r) (circleMaximum f r) := by
  have hne : (sphere (0 : ℂ) r).Nonempty := ⟨r, by simp [Complex.norm_real, abs_of_nonneg hr]⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn hne hf.norm
  have hg : IsGreatest ((fun z ↦ ‖f z‖) '' sphere 0 r) ‖f z‖ :=
    ⟨⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩
  rwa [circleMaximum, hg.csSup_eq]

/-- Non-polynomiality forces arbitrarily high nonzero Taylor coefficients. -/
theorem exists_iteratedDeriv_ne_zero_of_not_polynomial {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) (N : ℕ) :
    ∃ n ≥ N, iteratedDeriv n f 0 ≠ 0 := by
  classical
  by_contra! h
  apply hn
  let c (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  refine ⟨∑ n ∈ Finset.range N, Polynomial.monomial n (c n), fun z ↦ ?_⟩
  rw [← Complex.taylorSeries_eq_of_entire' 0 z hf, tsum_eq_sum (s := Finset.range N)]
  · simp [Polynomial.eval_finsetSum, Polynomial.eval_monomial, c]
  · intro n hn
    simp [h n (by simpa using hn)]

theorem cauchy_circleMaximum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ‖iteratedDeriv n f 0‖ / n.factorial * r ^ n ≤ circleMaximum f r := by
  have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.diffContOnCl (s := ball 0 r)) (fun z hz ↦
      (isGreatest_circleMaximum hr.le hf.continuous.continuousOn).2 ⟨z, hz, rfl⟩)
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have H' := (le_div_iff₀ (pow_pos hr n)).mp H
  rw [div_mul_eq_mul_div, div_le_iff₀ hfac]
  linarith

theorem eventually_rpow_le_circleMaximum_entire {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) (C : ℝ) :
    ∀ᶠ r : ℝ in atTop, r ^ C ≤ circleMaximum f r := by
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨n, hnN, hd⟩ := exists_iteratedDeriv_ne_zero_of_not_polynomial hf hn N
  have hCn : C < n := hN.trans_le (by exact_mod_cast hnN)
  let A := ‖iteratedDeriv n f 0‖ / (n.factorial : ℝ)
  have hA : 0 < A := div_pos (norm_pos_iff.mpr hd) (by positivity)
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hCn)).eventually_ge_atTop A⁻¹,
    eventually_gt_atTop (0 : ℝ)] with r h hr
  change A⁻¹ ≤ r ^ ((n : ℝ) - C) at h
  rw [Real.rpow_sub hr, Real.rpow_natCast] at h
  have H := (le_div_iff₀ (Real.rpow_pos_of_pos hr C)).mp h
  calc
    r ^ C = A * (A⁻¹ * r ^ C) := by field_simp
    _ ≤ A * r ^ n := mul_le_mul_of_nonneg_left H hA.le
    _ ≤ _ := cauchy_circleMaximum hf n hr

theorem tendsto_log_circleMaximum_div_log {f : ℂ → ℂ}
    (hg : ∀ C : ℝ, ∀ᶠ r : ℝ in atTop, r ^ C ≤ circleMaximum f r) :
    Tendsto (fun r ↦ Real.log (circleMaximum f r) / Real.log r) atTop atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  filter_upwards [hg C, eventually_gt_atTop (1 : ℝ)] with r h hr
  apply (le_div_iff₀ (Real.log_pos hr)).2
  simpa [Real.log_rpow (lt_trans zero_lt_one hr)] using
    Real.log_le_log (Real.rpow_pos_of_pos (lt_trans zero_lt_one hr) C) h

end Escaping
