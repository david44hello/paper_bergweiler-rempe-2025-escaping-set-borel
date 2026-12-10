/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.GrowthCircles
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Exterior maximum-modulus propagation and iterated radial growth -/

@[expose] public section
noncomputable section
namespace Escaping.Targets
open Set Filter Metric
open scoped Topology

/-- Backward maximum-modulus propagation on an exterior domain. A strict bound on both
boundary circles bounds the interior of the annulus independently of any enclosed poles. -/
theorem norm_le_circleMaximum_annulus {f : ℂ → ℂ} {P a r : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (ha : 0 < a) (hP : P < a)
    (hM : circleMaximum f a ≤ circleMaximum f r) {w : ℂ}
    (hw₁ : a < ‖w‖) (hw₂ : ‖w‖ < r) : ‖f w‖ ≤ circleMaximum f r := by
  let U := ball (0:ℂ) r ∩ (closedBall (0:ℂ) a)ᶜ
  have hr := ha.trans (hw₁.trans hw₂)
  have onCircle (t : ℝ) (ht : 0 < t) (hPt : P < t) (z : ℂ) (hz : z ∈ sphere 0 t) :
      ‖f z‖ ≤ circleMaximum f t := by
    apply (isGreatest_circleMaximum ht.le (hf.continuousOn.mono ?_)).2 ⟨z,hz,rfl⟩
    intro v hv
    change P < ‖v‖
    rwa [show ‖v‖ = t by simpa [mem_sphere] using hv]
  have hsub : closure U ⊆ {z : ℂ | a ≤ ‖z‖} := by
    apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
    intro z hz
    have hz' := hz.2
    change a ≤ ‖z‖
    exact le_of_lt (by simpa [mem_closedBall] using hz')
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := U)
    (isBounded_ball.subset inter_subset_left) (hf.mono (fun z hz => hP.trans_le (hsub hz))).diffContOnCl
  · intro z hz
    rcases frontier_inter_subset _ _ hz with h | h
    · exact onCircle r hr (hP.trans (hw₁.trans hw₂)) z (by simpa [frontier_ball _ hr.ne'] using h.1)
    · exact (onCircle a ha hP z (by simpa [frontier_compl, frontier_closedBall _ ha.ne'] using h.2)).trans hM
  · apply subset_closure
    exact ⟨by simpa [mem_ball] using hw₂, by simpa [mem_closedBall] using hw₁⟩

/-- Quadratic radial growth gives the explicit super-exponential lower bound. -/
theorem iterated_growth_bounds {M : ℝ → ℝ} {R : ℝ} (hR : Real.exp 2 ≤ R)
    (hs : ∀ r ≥ R, r^2 ≤ M r) :
    (∀ n : ℕ, R ≤ M^[n] R) ∧ (∀ n : ℕ, Real.exp ((2:ℝ)^(n+1)) ≤ M^[n] R) := by
  have hR1 : 1 ≤ R := (Real.one_le_exp (by norm_num)).trans hR
  have hge (n : ℕ) : R ≤ M^[n] R := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((by nlinarith [sq_nonneg (M^[n] R - 1)] : M^[n] R ≤ (M^[n] R)^2).trans (hs _ ih))
  refine ⟨hge, fun n => ?_⟩
  induction n with
  | zero => simpa using hR
  | succ n ih =>
    rw [Function.iterate_succ_apply', show (2:ℝ)^(n+1+1) = 2^(n+1)+2^(n+1) by rw [pow_succ]; ring,
      Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le ih).trans (by simpa [pow_two] using hs _ (hge n))

/-- A fixed multiplicative increase of radius gives any prescribed increase of the maximum. -/
theorem eventually_outer_peak {f : ℂ → ℂ} {P C : ℝ} (hg : MaximumModulusGrowth f P) (hC : 0 < C) :
    ∀ᶠ r : ℝ in atTop, C*circleMaximum f r < circleMaximum f ((5/4)*r) := by
  have scale : Tendsto (fun r : ℝ => (5/4)*r) atTop atTop := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5/4)
  have ratio := (hg.ratio (4/5) (by norm_num) (by norm_num)).comp scale
  have test := ratio.eventually_lt_const (show 0 < C⁻¹ from inv_pos.mpr hC)
  filter_upwards [test, eventually_gt_atTop (0:ℝ), eventually_gt_atTop (2*P)]
    with r hratio hr hrP
  have hr' : 0 < (5/4)*r := by positivity
  have hP' : P < (5/4)*r := by linarith
  have hm' := hg.positive _ hr' hP'
  change circleMaximum f (4/5*((5/4)*r)) / circleMaximum f ((5/4)*r) < C⁻¹ at hratio
  rw [show (4/5 : ℝ)*((5/4)*r) = r by ring] at hratio
  have H := (div_lt_iff₀ hm').mp hratio
  calc
    _ < C*(C⁻¹*circleMaximum f ((5/4)*r)) := mul_lt_mul_of_pos_left H hC
    _ = _ := by field_simp

/-- The maximum modulus is nondecreasing and exceeds the identity on a final ray. -/
theorem growth_ray {f : ℂ → ℂ} {P : ℝ} (hg : MaximumModulusGrowth f P) :
    ∃ a > max 0 (2*P), MonotoneOn (circleMaximum f) (Ici a) ∧ ∀ r ≥ a, r ≤ circleMaximum f r := by
  obtain ⟨b, hb, hpow⟩ := hg.powers 1
  have hb0 : 0 < b := by linarith [le_max_left 1 P]
  have hbP := (le_max_right 1 P).trans_lt hb
  let a := max (max b (circleMaximum f b)) (max 0 (2*P)+1)
  have hba : b ≤ a := (le_max_left ..).trans (le_max_left ..)
  have hMa : circleMaximum f b ≤ a := (le_max_right ..).trans (le_max_left ..)
  have grow (r : ℝ) (hr : a ≤ r) : r ≤ circleMaximum f r := by simpa using hpow r (hba.trans hr)
  refine ⟨a, by dsimp [a]; linarith [le_max_right (max b (circleMaximum f b)) (max 0 (2*P)+1)],
    ?_, grow⟩
  intro x hx y hy hxy
  have hbx := hba.trans hx
  have hby := hba.trans hy
  have hx0 := hb0.trans_le hbx
  have hy0 := hb0.trans_le hby
  have mem (r : ℝ) (hr : b ≤ r) : Real.log r ∈ exteriorLogRadii P := by
    change P < Real.exp (Real.log r)
    rw [Real.exp_log (hb0.trans_le hr)]
    exact hbP.trans_le hr
  have H := hg.convex.le_max_of_mem_Icc (mem b le_rfl) (mem y hby)
    (show Real.log x ∈ Icc (Real.log b) (Real.log y) from
      ⟨Real.log_le_log hb0 hbx, Real.log_le_log hx0 hxy⟩)
  simp only [Real.exp_log hb0, Real.exp_log hx0, Real.exp_log hy0] at H
  rw [max_eq_right (Real.log_le_log (hg.positive b hb0 hbP) ((hMa.trans hy).trans (grow y hy)))] at H
  exact (Real.log_le_log_iff (hg.positive x hx0 (hbP.trans_le hbx))
    (hg.positive y hy0 (hbP.trans_le hby))).mp H

end Escaping.Targets
