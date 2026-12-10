/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.FatouLevels
public import Escaping.Dynamics.FatouRadii
public import Escaping.Dynamics.Entire
public import Escaping.Dynamics.Julia
import Mathlib.Tactic

/-! # Fast escaping Julia targets for a transcendental entire function -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set

/-- Three distinct Julia points in the classical fast escaping set at a common
radius, with the frozen lower bounds along each entire forward orbit. -/
theorem target_triple_of_julia_levels {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z)
    (juliaLevels : ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, z ∈ Julia.julia f hf.continuous ∧ ∀ n : ℕ,
      (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖) (B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ p₁ p₂ p₃ : ℂ, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ∀ z ∈ ({p₁, p₂, p₃} : Set ℂ), z ∈ Julia.julia f hf.continuous ∧
        z ∈ Entire.fast f (fun n ↦ (circleMaximum f)^[n] R) ∧
        ∀ n : ℕ, B+1 < ‖f^[n] z‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖f^[n] z‖ := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_rpow_le_circleMaximum_entire hf hn 2)
  filter_upwards [juliaLevels, eventually_iterated_radii hf hn,
    eventually_ge_atTop a, eventually_ge_atTop (2 : ℝ), eventually_gt_atTop (B+1)]
    with R hJulia hr hRa hR hB
  let r := fun n : ℕ ↦ (circleMaximum f)^[n] R
  have base (n : ℕ) : R ≤ r n := by linarith [(hr n).1, Nat.cast_nonneg (α := ℝ) n]
  have mono : Monotone r := by
    apply monotone_nat_of_le_succ
    intro n
    have H : r n ^ 2 ≤ circleMaximum f (r n) := by simpa using ha _ (hRa.trans (base n))
    change r n ≤ (circleMaximum f)^[n+1] R
    rw [Function.iterate_succ_apply']
    change r n ≤ circleMaximum f (r n)
    nlinarith [base n, sq_nonneg (r n - 1)]
  let good (z : ℂ) := z ∈ Julia.julia f hf.continuous ∧ z ∈ Entire.fast f r ∧
    ∀ n : ℕ, B+1 < ‖f^[n] z‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖f^[n] z‖
  have above (M : ℝ) : ∃ z, M < ‖z‖ ∧ good z := by
    obtain ⟨L, hL⟩ := exists_nat_gt (M-R)
    obtain ⟨z, hj, hz⟩ := hJulia L
    have h0 : r L ≤ ‖z‖ := by simpa [r] using hz 0
    have high (n : ℕ) : r n ≤ ‖f^[n] z‖ := (mono (Nat.le_add_right n L)).trans (hz n)
    refine ⟨z, by linarith [(hr L).1], hj, ⟨0, fun n ↦ by simpa using high n⟩, fun n ↦
      ⟨hB.trans_le ((base n).trans (high n)), (hr n).2.trans (high n)⟩⟩
  obtain ⟨x, _, hx⟩ := above 0
  obtain ⟨y, hxy, hy⟩ := above ‖x‖
  obtain ⟨z, hyz, hz⟩ := above ‖y‖
  refine ⟨x, y, z, fun h ↦ hxy.ne (congrArg norm h), fun h ↦ (hxy.trans hyz).ne (congrArg norm h),
    fun h ↦ hyz.ne (congrArg norm h), ?_⟩
  intro w hw
  rcases (show w = x ∨ w = y ∨ w = z by simpa using hw) with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

/-- At any fixed admissible comparison radius, the same three targets belong to
the classical fast escaping set and to the Julia set. -/
theorem targets_of_julia_levels {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z)
    (juliaLevels : ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, z ∈ Julia.julia f hf.continuous ∧ ∀ n : ℕ,
      (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖) {R₀ : ℝ} (h₀ : 0 ≤ R₀) (B : ℝ) :
    ∃ p₁ p₂ p₃ : ℂ, p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      ∀ z ∈ ({p₁,p₂,p₃} : Set ℂ), z ∈ Julia.julia f hf.continuous ∧
        z ∈ Entire.fast f (fun n ↦ (circleMaximum f)^[n] R₀) ∧
        ∀ n : ℕ, B+1 < ‖f^[n] z‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖f^[n] z‖ := by
  obtain ⟨R, hR, hbase, hrad⟩ := ((target_triple_of_julia_levels hf hn juliaLevels B).and
    ((eventually_gt_atTop R₀).and (eventually_iterated_radii hf hn))).exists
  have bound (n : ℕ) : (circleMaximum f)^[n] R₀ ≤ (circleMaximum f)^[n] R := by
    have hnonneg (k : ℕ) : 0 ≤ (circleMaximum f)^[k] R₀ := by
      induction k with
      | zero => exact h₀
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨_, _, hmax⟩ := (isGreatest_circleMaximum ih hf.continuous.continuousOn).1
        exact hmax ▸ norm_nonneg _
    induction n with
    | zero => exact hbase.le
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨w, hw, hmax⟩ := (isGreatest_circleMaximum (hnonneg k) hf.continuous.continuousOn).1
      have hpos : 0 < (circleMaximum f)^[k] R := (Real.exp_pos _).trans_le (hrad k).2
      exact hmax ▸ norm_le_circleMaximum_disk hf hpos ((by simpa [Metric.mem_sphere] using hw :
        ‖w‖ = (circleMaximum f)^[k] R₀).trans_le ih)
  obtain ⟨x,y,z,hxy,hxz,hyz,hgood⟩ := hR
  refine ⟨x,y,z,hxy,hxz,hyz,?_⟩
  intro w hw
  obtain ⟨hj, ⟨L, hfast⟩, hlarge⟩ := hgood w hw
  exact ⟨hj, ⟨L, fun n ↦ (bound n).trans (hfast n)⟩, hlarge⟩

end Escaping.Fatou
