/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Growth
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-! # Fast levels, eventual logarithmic comparison and backward propagation -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set Metric
open scoped Topology

/-- The closed level comparing time n + T with the n-th prescribed radius. -/
def level (f : ℂ → ℂ) (T : ℕ) (r : ℕ → ℝ) : Set ℂ :=
  {z | ∀ n, r n ≤ ‖f^[n+T] z‖}

theorem isClosed_level {f : ℂ → ℂ} (hf : Continuous f) (T : ℕ) (r : ℕ → ℝ) :
    IsClosed (level f T r) := by
  have h : level f T r = ⋂ n, {z | r n ≤ ‖f^[n+T] z‖} := by ext; simp [level]
  rw [h]
  exact isClosed_iInter fun _ ↦ isClosed_le continuous_const (hf.iterate _).norm

/-- The current orbit dominates a fixed reference sequence of logarithmic moduli
up to a multiplicative constant independent of the time. -/
def comparable (f : ℂ → ℂ) (T : ℕ) (a : ℕ → ℝ) : Set ℂ :=
  {z | ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, a n ≤ C * Real.log ‖f^[n+T] z‖}

theorem norm_le_circleMaximum_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) : ‖f w‖ ≤ circleMaximum f r := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 r) isBounded_ball hf.diffContOnCl
  · intro z hz
    apply (isGreatest_circleMaximum hr.le hf.continuous.continuousOn).2
    exact ⟨z, by simpa [frontier_ball _ hr.ne'] using hz, rfl⟩
  · simpa [closure_ball _ hr.ne', mem_closedBall] using hw

/-- One extra maximum-modulus iterate absorbs any fixed loss in log modulus.
The strict eventual bound propagates back through every earlier iterate. -/
theorem comparable_subset_level {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {r : ℕ → ℝ}
    (hr : ∀ n, 1 < r n) (ht : Tendsto r atTop atTop)
    (step : ∀ n, r (n+1) = circleMaximum f (r n)) (T : ℕ) :
    comparable f T (fun n ↦ Real.log (r (n+1))) ⊆ level f T r := by
  rintro z ⟨C, hC, hlog⟩
  have high := ht.eventually (eventually_rpow_le_circleMaximum_entire hf hn (C+1))
  have hev : ∀ᶠ n in atTop, r n < ‖f^[n+T] z‖ := by
    filter_upwards [hlog, high] with n hl hg
    rw [← step n] at hg
    have hpos := zero_lt_one.trans (hr n)
    have H := Real.log_le_log (Real.rpow_pos_of_pos hpos _) hg
    rw [Real.log_rpow hpos] at H
    have hlog' : Real.log (r n) < Real.log ‖f^[n+T] z‖ := by
      apply (mul_lt_mul_iff_right₀ hC).mp
      nlinarith [Real.log_pos (hr n)]
    exact lt_of_not_ge (fun h ↦ hlog'.not_ge (by
      by_cases hz : ‖f^[n+T] z‖ = 0
      · simp [hz, (Real.log_pos (hr n)).le]
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) h))
  have back (n : ℕ) (h : r (n+1) < ‖f^[n+1+T] z‖) : r n < ‖f^[n+T] z‖ := by
    by_contra! small
    rw [step, show n+1+T = (n+T)+1 by omega, Function.iterate_succ_apply'] at h
    exact h.not_ge (norm_le_circleMaximum_disk hf (zero_lt_one.trans (hr n)) small)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  intro n
  have aux (k : ℕ) : ∀ i, N ≤ i+k → r i < ‖f^[i+T] z‖ := by
    induction k with
    | zero => simpa using hN
    | succ k ih => intro i hi; exact back i (ih (i+1) (by omega))
  exact (aux N n (by omega)).le

end Escaping.Fatou
