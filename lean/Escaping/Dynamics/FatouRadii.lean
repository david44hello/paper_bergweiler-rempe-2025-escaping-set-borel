/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Growth
import Mathlib.Tactic

/-! # Iterated admissible radii and the double-exponential escape bound -/

@[expose] public section
noncomputable section
namespace Escaping.Fatou
open Filter Set

/-- On a final ray the actual maximum-modulus iterates dominate both the
initial radius plus elapsed time and the double-exponential escape rate. -/
theorem eventually_iterated_radii {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, R + n ≤ (circleMaximum f)^[n] R ∧
      Real.exp (2^(n+1) : ℝ) ≤ (circleMaximum f)^[n] R := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_rpow_le_circleMaximum_entire hf hn 2)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (Real.exp 2)] with R hRa hR hRe
  intro n
  induction n with
  | zero => simpa using hRe
  | succ n ih =>
    have hlarge : R ≤ (circleMaximum f)^[n] R := by linarith [ih.1, Nat.cast_nonneg (α := ℝ) n]
    have hsq : ((circleMaximum f)^[n] R)^2 ≤ circleMaximum f ((circleMaximum f)^[n] R) := by
      simpa using ha _ (hRa.trans hlarge)
    rw [Function.iterate_succ_apply']
    constructor
    · push_cast
      nlinarith [ih.1, mul_nonneg (by linarith : 0 ≤ (circleMaximum f)^[n] R - 2)
        (by linarith : 0 ≤ (circleMaximum f)^[n] R)]
    · rw [pow_succ (2 : ℝ) (n+1), mul_two, Real.exp_add, ← sq]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le ih.2 2).trans hsq

end Escaping.Fatou
