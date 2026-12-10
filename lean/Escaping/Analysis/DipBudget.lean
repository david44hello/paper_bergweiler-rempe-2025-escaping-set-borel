/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! # Quantitative lower bounds for the meromorphic dip radii -/

@[expose] public section
namespace Escaping.Dip
open Finset Filter
open scoped Topology

theorem exp_neg_two_le_one_sub {x : ℝ} (hx : 0 ≤ x) (half : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by linarith),inv_le_iff_one_le_mul₀ (by linarith)]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (by linarith : 0 ≤ 1-x)
  nlinarith [mul_nonneg hx (by linarith : 0 ≤ 1-2*x)]

/-- Finite relative losses, each at most one half, give an exponential
lower bound at every depth. The indexing starts at an arbitrary radius. -/
theorem lower_of_losses (r loss : ℕ → ℝ) (start : ℕ) (pos : ∀ n, 0 < r n)
    (hl : ∀ j, 0 ≤ loss j ∧ loss j ≤ 1/2)
    (shrink : ∀ j, 1 - r (start+j+1)/r (start+j) ≤ loss j) (k : ℕ) :
    r start * Real.exp (-(2*∑ j ∈ range k, loss j)) ≤ r (start+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ratio : 1-loss k ≤ r (start+k+1)/r (start+k) := by linarith [shrink k]
    have step := (le_div_iff₀ (pos _)).mp ratio
    rw [sum_range_succ,mul_add,neg_add,Real.exp_add,← mul_assoc]
    calc
      _ ≤ r (start+k)*Real.exp (-(2*loss k)) := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ ≤ r (start+k)*(1-loss k) := mul_le_mul_of_nonneg_left
        (exp_neg_two_le_one_sub (hl k).1 (hl k).2) (pos _).le
      _ ≤ _ := by simpa only [mul_comm,Nat.add_assoc] using step

/-- With loss at most a/2^j, the radii stay uniformly above
r₀ exp(-4a). This is the contradiction in the last step of the dip lemma. -/
theorem lower_geometric (r : ℕ → ℝ) (start : ℕ) {a : ℝ} (ha : 0 ≤ a) (half : a ≤ 1/2)
    (pos : ∀ n, 0 < r n)
    (shrink : ∀ j, 1-r (start+j+1)/r (start+j) ≤ a*(1/2:ℝ)^j) (k : ℕ) :
    r start * Real.exp (-(4*a)) ≤ r (start+k) := by
  refine le_trans ?_ (lower_of_losses r _ start pos (fun j => ⟨mul_nonneg ha (by positivity),?_⟩) shrink k)
  · apply mul_le_mul_of_nonneg_left _ (pos _).le
    apply Real.exp_le_exp.mpr
    rw [← mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (sum_geometric_two_le k) ha]
  · exact (mul_le_of_le_one_right ha (pow_le_one₀ (by norm_num) (by norm_num))).trans half

end Escaping.Dip
