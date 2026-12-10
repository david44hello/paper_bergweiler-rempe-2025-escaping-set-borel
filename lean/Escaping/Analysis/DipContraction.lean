/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipRadii
public import Escaping.Analysis.DipBudget
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Quantitative contraction of the actual safe radii -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Metric Filter
open scoped Topology

/-- The analytic input, isolated so the disk argument applies to any proof
of the quantitative unit-disk estimate. -/
def SchottkyLoss : Prop := ∀ {g : ℂ → ℂ} {ζ : ℂ} {A : ℝ},
  DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) →
  ‖ζ‖ < 1 → 2 ≤ A → A < ‖g 0‖ → ‖g ζ‖ ≤ A →
  1 - ‖ζ‖ ≤ 2 * (Real.log A + 100) / (Real.log ‖g 0‖ + 100)

def normalize (p₁ p₂ w : ℂ) := (w - p₁) / (p₂ - p₁)
def dipLevel (p₁ p₂ : ℂ) (B : ℝ) := max ((B + ‖p₁‖) / ‖p₂-p₁‖) 2

def SafeHit (F : ℕ → ℂ → ℂ) (W : Set ℂ) (B : ℝ) (p₁ p₂ : ℂ) : Prop :=
  ∃ w ∈ W, ∃ n, (∀ t ≤ n, B < ‖F t w‖) ∧ (F n w = p₁ ∨ F n w = p₂)

variable {F : ℕ → ℂ → ℂ} {q p₁ p₂ : ℂ} {δ B : ℝ} {W : Set ℂ}

/-- The rescaled next map omits both punctures on the *previous* safe disk. -/
private theorem omit_of_no_hit (hW : ball q δ ⊆ W) (hp : p₁ ≠ p₂)
    (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖) (hn : ¬ SafeHit F W B p₁ p₂)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball q (safeRadius F q δ B n)) :
    normalize p₁ p₂ (F (n+1) z) ≠ 0 ∧ normalize p₁ p₂ (F (n+1) z) ≠ 1 := by
  have hs := ball_safeRadius_subset n hz
  have no (eq : F (n+1) z = p₁ ∨ F (n+1) z = p₂) : False := by
    apply hn
    refine ⟨z, hW hs.1, n+1, fun t ht ↦ ?_, eq⟩
    rcases Nat.lt_or_eq_of_le ht with hi | rfl
    · exact hs.2 t (Nat.le_of_lt_succ hi)
    · rcases eq with e | e
      · simpa [e] using h₁
      · simpa [e] using h₂
  have hd := sub_ne_zero.mpr hp.symm
  exact ⟨div_ne_zero (sub_ne_zero.mpr (fun e ↦ no (.inl e))) hd, fun e ↦
    no (.inr (sub_left_inj.mp ((div_eq_one_iff_eq hd).mp e)))⟩

/-- Contract even when two consecutive maximal radii coincide. -/
theorem safeRadius_schottky_on (H : SchottkyLoss)
    (ho : ∀ t, IsOpen (safeSet F q δ B t))
    (hd : 0 < δ) (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖F t q‖)
    (hp : p₁ ≠ p₂) (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖) (hn : ¬ SafeHit F W B p₁ p₂)
    (n : ℕ) (hf : DifferentiableOn ℂ (F (n+1)) (ball q (safeRadius F q δ B n)))
    (hbig : dipLevel p₁ p₂ B < ‖normalize p₁ p₂ (F (n+1) q)‖) :
    1 - safeRadius F q δ B (n+1) / safeRadius F q δ B n ≤
      2 * (Real.log (dipLevel p₁ p₂ B) + 100) / (Real.log ‖normalize p₁ p₂ (F (n+1) q)‖ + 100) := by
  let r := safeRadius F q δ B n
  have hr : 0 < r := safeRadius_pos_of_open hd hq n (ho n)
  have hA : 2 ≤ dipLevel p₁ p₂ B := le_max_right .. 
  rcases (safeRadius_antitone hd (Nat.le_succ n) : safeRadius F q δ B (n+1) ≤ r).lt_or_eq with hlt | he
  · obtain ⟨z, _, hez, hz⟩ := exists_drop_of_safeRadius_lt hd (ho _) hlt
    let g := fun x : ℂ ↦ normalize p₁ p₂ (F (n+1) (q + (r : ℂ)*x))
    let ζ := (z-q)/(r : ℂ)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have evalζ : g ζ = normalize p₁ p₂ (F (n+1) z) := by simp [g, ζ, mul_div_cancel₀ _ hr']
    have eval0 : g 0 = normalize p₁ p₂ (F (n+1) q) := by simp [g]
    have normζ : ‖ζ‖ = safeRadius F q δ B (n+1) / r := by
      simp [ζ, ← dist_eq_norm, hez, Complex.norm_real, abs_of_pos hr]
    have maps : MapsTo (fun x : ℂ ↦ q + (r:ℂ)*x) (ball 0 1) (ball q r) := by
      intro x hx
      have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
      simpa [mem_ball, dist_eq_norm, norm_mul, Complex.norm_real, abs_of_pos hr, r] using
        (mul_lt_of_lt_one_right hr hx')
    have dg : DifferentiableOn ℂ g (ball 0 1) :=
      ((hf.comp (((differentiable_const q).add ((differentiable_const (r:ℂ)).mul
        differentiable_id)).differentiableOn) maps).sub (differentiableOn_const p₁)).div_const _
    have homit : ∀ x ∈ ball (0 : ℂ) 1, g x ≠ 0 ∧ g x ≠ 1 :=
      fun _ hx ↦ omit_of_no_hit hW hp h₁ h₂ hn n (maps hx)
    have endBound : ‖g ζ‖ ≤ dipLevel p₁ p₂ B := by
      rw [evalζ, normalize, norm_div]
      apply le_trans _ (le_max_left ..)
      exact div_le_div_of_nonneg_right ((norm_sub_le ..).trans (add_le_add_left hz _)) (norm_nonneg _)
    have hs : ‖ζ‖ < 1 := by rw [normζ, div_lt_one hr]; exact hlt
    simpa [normζ, eval0, r] using H dg homit hs hA (eval0 ▸ hbig) endBound
  · rw [he, div_self hr.ne', sub_self]
    have hlog := Real.log_nonneg (show 1 ≤ dipLevel p₁ p₂ B by linarith)
    have hlog' := Real.log_nonneg (show 1 ≤ ‖normalize p₁ p₂ (F (n+1) q)‖ by linarith)
    positivity

/-- Entire-family specialization of the local contraction. -/
theorem safeRadius_schottky (H : SchottkyLoss) (hf : ∀ t, Differentiable ℂ (F t))
    (hd : 0 < δ) (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖F t q‖)
    (hp : p₁ ≠ p₂) (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖) (hn : ¬ SafeHit F W B p₁ p₂)
    (n : ℕ) (hbig : dipLevel p₁ p₂ B < ‖normalize p₁ p₂ (F (n+1) q)‖) :
    1 - safeRadius F q δ B (n+1) / safeRadius F q δ B n ≤
      2 * (Real.log (dipLevel p₁ p₂ B) + 100) / (Real.log ‖normalize p₁ p₂ (F (n+1) q)‖ + 100) :=
  safeRadius_schottky_on H (safeSet_open (fun t ↦ (hf t).continuous)) hd hW hq hp h₁ h₂ hn n
    (hf _).differentiableOn hbig

/-- The double exponential at the center absorbs both affine normalization
constants, uniformly for all sufficiently large times. -/
theorem eventually_normalized_growth (hp : p₁ ≠ p₂)
    (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖F n q‖) :
    ∀ᶠ n : ℕ in atTop, dipLevel p₁ p₂ B < ‖normalize p₁ p₂ (F n q)‖ ∧
      (2:ℝ)^n ≤ Real.log ‖normalize p₁ p₂ (F n q)‖ := by
  let D := ‖p₂ - p₁‖
  let A := dipLevel p₁ p₂ B
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hA : 2 ≤ A := le_max_right ..
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  have hE := Real.tendsto_exp_atTop.comp hpow
  filter_upwards [hE.eventually_ge_atTop (2 * ‖p₁‖), hE.eventually_ge_atTop (2*D*A)] with n h1 h2
  let E := Real.exp ((2:ℝ)^n)
  change 2*‖p₁‖ ≤ E at h1
  change 2*D*A ≤ E at h2
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (pow_pos (by norm_num) _)
  have hF : E*E ≤ ‖F n q‖ := by simpa [E, ← Real.exp_add, pow_succ, mul_two] using hg n
  have hsub : ‖F n q‖ - ‖p₁‖ ≤ ‖F n q - p₁‖ := norm_sub_norm_le ..
  have hAE : A * E ≤ ‖normalize p₁ p₂ (F n q)‖ := by
    rw [normalize, norm_div]
    apply (le_div_iff₀ hD).2
    nlinarith only [h1, mul_le_mul_of_nonneg_right h2 (show 0 ≤ E by linarith),
      mul_le_mul_of_nonneg_left hE1.le (show 0 ≤ E by linarith), hF, hsub]
  refine ⟨(lt_mul_of_one_lt_right (by linarith : 0 < A) hE1).trans_le hAE, ?_⟩
  calc
    _ = Real.log E := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (by linarith) ((le_mul_of_one_le_left (by linarith) (by linarith : 1 ≤ A)).trans hAE)

end Escaping.Dip
