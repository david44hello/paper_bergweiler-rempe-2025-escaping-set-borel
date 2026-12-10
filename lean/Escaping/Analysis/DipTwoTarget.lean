/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipContraction
import Mathlib.Tactic

/-! # The two-target dip from the quantitative unit-disk estimate -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric
open scoped Topology

variable {F : ℕ → ℂ → ℂ} {q p₁ p₂ : ℂ} {δ B : ℝ} {W : Set ℂ}

/-- The paper's dyadic loss, starting at a sufficiently late iterate. -/
theorem eventually_safeRadius_loss (H : SchottkyLoss)
    (ho : ∀ t, IsOpen (safeSet F q δ B t))
    (hf : ∀ n, DifferentiableOn ℂ (F (n+1)) (ball q (safeRadius F q δ B n)))
    (hd : 0 < δ) (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖F t q‖)
    (hp : p₁ ≠ p₂) (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖) (hn : ¬ SafeHit F W B p₁ p₂)
    (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖F n q‖) :
    ∀ᶠ n : ℕ in atTop, 1 - safeRadius F q δ B (n+1) / safeRadius F q δ B n ≤
      2 * (Real.log (dipLevel p₁ p₂ B) + 100) / (2:ℝ)^(n+1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_normalized_growth (B := B) hp hg)
  filter_upwards [eventually_ge_atTop N] with n hnN
  obtain ⟨hbig, hlog⟩ := hN (n+1) (by omega)
  apply (safeRadius_schottky_on H ho hd hW hq hp h₁ h₂ hn n (hf n) hbig).trans
  apply div_le_div_of_nonneg_left _ (by positivity) (by linarith)
  have hA : 2 ≤ dipLevel p₁ p₂ B := le_max_right ..
  linarith [Real.log_nonneg (show 1 ≤ dipLevel p₁ p₂ B by linarith)]

/-- A summable relative loss on the maximal disks leaves one positive disk
on which every time is safe. -/
theorem common_disk_of_dyadic_loss (hd : 0 < δ) (ho : ∀ t, IsOpen (safeSet F q δ B t))
    (hq : ∀ t, B < ‖F t q‖) {C : ℝ} (hC : 0 ≤ C)
    (hloss : ∀ᶠ n : ℕ in atTop, 1 - safeRadius F q δ B (n+1) / safeRadius F q δ B n ≤
      C / (2:ℝ)^(n+1)) :
    ∃ b > (0:ℝ), ∀ z ∈ ball q b, ∀ t, B < ‖F t z‖ := by
  let r := safeRadius F q δ B
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hloss.and
    (hpow.eventually_ge_atTop (2*C)))
  let a := C / (2:ℝ)^(N+1)
  have ha : 0 ≤ a := div_nonneg hC (by positivity)
  have half : a ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(N+1))).mpr
    have hh : 2*C ≤ (2:ℝ)^N := (hN N le_rfl).2
    rw [pow_succ]
    linarith
  have pos (n) : 0 < r n := safeRadius_pos_of_open hd hq n (ho n)
  have shrink (j : ℕ) : 1-r (N+j+1)/r (N+j) ≤ a*(1/2:ℝ)^j := by
    apply (hN (N+j) (by omega)).1.trans
    change C / (2:ℝ)^(N+j+1) ≤ _
    rw [show N+j+1 = N+1+j by omega, pow_add]
    simp [a, div_eq_mul_inv, mul_comm, mul_left_comm]
  let b := r N * Real.exp (-(4*a))
  have hb : 0 < b := mul_pos (pos N) (Real.exp_pos _)
  refine ⟨b, hb, fun z hz t ↦ ?_⟩
  have lower : b ≤ r (N+t) := lower_geometric r N ha half pos shrink t
  have hs := ball_safeRadius_subset (F := F) (q := q) (δ := δ) (B := B) (N+t)
    (ball_subset_ball lower hz)
  exact hs.2 t (by omega)

/-- The analytic family need not satisfy a composition law. Only the growth at
the center and the elementary nonnormality test enter the nested-disk argument. -/
theorem safeHit_of_schottky (H : SchottkyLoss) (hf : ∀ t, Differentiable ℂ (F t))
    (hW : W ∈ 𝓝 q) (hq : ∀ t, B < ‖F t q‖) (hp : p₁ ≠ p₂)
    (h₁ : B < ‖p₁‖) (h₂ : B < ‖p₂‖)
    (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖F n q‖) (hj : EveryDiskDrops F q B) :
    SafeHit F W B p₁ p₂ := by
  by_contra hn
  obtain ⟨δ, hd, hcap, _⟩ := exists_initial_cap hW (isOpen_lt continuous_const (hf 0).continuous.norm) (hq 0)
  have hδ := ball_subset_closedBall.trans hcap
  have ho := safeSet_open (q := q) (δ := δ) (B := B) (fun n ↦ (hf n).continuous)
  have loss := eventually_safeRadius_loss H ho (fun n ↦ (hf _).differentiableOn)
    hd hδ hq hp h₁ h₂ hn hg
  have hA : 2 ≤ dipLevel p₁ p₂ B := le_max_right ..
  have hC : 0 ≤ 2 * (Real.log (dipLevel p₁ p₂ B) + 100) := by
    linarith [Real.log_nonneg (show 1 ≤ dipLevel p₁ p₂ B by linarith)]
  obtain ⟨b, hb, hs⟩ := common_disk_of_dyadic_loss hd ho hq hC loss
  obtain ⟨z, hz, t, ht⟩ := hj b hb
  exact ht.not_gt (hs z hz t)

end Escaping.Dip
