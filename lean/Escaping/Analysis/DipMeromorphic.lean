/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipSphere
public import Escaping.Analysis.DipTwoTarget
public import Escaping.Analysis.Schottky
import Mathlib.Tactic

/-! # The meromorphic dip reduction with an explicit exterior target hypothesis -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric Orbit PoleChasing
open scoped Topology OnePoint

/-- A safe orbit segment ending at a target. Every time is explicitly finite. -/
def OrbitHit (f : ℂ → Sphere) (W : Set ℂ) (B : ℝ) (T : Set ℂ) : Prop :=
  ∃ z ∈ W, ∃ n : ℕ, (∀ t ≤ n, ∃ w : ℂ, atTime f t z = w ∧ B < ‖w‖) ∧
    ∃ p ∈ T, atTime f n z = (p : Sphere)

/-- The precise consequence of meromorphic Great Picard used to eliminate poles. -/
def ExteriorHits (f : ℂ → Sphere) (T : Set ℂ) : Prop :=
  ∀ M : ℝ, ∃ u : ℂ, M < ‖u‖ ∧ ∃ p ∈ T, f u = (p : Sphere)

variable {f : ℂ → Sphere} {q p₁ p₂ : ℂ} {δ B : ℝ} {W T : Set ℂ}

private theorem coe_orbitValue_of_large (hB : 0 ≤ B) {n : ℕ} {z : ℂ}
    (h : B < ‖orbitValue f n z‖) : atTime f n z = (orbitValue f n z : Sphere) := by
  obtain ⟨w, hw, _⟩ := (orbitValue_large_iff hB n).mp h
  rwa [orbitValue_of_eq hw]

/-- If a pole appeared at the next time, open mapping of the preceding iterate
and the exterior of that pole would pull a target back in two steps. -/
theorem pole_free_next (hf : SphericalMeromorphic f) (hB : 0 ≤ B) (hd : 0 < δ)
    (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖orbitValue f t q‖)
    (hT : ∀ p ∈ T, B < ‖p‖) (hext : ExteriorHits f T) (hn : ¬ OrbitHit f W B T)
    (n : ℕ) : ∀ z ∈ ball q (safeRadius (orbitValue f) q δ B n), atTime f (n+1) z ≠ ∞ := by
  let U := ball q (safeRadius (orbitValue f) q δ B n)
  let g := orbitValue f n
  have safe {x : ℂ} (hx : x ∈ U) := ball_safeRadius_subset n hx
  have chart {x : ℂ} (hx : x ∈ U) : atTime f n x = (g x : Sphere) :=
    coe_orbitValue_of_large hB ((safe hx).2 n le_rfl)
  have analytic : AnalyticOnNhd ℂ g U := fun x hx ↦
    analyticAt_orbitValue hf n ((chart hx) ▸ OnePoint.coe_ne_infty _)
  have qin : q ∈ U := mem_ball_self (safeRadius_pos_of_open hd hq n (orbit_safeSet_open hf.continuous hB n))
  intro z hz pole
  have hpole : f (g z) = ∞ := (atTime_succ_of_eq (chart hz)).symm.trans pole
  have hopen : IsOpen (g '' U) := by
    rcases analytic.is_constant_or_isOpen (convex_ball ..).isPreconnected with ⟨v, hv⟩ | hop
    · have eq : g q = g z := (hv q qin).trans (hv z hz).symm
      have bad := ((atTime_succ_of_eq (chart qin)).trans (congrArg f eq)).trans hpole
      exact False.elim (OnePoint.coe_ne_infty _ ((coe_orbitValue_of_large hB (hq (n+1))).symm.trans bad))
    · exact hop U Subset.rfl isOpen_ball
  obtain ⟨M, hM⟩ := (hf.poleChart hpole).exterior (hopen.mem_nhds (mem_image_of_mem g hz))
  obtain ⟨u, hu, p, hp, hfu⟩ := hext (max M B)
  obtain ⟨v, ⟨w, hw, hgw⟩, _, hvu⟩ := hM u ((le_max_left ..).trans_lt hu)
  have g1 : atTime f (n+1) w = (u : Sphere) :=
    (atTime_succ_of_eq (chart hw)).trans ((congrArg f hgw).trans hvu)
  have g2 : atTime f (n+2) w = (p : Sphere) := (atTime_succ_of_eq g1).trans hfu
  apply hn
  refine ⟨w, hW (safe hw).1, n+2, fun t ht ↦ ?_, p, hp, g2⟩
  by_cases htn : t ≤ n
  · exact (orbitValue_large_iff hB _).mp ((safe hw).2 t htn)
  · rcases (show t = n+1 ∨ t = n+2 by omega) with rfl | rfl
    · exact ⟨u, g1, (le_max_right ..).trans_lt hu⟩
    · exact ⟨p, g2, hT p hp⟩

/-- The actual guarded meromorphic radii satisfy the frozen dyadic contraction
when the targets meet every exterior image and a safe target landing is absent. -/
theorem meromorphic_safeRadius_loss (hf : SphericalMeromorphic f) (hB : 0 ≤ B) (hd : 0 < δ)
    (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖orbitValue f t q‖)
    (hp : p₁ ≠ p₂) (h₁ : p₁ ∈ T) (h₂ : p₂ ∈ T) (hT : ∀ p ∈ T, B < ‖p‖)
    (hext : ExteriorHits f T) (hn : ¬ OrbitHit f W B T)
    (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖orbitValue f n q‖) :
    ∀ᶠ n : ℕ in atTop, 1 - safeRadius (orbitValue f) q δ B (n+1) / safeRadius (orbitValue f) q δ B n ≤
      2 * (Real.log (dipLevel p₁ p₂ B) + 100) / (2:ℝ)^(n+1) := by
  apply eventually_safeRadius_loss (fun dg om hζ hA h0 h1 ↦ (schottky_distance dg om hζ hA h0 h1).2)
    (orbit_safeSet_open hf.continuous hB) _ hd hW hq hp (hT _ h₁) (hT _ h₂) _ hg
  · intro n z hz
    exact (analyticAt_orbitValue hf _ (pole_free_next hf hB hd hW hq hT hext hn n z hz)).differentiableAt.differentiableWithinAt
  · rintro ⟨w, hw, n, hs, hit⟩
    apply hn
    refine ⟨w, hw, n, fun t ht ↦ (orbitValue_large_iff hB _).mp (hs t ht), orbitValue f n w, ?_,
      coe_orbitValue_of_large hB (hs n le_rfl)⟩
    exact hit.elim (fun h ↦ h ▸ h₁) (fun h ↦ h ▸ h₂)

/-- A meromorphic dip with the two dynamical inputs stated explicitly. A
stopped orbit also witnesses failure of a common positive safe disk. -/
theorem meromorphic_dip_of_exteriorHits (hf : SphericalMeromorphic f) (hB : 0 ≤ B)
    (hW : W ∈ 𝓝 q) (hq : ∀ t, B < ‖orbitValue f t q‖)
    (hp : p₁ ≠ p₂) (h₁ : p₁ ∈ T) (h₂ : p₂ ∈ T) (hT : ∀ p ∈ T, B < ‖p‖)
    (hext : ExteriorHits f T) (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖orbitValue f n q‖)
    (hj : EveryDiskDrops (orbitValue f) q B) : OrbitHit f W B T := by
  by_contra hn
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp hW
  have loss := meromorphic_safeRadius_loss hf hB hd hδ hq hp h₁ h₂ hT hext hn hg
  have hA : 2 ≤ dipLevel p₁ p₂ B := le_max_right ..
  have hC : 0 ≤ 2 * (Real.log (dipLevel p₁ p₂ B) + 100) := by
    linarith [Real.log_nonneg (show 1 ≤ dipLevel p₁ p₂ B by linarith)]
  obtain ⟨b, hb, hs⟩ := common_disk_of_dyadic_loss hd (orbit_safeSet_open hf.continuous hB) hq hC loss
  obtain ⟨z, hz, t, ht⟩ := hj b hb
  exact ht.not_gt (hs z hz t)

end Escaping.Dip
