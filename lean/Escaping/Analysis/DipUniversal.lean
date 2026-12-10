/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipMeromorphic
public import Escaping.Analysis.DipPicardSphere
public import Escaping.Analysis.DipNormality
public import Escaping.Dynamics.PoleChasingJulia
public import Escaping.Dynamics.PoleChasingMeromorphic
import Mathlib.Tactic

/-! # The universal meromorphic dip on the Julia set -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric Orbit PoleChasing
open scoped Topology OnePoint

/-- A common safe disk in the spherical orbit charts gives a live normal
neighborhood. Thus Julia membership forces the elementary disk test. -/
theorem everyDiskDrops_of_mem_julia {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    {q : ℂ} {B : ℝ} (hq : q ∈ PoleChasing.julia f) (hB : 0 < B) :
    EveryDiskDrops (orbitValue f) q B := by
  intro δ hd
  by_contra! h
  have large (n : ℕ) {z : ℂ} (hz : z ∈ ball q δ) := h z hz n
  have hv (n : ℕ) {z : ℂ} (hz : z ∈ ball q δ) : atTime f n z = (orbitValue f n z : Sphere) := by
    obtain ⟨v, hv, _⟩ := (orbitValue_large_iff hB.le n).mp (large n hz)
    rwa [orbitValue_of_eq hv]
  have hol (n : ℕ) : DifferentiableOn ℂ (orbitValue f n) (ball q δ) := fun z hz ↦
    (analyticAt_orbitValue hf n ((hv n hz) ▸ OnePoint.coe_ne_infty _)).differentiableAt.differentiableWithinAt
  obtain ⟨r, hr, hrd, M, hm, hM⟩ := normalDisk_of_avoids_ball hd hB hol (fun n z hz ↦ large n hz)
  let e : C(ball q r, closedBall q r) := ⟨Set.inclusion ball_subset_closedBall, continuous_inclusion _⟩
  apply hq
  refine mem_sUnion.mpr ⟨ball q r, ⟨isOpen_ball, ?_, ?_⟩, mem_ball_self hr⟩
  · intro z hz n
    rw [hv n (ball_subset_ball hrd.le hz)]
    exact OnePoint.coe_ne_infty _
  · refine ⟨fun n ↦ (M n).comp e, fun n z ↦ (hm n (e z)).trans (hv n (ball_subset_ball hrd.le z.2)).symm, ?_⟩
    intro u
    obtain ⟨v, hv', g, hg⟩ := hM u
    exact ⟨v, hv', g.comp e, (ContinuousMap.continuous_precomp e).continuousAt.tendsto.comp hg⟩

private theorem hits_of_three_members {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) {a b c : ℂ} {T : Set ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) : ExteriorHits f T := by
  intro M
  obtain ⟨z, hz, h | h | h⟩ := exterior_hits_three hf he hab hac hbc M
  · exact ⟨z, hz, a, ha, h⟩
  · exact ⟨z, hz, b, hb, h⟩
  · exact ⟨z, hz, c, hc, h⟩

/-- The frozen Schottky contraction on the actual prepole-guarded radii.
This estimate also applies to a center in the Fatou set. -/
theorem three_target_safeRadius_loss {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) {q a b c : ℂ} {B δ : ℝ} {W T : Set ℂ}
    (hB : 0 ≤ B) (hd : 0 < δ) (hW : ball q δ ⊆ W) (hq : ∀ t, B < ‖orbitValue f t q‖)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hT : ∀ p ∈ T, B < ‖p‖) (hn : ¬ OrbitHit f W B T)
    (hg : ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖orbitValue f n q‖) :
    ∀ᶠ n : ℕ in atTop, 1 - safeRadius (orbitValue f) q δ B (n+1) / safeRadius (orbitValue f) q δ B n ≤
      2 * (Real.log (dipLevel a b B) + 100) / (2:ℝ)^(n+1) :=
  meromorphic_safeRadius_loss hf hB hd hW hq hab ha hb hT
    (hits_of_three_members hf he hab hac hbc ha hb hc) hn hg

/-- Three-target dip for an essential singularity at infinity. The targets only
need to lie outside the threshold. No assumptions on their subsequent orbits
enter this conclusion. -/
theorem universal_meromorphic_dip {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) {q a b c : ℂ} {B : ℝ} {W : Set ℂ} (hW : W ∈ 𝓝 q)
    (hB : 0 < B) (hj : q ∈ PoleChasing.julia f)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : B < ‖a‖) (hb : B < ‖b‖) (hc : B < ‖c‖)
    (hq : ∀ n, ∃ v : ℂ, atTime f n q = v ∧ B < ‖v‖ ∧ Real.exp (2^(n+1) : ℝ) ≤ ‖v‖) :
    ∃ z ∈ W, ∃ n : ℕ, (∀ t ≤ n, ∃ w : ℂ, atTime f t z = w ∧ B < ‖w‖) ∧
      (atTime f n z = (a : Sphere) ∨ atTime f n z = (b : Sphere) ∨ atTime f n z = (c : Sphere)) := by
  let T : Set ℂ := {p | p = a ∨ p = b ∨ p = c}
  have ht : ∀ p ∈ T, B < ‖p‖ := by
    rintro p (rfl | rfl | rfl)
    assumption'
  have extHits : ExteriorHits f T := hits_of_three_members hf he hab hac hbc
    (Or.inl rfl) (Or.inr (.inl rfl)) (Or.inr (.inr rfl))
  choose v hv hsafe hg using hq
  have eq (n) := orbitValue_of_eq (hv n)
  obtain ⟨z, hz, n, hs, p, hp, heq⟩ := meromorphic_dip_of_exteriorHits hf hB.le hW
    (fun n ↦ (eq n) ▸ hsafe n) hab (show a ∈ T from Or.inl rfl) (show b ∈ T from Or.inr (.inl rfl))
    ht extHits (fun n ↦ (eq n) ▸ hg n) (everyDiskDrops_of_mem_julia hf hj hB)
  exact ⟨z, hz, n, hs, hp.elim (fun e ↦ .inl (e ▸ heq)) (fun h ↦ .inr
    (h.elim (fun e ↦ .inl (e ▸ heq)) (fun e ↦ .inr (e ▸ heq))))⟩

/-- Frozen radii and growth constants for a mathlib meromorphic function with its
canonical spherical values. The conclusion includes the prepole guard at every time. -/
theorem meromorphic_three_target_dip {g : ℂ → ℂ} (hmer : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {q a b c : ℂ} {R : ℝ} {W : Set ℂ}
    (hR : 0 < R) (hW : W ∈ 𝓝 q) (hj : q ∈ PoleChasing.julia (sphericalValue g))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : R+1 < ‖a‖) (hb : R+1 < ‖b‖) (hc : R+1 < ‖c‖)
    (hq : ∀ n, ∃ v : ℂ, atTime (sphericalValue g) n q = v ∧
      max (2 * (max (max ‖a‖ ‖b‖) ‖c‖ + 2)) (Real.exp (2^(n+1) : ℝ)) ≤ ‖v‖) :
    ∃ z ∈ W, ∃ n : ℕ, (∀ t ≤ n, ∃ w : ℂ, atTime (sphericalValue g) t z = w ∧ R+1/2 < ‖w‖) ∧
      (atTime (sphericalValue g) n z = (a : Sphere) ∨ atTime (sphericalValue g) n z = (b : Sphere) ∨
        atTime (sphericalValue g) n z = (c : Sphere)) := by
  apply universal_meromorphic_dip (sphericalMeromorphic_of_meromorphicOn hmer) he hW
    (by linarith) hj hab hac hbc (by linarith) (by linarith) (by linarith)
  intro n
  obtain ⟨v, hv, hvbig⟩ := hq n
  refine ⟨v, hv, ?_, (le_max_right ..).trans hvbig⟩
  have := (le_max_left ..).trans hvbig
  linarith [le_max_left ‖a‖ ‖b‖, le_max_left (max ‖a‖ ‖b‖) ‖c‖, norm_nonneg a]

end Escaping.Dip
