/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Orbits
public import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.DiscreteSubset

/-! # Holomorphic charts for plane maps to the Riemann sphere -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Metric Filter Orbit
open scoped Topology OnePoint

/-- The reciprocal near a genuine pole extends holomorphically with an isolated zero. -/
def PoleChart (f : ℂ → Sphere) (a : ℂ) : Prop :=
  f a = ∞ ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = 0 ∧
    ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 ∧ f z = ((g z)⁻¹ : ℂ)

/-- A meromorphic map in the finite and reciprocal holomorphic charts of the sphere.
This presentation gives infinity its spherical value at every pole. -/
def SphericalMeromorphic (f : ℂ → Sphere) : Prop :=
  ∀ a, (∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝 a] fun z => (g z : Sphere)) ∨ PoleChart f a

def poles (f : ℂ → Sphere) : Set ℂ := f ⁻¹' {∞}

variable {f : ℂ → Sphere} {a : ℂ}

theorem SphericalMeromorphic.poleChart (hf : SphericalMeromorphic f) (ha : a ∈ poles f) :
    PoleChart f a := by
  rcases hf a with ⟨g, _, he⟩ | h
  · exact False.elim (OnePoint.coe_ne_infty _ (he.eq_of_nhds.symm.trans ha))
  · exact h

theorem PoleChart.continuousAt (h : PoleChart f a) : ContinuousAt f a := by
  obtain ⟨ha, g, hg, h0, he⟩ := h
  rw [continuousAt_iff_punctured_nhds, ha]
  have ht : Tendsto g (𝓝[≠] a) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0 ▸ hg.continuousAt.continuousWithinAt, he.mono fun _ hz => hz.1⟩
  have hi : Tendsto Inv.inv (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  exact (OnePoint.tendsto_coe_infty.comp (hi.comp ht)).congr'
    (he.mono fun _ hz => hz.2.symm)

theorem SphericalMeromorphic.continuous (hf : SphericalMeromorphic f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rcases hf a with ⟨g, hg, he⟩ | h
  · exact (OnePoint.continuous_coe.continuousAt.comp hg.continuousAt).congr_of_eventuallyEq he
  · exact h.continuousAt

theorem SphericalMeromorphic.discrete_poles (hf : SphericalMeromorphic f) : IsDiscrete (poles f) := by
  rw [isDiscrete_iff_nhdsNE]
  intro a ha
  obtain ⟨_, g, _, _, he⟩ := hf.poleChart ha
  apply inf_principal_eq_bot.mpr
  exact he.mono fun _ hz hin => OnePoint.coe_ne_infty _ (hz.2.symm.trans hin)

/-- Infinitely many isolated poles of a spherical meromorphic map have unbounded modulus. -/
theorem SphericalMeromorphic.exists_pole_gt (hf : SphericalMeromorphic f)
    (hinf : (poles f).Infinite) (R : ℝ) : ∃ a ∈ poles f, R < ‖a‖ := by
  by_contra! h
  have hc : IsClosed (poles f) := isClosed_singleton.preimage hf.continuous
  have hb : poles f ⊆ closedBall 0 R := fun a ha => mem_closedBall_zero_iff.mpr (h a ha)
  exact hinf ((isCompact_of_isClosed_isBounded hc (isBounded_closedBall.subset hb)).finite
    hf.discrete_poles)

/-- Every punctured neighborhood of a genuine pole covers a finite exterior. -/
theorem PoleChart.exterior (h : PoleChart f a) {U : Set ℂ} (hU : U ∈ 𝓝 a) :
    ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → ∃ z ∈ U, z ≠ a ∧ f z = (w : Sphere) := by
  obtain ⟨_, g, hg, h0, he⟩ := h
  have hnon : ¬ ∀ᶠ z in 𝓝 a, g z = g a := by
    intro hc
    obtain ⟨z, hz, hz'⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and he).exists
    exact hz'.1 (hz.trans h0)
  have hop := hg.eventually_constant_or_nhds_le_map_nhds.resolve_left hnon
  let V := U ∩ {z | z ≠ a → g z ≠ 0 ∧ f z = ((g z)⁻¹ : ℂ)}
  have hV : V ∈ 𝓝 a := inter_mem hU (eventually_nhdsWithin_iff.mp he)
  have hImg := hop (image_mem_map hV)
  rw [h0] at hImg
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hImg
  refine ⟨r⁻¹, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr).trans hw)
  have hw' : w⁻¹ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by
    rw [norm_inv]; exact inv_lt_of_inv_lt₀ hr hw)
  obtain ⟨z, hz, heq⟩ := hsub hw'
  have hza : z ≠ a := fun e => (inv_ne_zero hw0) (heq.symm.trans (e ▸ h0))
  refine ⟨z, hz.1, hza, ?_⟩
  simpa only [heq, inv_inv] using (hz.2 hza).2

end Escaping.PoleChasing
