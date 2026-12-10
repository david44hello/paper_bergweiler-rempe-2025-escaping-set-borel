/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipPicard
public import Escaping.Analysis.DipSphere
import Mathlib.Tactic

/-! # Three finite targets at a meromorphic essential singularity at infinity -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric Orbit PoleChasing
open scoped Topology OnePoint

/-- Reciprocal chart centered at a finite omitted point, regular even at poles. -/
private def reciprocalChart (a : ℂ) (v : Sphere) := v.elim 0 (fun w ↦ (w-a)⁻¹)

private theorem analyticAt_reciprocalChart {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    {z a : ℂ} (ha : f z ≠ (a : Sphere)) : AnalyticAt ℂ (fun x ↦ reciprocalChart a (f x)) z := by
  rcases hf z with ⟨g, hg, eq⟩ | ⟨hp, g, hg, h0, near⟩
  · have hn : g z ≠ a := fun e ↦ ha (eq.eq_of_nhds.trans (congrArg OnePoint.some e))
    exact ((hg.sub analyticAt_const).inv (sub_ne_zero.mpr hn)).congr (eq.mono fun x hx ↦ by
      simp [hx, reciprocalChart])
  · have hd : AnalyticAt ℂ (fun x ↦ g x / (1-a*g x)) z :=
      hg.div (analyticAt_const.sub (analyticAt_const.mul hg)) (by simp [h0])
    apply hd.congr
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [near] with x hx
      simp only [hx.2, reciprocalChart, OnePoint.elim_some]
      by_cases h : 1-a*g x = 0
      · have e : (g x)⁻¹-a = 0 := by
          field_simp [hx.1]
          linear_combination h
        simp [h, e]
      · have e : (g x)⁻¹-a ≠ 0 := by
          intro e
          apply h
          rw [← sub_eq_zero.mp e]
          simp [hx.1]
        field_simp [hx.1, h, e]
    · simp [hp, h0, reciprocalChart]

/-- Essentiality is stated for the complex coordinate at infinity in the
inverted variable. A pole takes coordinate zero at its isolated point. -/
def EssentialAtInfinity (f : ℂ → Sphere) : Prop :=
  ¬ MeromorphicAt (fun z : ℂ ↦ (f z⁻¹).elim 0 id) 0

/-- Meromorphic Great Picard in the exterior form used by the pole killer. -/
theorem exterior_hits_three {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (M : ℝ) : ∃ z : ℂ, M < ‖z‖ ∧ (f z = (a : Sphere) ∨ f z = (b : Sphere) ∨ f z = (c : Sphere)) := by
  by_contra! hn
  let u := fun z ↦ reciprocalChart c (f z)
  let A := (a-c)⁻¹
  let B := (b-c)⁻¹
  have hAB : A ≠ B := fun h ↦ hab (sub_left_inj.mp (inv_injective h))
  have hden : B-A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have du : DifferentiableOn ℂ u {z | M < ‖z‖} := fun z hz ↦
    (analyticAt_reciprocalChart hf (hn z hz).2.2).differentiableAt.differentiableWithinAt
  let g := fun z ↦ (u z-A)/(B-A)
  have dg : DifferentiableOn ℂ g {z | M < ‖z‖} := (du.sub (differentiableOn_const A)).div_const _
  have om (z : ℂ) (hz : M < ‖z‖) : g z ≠ 0 ∧ g z ≠ 1 := by
    have H {p : ℂ} (hp : p ≠ c) (hnp : f z ≠ (p : Sphere)) : u z ≠ (p-c)⁻¹ := by
      rcases eq_or_ne (f z) ∞ with h | h
      · simpa [u, reciprocalChart, h] using (inv_ne_zero (sub_ne_zero.mpr hp)).symm
      · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h
        intro heq
        have hvp : v = p := by simpa [u, reciprocalChart, ← hv] using heq
        exact hnp (hv.symm.trans (congrArg OnePoint.some hvp))
    exact ⟨div_ne_zero (sub_ne_zero.mpr (H hac (hn z hz).1)) hden,
      fun e ↦ H hbc (hn z hz).2.1 (sub_left_inj.mp ((div_eq_one_iff_eq hden).mp e))⟩
  have mg := meromorphicAt_infty_of_omit_zero_one dg om
  have mu : MeromorphicAt (fun z : ℂ ↦ u z⁻¹) 0 := by
    apply ((mg.mul (MeromorphicAt.const (B-A) 0)).add (MeromorphicAt.const A 0)).congr
    exact .of_forall fun z ↦ by simp [g, hden]
  apply he
  apply (mu.inv.add ((MeromorphicAt.const c 0).mul (mu.div mu))).congr
  have far : ∀ᶠ z : ℂ in 𝓝[≠] 0, M < ‖z⁻¹‖ := tendsto_norm_inv_nhdsNE_zero_atTop.eventually_gt_atTop M
  filter_upwards [far] with z hz
  change (u z⁻¹)⁻¹ + c * (u z⁻¹ / u z⁻¹) = _
  rcases eq_or_ne (f z⁻¹) ∞ with h | h
  · simp [u, reciprocalChart, h]
  · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h
    have hvc : v ≠ c := fun e ↦ (hn _ hz).2.2 (hv.symm.trans (congrArg OnePoint.some e))
    simp [u, reciprocalChart, ← hv, sub_ne_zero.mpr hvc]

end Escaping.Dip
