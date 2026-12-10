/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingCharts
public import Mathlib.Analysis.Meromorphic.NormalForm

/-! # Canonical spherical values for mathlib meromorphic functions -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Filter Orbit
open scoped Topology OnePoint

/-- Replace the arbitrary values allowed by mathlib at isolated exceptional points by their
finite continuation at removable singularities and by infinity at negative-order poles. -/
noncomputable def sphericalValue (g : ℂ → ℂ) (a : ℂ) : Sphere :=
  if meromorphicOrderAt g a < 0 then ∞ else (toMeromorphicNFAt g a a : ℂ)

theorem poles_sphericalValue (g : ℂ → ℂ) :
    poles (sphericalValue g) = {a | meromorphicOrderAt g a < 0} := by
  ext a
  by_cases h : meromorphicOrderAt g a < 0 <;> simp [poles, sphericalValue, h]

/-- Every globally meromorphic function supplies the two holomorphic sphere charts, including
the exterior-covering chart at every pole, with no extra analytic or dynamical hypotheses. -/
theorem sphericalMeromorphic_of_meromorphicOn {g : ℂ → ℂ} (hg : MeromorphicOn g univ) :
    SphericalMeromorphic (sphericalValue g) := by
  intro a
  have ha := hg a (mem_univ a)
  have hnear : ∀ᶠ z in 𝓝[≠] a, AnalyticAt ℂ g z := by
    simpa only [← compl_eq_univ_sdiff] using hg.eventually_analyticAt (mem_univ a)
  have hfinite : sphericalValue g =ᶠ[𝓝[≠] a] fun z => (g z : Sphere) := by
    filter_upwards [hnear] with z hz
    simp [sphericalValue, hz.meromorphicOrderAt_nonneg.not_gt, toMeromorphicNFAt_eq_self.mpr hz.meromorphicNFAt]
  by_cases hneg : meromorphicOrderAt g a < 0
  · right
    have hpos : 0 < meromorphicOrderAt g⁻¹ a := by
      rw [meromorphicOrderAt_inv]
      generalize meromorphicOrderAt g a = t at hneg ⊢
      lift t to ℤ using hneg.ne_top with k
      exact WithTop.coe_pos.mpr (neg_pos.mpr (WithTop.coe_lt_zero.mp hneg))
    let h := toMeromorphicNFAt g⁻¹ a
    have hh : AnalyticAt ℂ h a := ha.inv.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hpos.le
    refine ⟨by simp [sphericalValue, hneg], h, hh, toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hpos.ne', ?_⟩
    have hn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero ha).mp hneg.ne_top
    filter_upwards [ha.inv.eq_nhdsNE_toMeromorphicNFAt, hfinite, hn] with z he hz hnz
    change (g z)⁻¹ = h z at he
    simpa [← he, hnz] using And.intro (inv_ne_zero hnz) hz
  · left
    refine ⟨toMeromorphicNFAt g a,
      ha.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (le_of_not_gt hneg), ?_⟩
    apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
    · filter_upwards [hfinite, ha.eq_nhdsNE_toMeromorphicNFAt] with z hz he
      exact hz.trans (congrArg OnePoint.some he)
    · simp [sphericalValue, hneg]

end Escaping.PoleChasing
