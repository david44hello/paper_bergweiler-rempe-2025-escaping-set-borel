/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingCharts
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Open finite images of nonconstant meromorphic iterates -/

@[expose] public section
namespace Escaping.MeroJulia

open Set Filter Metric Orbit PoleChasing
open scoped Topology OnePoint

variable {f : ℂ → Sphere}

/-- An open finite fiber of a meromorphic germ forces the whole plane map to be constant. -/
theorem constant_of_local (hf : SphericalMeromorphic f) {a c : ℂ}
    (h : ∀ᶠ z in 𝓝 a, f z = (c : Sphere)) : ∀ z, f z = (c : Sphere) := by
  let S := {z | f z = (c : Sphere)}
  have hs : IsClosed S := isClosed_eq hf.continuous continuous_const
  have hc : IsClosed (interior S) := by
    apply isClosed_of_closure_subset
    intro z hz
    have he : f z = (c : Sphere) := closure_minimal interior_subset hs hz
    rcases hf z with ⟨g, hg, hfg⟩ | hp
    · rcases hg.eventually_eq_or_eventually_ne (analyticAt_const (v := c)) with hg' | hg'
      · exact mem_interior_iff_mem_nhds.mpr ((hfg.and hg').mono fun _ hh =>
          hh.1.trans (congrArg OnePoint.some hh.2))
      · by_contra hnot
        have hex := (mem_closure_iff_frequently.mp hz).and_eventually
          (hfg.and (eventually_nhdsWithin_iff.mp hg'))
        obtain ⟨y, hy, hfy, hgy⟩ := hex.exists
        exact hgy (fun e => hnot (e ▸ hy)) (OnePoint.coe_injective (hfy.symm.trans (show y ∈ S from interior_subset hy)))
    · exact False.elim (OnePoint.coe_ne_infty c (he.symm.trans hp.1))
  have e := (show IsClopen (interior S) from ⟨hc,isOpen_interior⟩).eq_univ ⟨a, mem_interior_iff_mem_nhds.mpr h⟩
  exact fun z => (show z ∈ S from interior_subset (e.symm ▸ mem_univ z : z ∈ interior S))

/-- Finite images automatically discard the absorbing infinity value. -/
def finiteImage (f : ℂ → Sphere) (n : ℕ) (U : Set ℂ) : Set ℂ :=
  OnePoint.some ⁻¹' (atTime f n '' U)

theorem atTime_add_of_eq {z w : ℂ} {n : ℕ} (h : atTime f n z = (w : Sphere)) (k : ℕ) :
    atTime f (k + n) z = atTime f k w := by
  simpa only [atTime, Function.iterate_add_apply] using congrArg ((step f)^[k]) h

theorem finiteImage_open (hf : SphericalMeromorphic f) (hn : ¬ ∃ c : ℂ, ∀ z, f z = (c : Sphere))
    {U : Set ℂ} (hU : IsOpen U) (n : ℕ) : IsOpen (finiteImage f n U) := by
  have one {V : Set ℂ} (hV : IsOpen V) : IsOpen (OnePoint.some ⁻¹' (f '' V)) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨a, ha, he⟩
    rcases hf a with ⟨g, hg, hfg⟩ | hp
    · have hw := OnePoint.coe_injective (hfg.eq_of_nhds.symm.trans he)
      have hop := hg.eventually_constant_or_nhds_le_map_nhds.resolve_left (fun h =>
        hn ⟨g a, constant_of_local hf ((hfg.and h).mono fun _ hb =>
          hb.1.trans (congrArg OnePoint.some hb.2))⟩)
      rw [← hw]
      apply mem_of_superset (hop (image_mem_map (inter_mem (hV.mem_nhds ha) hfg : V ∩ {z | f z = (g z : Sphere)} ∈ 𝓝 a)))
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hv.1, hv.2⟩
    · exact False.elim (OnePoint.coe_ne_infty w (he.symm.trans hp.1))
  induction n with
  | zero =>
    have e : finiteImage f 0 U = U := by ext w; simp [finiteImage, atTime]
    rwa [e]
  | succ n ih =>
    have e : finiteImage f (n + 1) U = OnePoint.some ⁻¹' (f '' finiteImage f n U) := by
      ext w
      constructor
      · rintro ⟨a, ha, he⟩
        change (step f)^[n+1] (a : Sphere) = _ at he
        rw [Function.iterate_succ_apply'] at he
        change step f (atTime f n a) = _ at he
        rcases eq_or_ne (atTime f n a) ∞ with h | h
        · exact False.elim (OnePoint.coe_ne_infty w (by rw [h] at he; exact he.symm))
        · obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp h
          rw [← hv] at he
          exact ⟨v, ⟨a, ha, hv.symm⟩, he⟩
      · rintro ⟨v, ⟨a, ha, hv⟩, he⟩
        refine ⟨a,ha,?_⟩
        rw [show n+1=1+n by omega, atTime_add_of_eq hv]
        exact he
    rw [e]
    exact one ih

end Escaping.MeroJulia
