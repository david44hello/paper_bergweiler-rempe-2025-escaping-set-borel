/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingJulia
public import Escaping.Analysis.DipSphere
import Mathlib.Topology.Maps.Proper.Basic

/-! # Restricting and pulling back normal families of live spherical iterates -/

@[expose] public section
noncomputable section
namespace Escaping.MeroJulia
open Set Filter Metric Orbit PoleChasing Dip ContinuousMap
open scoped Topology OnePoint

variable {f : ℂ → Sphere} {z w : ℂ} {U V : Set ℂ}

theorem mem_fatou_iff : z ∈ fatou f ↔ ∃ U : Set ℂ, z ∈ U ∧ IsOpen U ∧ U ⊆ live f ∧
    NormalIteratesOn f U := by
  change (∃ U, (IsOpen U ∧ U ⊆ live f ∧ NormalIteratesOn f U) ∧ z ∈ U) ↔ _
  grind

theorem normal_restrict (h : NormalIteratesOn f U) (hs : V ⊆ U) : NormalIteratesOn f V := by
  obtain ⟨F, hF, h⟩ := h
  let e : C(V,U) := ⟨Set.inclusion hs, continuous_inclusion _⟩
  refine ⟨fun n => (F n).comp e, fun n z => hF n (e z), fun u => ?_⟩
  obtain ⟨v,hv,g,hg⟩ := h u
  exact ⟨v,hv,g.comp e,(continuous_precomp e).continuousAt.tendsto.comp hg⟩

theorem time_succ_first (h : f z = (w : Sphere)) (n : ℕ) : atTime f (n+1) z = atTime f n w := by
  change (step f)^[n+1] (z : Sphere) = _
  rw [Function.iterate_succ_apply]
  change (step f)^[n] (f z) = _
  rw [h]
  rfl

theorem live_step_iff (h : f z = (w : Sphere)) : z ∈ live f ↔ w ∈ live f := by
  constructor
  · exact fun hz n => time_succ_first h n ▸ hz (n+1)
  · rintro hw (_ | n)
    · exact OnePoint.coe_ne_infty _
    · exact time_succ_first h n ▸ hw n

/-- Finite coordinates of live iterates form continuous spherical maps on any live subset. -/
def liveMap (hf : SphericalMeromorphic f) (hU : U ⊆ live f) (n : ℕ) : C(U,Sphere) :=
  ⟨fun z => atTime f n z, OnePoint.continuous_coe.comp
    (show Continuous (fun z : U => orbitValue f n z) from continuous_iff_continuousAt.mpr
      fun z => (analyticAt_orbitValue hf n (hU z.property n)).continuousAt.comp
        continuous_subtype_val.continuousAt) |>.congr (fun z => by
      obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp (hU z.property n)
      exact (congrArg OnePoint.some (orbitValue_of_eq hv.symm)).trans hv)⟩

theorem fatou_of_image (hf : SphericalMeromorphic f) (he : f z = (w : Sphere))
    (hw : w ∈ fatou f) : z ∈ fatou f := by
  obtain ⟨W,hwW,hW,hL,F,hF,hN⟩ := mem_fatou_iff.mp hw
  let V := f ⁻¹' (OnePoint.some '' W)
  have hV : IsOpen V := (OnePoint.isOpenMap_coe _ hW).preimage hf.continuous
  have hmap (v : V) : ∃ y : W, f v = (y.val : Sphere) := by
    obtain ⟨y,hy,hfy⟩ := v.property
    exact ⟨⟨y,hy⟩,hfy.symm⟩
  choose e ee using hmap
  have ec : Continuous e := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
    exact (hf.continuous.comp continuous_subtype_val).congr ee
  let E : C(V,W) := ⟨e,ec⟩
  have hVL : V ⊆ live f := fun x hx =>
    (live_step_iff (ee ⟨x,hx⟩)).mpr (hL (e ⟨x,hx⟩).property)
  let G := liveMap hf hVL
  refine mem_fatou_iff.mpr ⟨V,⟨w,hwW,he.symm⟩,hV,hVL,G,fun _ _ => rfl,fun u => ?_⟩
  by_cases hz : ∃ᶠ i in atTop, u i = 0
  · obtain ⟨v,hv,hzero⟩ := extraction_of_frequently_atTop hz
    exact ⟨v,hv,G 0,by simpa only [hzero] using (tendsto_const_nhds (x := G 0) (f := atTop))⟩
  obtain ⟨v,hv,g,hg⟩ := hN (fun i => u i - 1)
  refine ⟨v,hv,g.comp E,((continuous_precomp E).continuousAt.tendsto.comp hg).congr' ?_⟩
  filter_upwards [hv.tendsto_atTop.eventually (not_frequently.mp hz)] with i hi
  ext a
  change F (u (v i)-1) (e a) = atTime f (u (v i)) a
  rw [hF]
  conv_rhs => rw [show u (v i) = (u (v i)-1)+1 by omega]
  exact (time_succ_first (ee a) _).symm

theorem fatou_of_constant {c : ℂ} (hf : ∀ z, f z = (c : Sphere)) (x : ℂ) : x ∈ fatou f := by
  have hc (z : ℂ) (n : ℕ) : atTime f (n+1) z = c := by
    induction n generalizing z with
    | zero => exact hf z
    | succ n ih => exact (time_succ_first (hf z) _).trans (ih c)
  have hl : (univ : Set ℂ) ⊆ live f := by
    rintro z _ (_ | n)
    · exact OnePoint.coe_ne_infty _
    · exact hc z n ▸ OnePoint.coe_ne_infty _
  let G : ℕ → C((univ : Set ℂ),Sphere)
    | 0 => ⟨fun z => (z.val : Sphere),OnePoint.continuous_coe.comp continuous_subtype_val⟩
    | _+1 => ContinuousMap.const _ (c : Sphere)
  refine mem_fatou_iff.mpr ⟨univ,mem_univ _,isOpen_univ,hl,G,?_,fun u => ?_⟩
  · rintro (_|n) z
    · rfl
    · exact (hc z.val n).symm
  by_cases hz : ∃ᶠ i in atTop, u i = 0
  · obtain ⟨v,hv,hzero⟩ := extraction_of_frequently_atTop hz
    exact ⟨v,hv,G 0,by simpa only [hzero] using (tendsto_const_nhds (x := G 0) (f := atTop))⟩
  refine ⟨id,strictMono_id,G 1,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [not_frequently.mp hz] with i hi
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simp [hn,G]

end Escaping.MeroJulia
