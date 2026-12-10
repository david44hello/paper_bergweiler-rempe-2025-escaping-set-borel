/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipNormality
import Mathlib.Topology.Maps.Proper.Basic

/-! # The Julia set and invariance of spherical normality for entire dynamics -/

@[expose] public section
noncomputable section
namespace Escaping.Julia
open Set Filter Metric Topology ContinuousMap
open scoped OnePoint

abbrev orbitMap (f : ℂ → ℂ) (hf : Continuous f) (q : ℂ) (r : ℝ) (n : ℕ) :
    C(closedBall q r, OnePoint ℂ) :=
  ⟨fun z => (f^[n] z.val : ℂ), OnePoint.continuous_coe.comp ((hf.iterate n).comp continuous_subtype_val)⟩

def normal (f : ℂ → ℂ) (hf : Continuous f) (z : ℂ) := Dip.SphericallyNormalAt (fun n => f^[n]) (fun n => hf.iterate n) z

def julia (f : ℂ → ℂ) (hf : Continuous f) : Set ℂ := {z | ¬ normal f hf z}

private theorem restrict_normal {f : ℂ → ℂ} {hf : Continuous f} {z : ℂ} {r : ℝ}
    (good : ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(closedBall z r, OnePoint ℂ),
      Tendsto (fun n => orbitMap f hf z r (u (v n))) atTop (𝓝 g))
    {x : ℂ} {s : ℝ} (hs : 0<s) (sub : closedBall x s ⊆ closedBall z r) : normal f hf x := by
  let e : C(closedBall x s,closedBall z r) := ⟨Set.inclusion sub,continuous_inclusion sub⟩
  refine ⟨s,hs,fun u => ?_⟩
  obtain ⟨v,hv,g,hg⟩ := good u
  exact ⟨v,hv,g.comp e,(continuous_precomp e).continuousAt.tendsto.comp hg⟩

theorem isClosed_julia (f : ℂ → ℂ) (hf : Continuous f) : IsClosed (julia f hf) := by
  have op : IsOpen {z | normal f hf z} := by
    apply isOpen_iff.mpr
    rintro z ⟨r,hr,good⟩
    refine ⟨r,hr,fun x hx => ?_⟩
    have hdist : dist x z < r := hx
    apply restrict_normal (hf := hf) good (show 0 < (r-dist x z)/2 by linarith)
    intro y hy
    change dist y x ≤ _ at hy
    change dist y z ≤ _
    linarith [dist_triangle y x z]
  exact op.isClosed_compl

theorem normal_of_image {f : ℂ → ℂ} (hf : Continuous f) {z : ℂ} (hn : normal f hf (f z)) :
    normal f hf z := by
  obtain ⟨r,hr,good⟩ := hn
  obtain ⟨s,hs,map⟩ := Metric.continuousAt_iff.mp hf.continuousAt r hr
  let D := closedBall z (s/2)
  let e : C(D,closedBall (f z) r) :=
    ⟨fun a => ⟨f a.val, (map (show dist a.val z < s from
      lt_of_le_of_lt a.property (by linarith))).le⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨s/2,by positivity,fun u => ?_⟩
  by_cases hz : ∃ᶠ i in atTop, u i = 0
  · obtain ⟨v,hv,hzero⟩ := extraction_of_frequently_atTop hz
    refine ⟨v,hv,orbitMap f hf z (s/2) 0,?_⟩
    simpa only [hzero] using (tendsto_const_nhds (x := orbitMap f hf z (s/2) 0) (f := atTop))
  obtain ⟨v,hv,g,hg⟩ := good (fun i => u i - 1)
  refine ⟨v,hv,g.comp e,?_⟩
  have hcomp := (continuous_precomp e).continuousAt.tendsto.comp hg
  apply hcomp.congr'
  filter_upwards [hv.tendsto_atTop.eventually (not_frequently.mp hz)] with i hi
  ext a
  have ed : u (v i) = (u (v i)-1)+1 := by omega
  change ((f^[u (v i)-1] (f a.val) : ℂ) : OnePoint ℂ) = (f^[u (v i)] a.val : ℂ)
  conv_rhs => rw [ed,Function.iterate_succ_apply]

/-- Normality descends through an open map. On a compact disk, subsequential
limits agree at points with the same image. The quotient by the map gives a
continuous limit on the image disk, including at critical values. -/
theorem normal_image {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f) {z : ℂ}
    (hn : normal f hf z) : normal f hf (f z) := by
  obtain ⟨r,hr,good⟩ := hn
  let K := closedBall z r
  let S := f '' K
  have interior : f '' ball z r ∈ 𝓝 (f z) := (ho _ isOpen_ball).mem_nhds (mem_image_of_mem f (mem_ball_self hr))
  obtain ⟨s,hs,small⟩ := Metric.mem_nhds_iff.mp interior
  have incl : closedBall (f z) (s/2) ⊆ S :=
    (closedBall_subset_ball (by linarith : s/2<s)).trans (small.trans (image_mono ball_subset_closedBall))
  let e : C(K,S) := ⟨fun a => ⟨f a.val,mem_image_of_mem _ a.property⟩,(hf.comp continuous_subtype_val).subtype_mk _⟩
  have sur : Function.Surjective e := by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp ((isCompact_closedBall ..).image hf)
  let emb : C(closedBall (f z) (s/2), S) := ⟨Set.inclusion incl,continuous_inclusion incl⟩
  refine ⟨s/2,by positivity,fun u => ?_⟩
  obtain ⟨v,hv,g,hg⟩ := good (fun n => u n + 1)
  let g' (x : S) := g ((sur x).choose)
  have agree (a : K) : g' (e a) = g a := by
    let b := (sur (e a)).choose
    have eq : f b.val = f a.val := congrArg Subtype.val (sur (e a)).choose_spec
    apply tendsto_nhds_unique (hg.eval_const b)
    have h := hg.eval_const a
    apply h.congr
    intro i
    change (f^[u (v i)+1] a.val : OnePoint ℂ) = (f^[u (v i)+1] b.val : OnePoint ℂ)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,eq]
  have hc : Continuous g' := (e.continuous.isClosedMap.isQuotientMap e.continuous sur).continuous_iff.mpr
    (g.continuous.congr fun a => (agree a).symm)
  let h : C(S,OnePoint ℂ) := ⟨g',hc⟩
  let maps (n : ℕ) : C(S,OnePoint ℂ) := ⟨fun x => (f^[u (v n)] x.val : ℂ),
    OnePoint.continuous_coe.comp ((hf.iterate _).comp continuous_subtype_val)⟩
  have lim : Tendsto maps atTop (𝓝 h) := by
    apply tendsto_nhds_compactOpen.mpr
    intro T hT U hU hu
    have pre : IsCompact (e ⁻¹' T) := (hT.isClosed.preimage e.continuous).isCompact
    have into : MapsTo g (e ⁻¹' T) U := fun x hx => agree x ▸ hu hx
    filter_upwards [tendsto_nhds_compactOpen.mp hg _ pre _ hU into] with n hn
    intro x hx
    obtain ⟨a,rfl⟩ := sur x
    exact hn (show a ∈ e ⁻¹' T from hx)
  exact ⟨v,hv,h.comp emb,(continuous_precomp emb).continuousAt.tendsto.comp lim⟩

theorem invariant {f : ℂ → ℂ} (hf : Continuous f) (ho : IsOpenMap f) (z : ℂ) :
    f z ∈ julia f hf ↔ z ∈ julia f hf := not_congr ⟨normal_of_image hf,normal_image hf ho⟩

end Escaping.Julia
