/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroLand
public import Escaping.Dynamics.MeroJuliaEssential
public import Escaping.Dynamics.PoleChasing
public import Escaping.DST.Complete

/-! # Simultaneous local Baire embeddings for meromorphic dynamics -/

@[expose] public section
noncomputable section

namespace Escaping.Orbit
open Set Filter Topology PoleChasing Dip Itinerary
open scoped Topology

/-- One embedding in the Julia patch codes all escaping and bungee branches.
The image consists of surviving unbounded orbits. Each misses any prescribed
divergent escape rate after every possible time shift. -/
def LocalCoding (f : ℂ → Sphere) (U : Set ℂ) (rate : ℕ → ℝ) : Prop :=
  ∃ Φ : BaireSeq → ℂ, IsEmbedding Φ ∧
    range Φ ⊆ (U ∩ julia f ∩ live f) \ bounded f ∧
    (∀ a, ¬ ∃ L : ℕ, ∀ n, rate n ≤ ‖orbitValue f (n+L) (Φ a)‖) ∧
    Φ ⁻¹' escaping f = C₃ ∧ Φ ⁻¹' bungee f = C₃ᶜ ∧
    ¬ Sigma₃ (U ∩ julia f ∩ escaping f) ∧ ¬ Pi₃ (U ∩ julia f ∩ bungee f)

theorem localCoding_of_threeTargets {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (targets : ThreeTargets f) {rate : ℕ → ℝ} (grow : Tendsto rate atTop atTop)
    {U : Set ℂ} (hU : IsOpen U) (hmeet : (U ∩ julia f).Nonempty) :
    LocalCoding f U rate := by
  let T := ladder targets
  obtain ⟨z,hz,_,_,_,_⟩ := MeroJulia.hit_skeleton_targets hf (T.inj 0) (T.mem 0) hU hmeet 0
  have livez := skeleton_live hz.2
  have lim := (escaping_live_iff.mp hz.2.1.1).2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_gt_atTop (T.r 0))
  let p : State (julia f) := ⟨⟨z,hz.2.1.2⟩,N,0⟩
  have good : seedState (f := f) T.r p := ⟨hz.2,hN⟩
  have closedJ : IsClosed (julia f) :=
    (show IsOpen (fatou f) from isOpen_sUnion fun _ h => h.1).isClosed_compl
  have : CompleteSpace (julia f) := closedJ.completeSpace_coe
  have forward : ForwardSeeds f := fun n _ h => MeroJulia.skeleton_after hf
    (finite_orbitValue (skeleton_live h) n) h
  have back : BackwardSeeds f := fun _ _ _ e h => MeroJulia.skeleton_before hf e h
  have cont (m : ℕ) (q : State (julia f)) (hq : seedState (f := f) T.r q) (n : ℕ) :
      ContinuousAt (fun x : julia f => ‖orbitValue f n x.val‖) q.center :=
    (analyticAt_orbitValue hf n (skeleton_live hq.1 n)).continuousAt.norm.comp
      continuous_subtype_val.continuousAt
  obtain ⟨φ,hφ,loc,esc,unbounded,slow⟩ := embedding_from_local_landings
    (fun n (x : julia f) => ‖orbitValue f n x.val‖) T.r rate T.inc T.grow
    (fun _ => seedState (f := f) T.r) cont
    (T.canLand hf (MeroJulia.essential_of_skeleton hf hz.2) forward back rate grow)
    (hU.preimage continuous_subtype_val) p good hz.1
  let Φ (a : BaireSeq) : ℂ := (φ a).val
  have emb : IsEmbedding Φ := IsEmbedding.subtypeVal.comp hφ
  have whereΦ (a) : Φ a ∈ U ∩ julia f := ⟨loc (mem_range_self a),(φ a).property⟩
  have survives (a) : Φ a ∈ live f := live_of_unbounded (unbounded a)
  have unb (a) : Φ a ∉ bounded f := fun h => unbounded a (bounded_live_iff.mp h).2
  have e (a) : Φ a ∈ escaping f ↔ a ∈ C₃ := by
    rw [escaping_live_iff, and_iff_right (survives a)]
    exact esc a
  have b (a) : Φ a ∈ bungee f ↔ a ∉ C₃ := by
    change (Φ a ∈ live f ∧ ¬ (Φ a ∈ escaping f ∨ Φ a ∈ bounded f)) ↔ _
    simp only [survives a, true_and, e a, unb a, or_false]
  have patch (s : Set ℂ) : Φ ⁻¹' (U ∩ julia f ∩ s) = Φ ⁻¹' s :=
    ext fun a => ⟨And.right,fun h => ⟨whereΦ a,h⟩⟩
  have ee : Φ ⁻¹' escaping f = C₃ := ext e
  have bb : Φ ⁻¹' bungee f = C₃ᶜ := ext b
  refine ⟨Φ,emb,?_,slow,ee,bb,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨⟨whereΦ a,survives a⟩,unb a⟩
  · intro h
    have hpre := h.preimage emb.continuous
    rw [patch,ee] at hpre
    exact C₃_not_sigma₃ hpre
  · intro h
    have hpre := h.preimage emb.continuous
    rw [patch,bb] at hpre
    exact (third_level_completeness.{0}).2.2.2.1 hpre

theorem threeTargets_infinite_poles {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hinf : (poles f).Infinite) : ThreeTargets f := by
  intro R
  obtain ⟨p,inj,hp,_,high⟩ := target_triple hf hinf R
  refine ⟨p,inj,fun i => ⟨hp i,fun n => ?_⟩⟩
  obtain ⟨w,hw,_,hb⟩ := high i n
  rw [orbitValue_of_eq hw]
  exact (le_max_left ..).trans_lt hb

theorem meromorphic_wadge_infinite_poles {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (hinf : {a | meromorphicOrderAt g a < 0}.Infinite)
    {rate : ℕ → ℝ} (grow : Tendsto rate atTop atTop) {U : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) : LocalCoding (sphericalValue g) U rate :=
  localCoding_of_threeTargets (sphericalMeromorphic_of_meromorphicOn hg)
    (threeTargets_infinite_poles (sphericalMeromorphic_of_meromorphicOn hg) (poles_sphericalValue g ▸ hinf))
    grow hU hmeet

end Escaping.Orbit
