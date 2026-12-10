/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroWadge
public import Escaping.Dynamics.TargetsMeroThree
import Mathlib.Data.Nat.Pairing

/-! # The escaping set of a transcendental meromorphic function is never Gδσ -/

@[expose] public section
noncomputable section
namespace Escaping.Orbit
open Set Filter Topology Dip PoleChasing

theorem meromorphic_local_embedding {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {rate : ℕ → ℝ}
    (grow : Tendsto rate atTop atTop) {U : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) :
    LocalCoding (sphericalValue g) U rate :=
  localCoding_of_threeTargets (sphericalMeromorphic_of_meromorphicOn hg)
    (Targets.threeTargets_meromorphic hg he) grow hU hmeet

/-- The escaping set is properly Π⁰₃ and the bungee set is properly Σ⁰₃.
There are simultaneous reductions inside every open set meeting the Julia set. -/
theorem meromorphic_classification {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) :
    let f := sphericalValue g
    Pi₃ (escaping f) ∧ ¬ Sigma₃ (escaping f) ∧ Sigma₃ (bungee f) ∧ ¬ Pi₃ (bungee f) ∧
      ∀ (U : Set ℂ), IsOpen U → (U ∩ julia f).Nonempty → ∀ (rate : ℕ → ℝ),
        Tendsto rate atTop atTop → LocalCoding f U rate := by
  let f := sphericalValue g
  have hf := sphericalMeromorphic_of_meromorphicOn hg
  obtain ⟨p,_,hp⟩ := Targets.threeTargets_meromorphic hg he 0
  have patch : (univ ∩ julia f).Nonempty := ⟨p 0,mem_univ _,(hp 0).1.1.2⟩
  obtain ⟨Φ,emb,_,_,ee,bb,_⟩ := meromorphic_local_embedding hg he
    (rate := fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop isOpen_univ patch
  refine ⟨escaping_pi₃ f hf.continuous,?_,bungee_sigma₃ f hf.continuous,?_,
    fun _ op hm _ gr => meromorphic_local_embedding hg he gr op hm⟩
  · intro h
    exact C₃_not_sigma₃ (ee ▸ h.preimage emb.continuous)
  · intro h
    exact (third_level_completeness.{0}).2.2.2.1 (bb ▸ h.preimage emb.continuous)

private theorem escaping_from_tail {f : ℂ → Sphere} {z : ℂ} (hz : z ∈ live f) (n : ℕ)
    (ht : orbitValue f n z ∈ escaping f) : z ∈ escaping f := by
  apply escaping_live_iff.mpr
  refine ⟨hz,(tendsto_add_atTop_iff_nat (f := fun k => ‖orbitValue f k z‖) n).mp ?_⟩
  have eq (k : ℕ) : orbitValue f (k+n) z = orbitValue f k (orbitValue f n z) := by
    rw [Nat.add_comm k]
    exact congrArg (fun x : Sphere => x.elim 0 id) (atTime_add_of_eq (finite_orbitValue hz n) k)
  simpa only [eq] using (escaping_live_iff.mp ht).2

/-- An escaping Julia orbit in the prescribed patch avoids every point of a
given Gδσ subset of the escaping set at every forward time. -/
theorem meromorphic_forward_orbit_evasion {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {U B : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) (hB : Sigma₃ B)
    (sub : B ⊆ escaping (sphericalValue g)) :
    ∃ z ∈ U ∩ julia (sphericalValue g) ∩ escaping (sphericalValue g),
      ∀ n : ℕ, ∃ w : ℂ, atTime (sphericalValue g) n z = (w : Sphere) ∧ w ∉ B := by
  let f := sphericalValue g
  have hf := sphericalMeromorphic_of_meromorphicOn hg
  obtain ⟨Φ,emb,whereΦ,_,ee,_⟩ := meromorphic_local_embedding hg he
    (rate := fun n : ℕ => (n:ℝ)) tendsto_natCast_atTop_atTop hU hmeet
  let F (n : ℕ) (a : BaireSeq) := orbitValue f n (Φ a)
  have liveΦ (a) : Φ a ∈ live f := (whereΦ (mem_range_self a)).1.2
  have cont (n) : Continuous (F n) := continuous_iff_continuousAt.mpr fun a =>
    (analyticAt_orbitValue hf n (liveΦ a n)).continuousAt.comp emb.continuous.continuousAt
  let P := ⋃ n, F n ⁻¹' B
  obtain ⟨G,hG,hBG⟩ := hB
  have sig : Sigma₃ P := by
    refine ⟨fun i => F i.unpair.1 ⁻¹' G i.unpair.2,fun i => (hG _).preimage (cont _),?_⟩
    ext a
    simp only [P,hBG,mem_iUnion,mem_preimage]
    constructor
    · rintro ⟨n,j,hj⟩
      exact ⟨Nat.pair n j,by simpa using hj⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,_,hi⟩
  have inc : P ⊆ C₃ := by
    rintro a ha
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    rw [← ee]
    exact escaping_from_tail (liveΦ a) n (sub hn)
  have missing : ¬ C₃ ⊆ P := fun h => C₃_not_sigma₃ (Subset.antisymm inc h ▸ sig)
  obtain ⟨a,ha,hp⟩ := Set.not_subset.mp missing
  refine ⟨Φ a,⟨(whereΦ (mem_range_self a)).1.1,?_⟩,fun n =>
    ⟨F n a,finite_orbitValue (liveΦ a) n,fun h => hp (mem_iUnion.mpr ⟨n,h⟩)⟩⟩
  exact (show a ∈ Φ ⁻¹' escaping f from ee ▸ ha)

end Escaping.Orbit
