/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.TargetsMero
public import Escaping.Dynamics.MeroLadder
public import Escaping.Dynamics.PoleChasing

/-! # The target hypothesis of the meromorphic Wadge theorem -/

@[expose] public section
namespace Escaping.Targets
open Set Orbit PoleChasing Dip

/-- The ladder's target hypothesis for the finite-pole regime. -/
theorem threeTargets_finite_poles {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hfin : (poles f).Finite) (he : EssentialAtInfinity f) : ThreeTargets f :=
  three_targets_finite_poles hf hfin he

/-- The same target hypothesis for the canonically normalized spherical meromorphic map. -/
theorem threeTargets_meromorphic_finite_poles {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (hfin : {a | meromorphicOrderAt g a < 0}.Finite)
    (he : EssentialAtInfinity (sphericalValue g)) : ThreeTargets (sphericalValue g) :=
  threeTargets_finite_poles (sphericalMeromorphic_of_meromorphicOn hg)
    (poles_sphericalValue g ▸ hfin) he

/-- The finite-pole annulus construction and infinite-pole chasing together supply
three live Julia targets for every transcendental spherical meromorphic map. -/
theorem threeTargets_of_essentialAtInfinity {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) : ThreeTargets f := by
  rcases (poles f).finite_or_infinite with hfin | hinf
  · exact threeTargets_finite_poles hf hfin he
  · intro R
    obtain ⟨p, pinj, hp, _, hit⟩ := PoleChasing.target_triple hf hinf R
    refine ⟨p, pinj, fun i => ⟨hp i, fun n => ?_⟩⟩
    obtain ⟨w, hw, _, high⟩ := hit i n
    rw [orbitValue_of_eq hw]
    exact (le_max_left ..).trans_lt high

/-- The all-poles theorem at the canonical spherical normalization of a mathlib
meromorphic function. Essentiality refers to that normalization at infinity. -/
theorem threeTargets_meromorphic {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) : ThreeTargets (sphericalValue g) :=
  threeTargets_of_essentialAtInfinity (sphericalMeromorphic_of_meromorphicOn hg) he

end Escaping.Targets
