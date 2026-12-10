/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.TargetsMeroLevels
public import Escaping.Dynamics.TargetsMeroNormal
public import Escaping.Dynamics.PoleChasingMeromorphic
public import Escaping.Analysis.DipPicardSphere

/-! # Section 2.1. Fast Julia targets for a transcendental map with finitely many poles -/

@[expose] public section
noncomputable section
namespace Escaping.Targets
open Set Filter Metric Orbit PoleChasing Dip
open scoped Topology OnePoint

/-- Beyond a disk containing the finite pole set, the finite coordinate is holomorphic. -/
theorem exterior_chart_of_finite_poles {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hfin : (poles f).Finite) :
    ∃ P : ℝ, DifferentiableOn ℂ (finiteCoordinate f) {z | P < ‖z‖} := by
  obtain ⟨P, hP⟩ := hfin.isBounded.subset_closedBall (0:ℂ)
  refine ⟨P, fun z hz => ?_⟩
  have hl : atTime f 1 z ≠ ∞ := by
    intro hp
    have h := hP (show z ∈ poles f from hp)
    exact (not_le_of_gt hz) (by simpa [mem_closedBall] using h)
  exact (analyticAt_orbitValue hf 1 hl).differentiableAt.differentiableWithinAt

/-- An actual fast live orbit, including genuine Julia membership of each forward iterate
and a strict double-exponential lower bound at every time. -/
theorem finite_poles_julia_orbit {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hfin : (poles f).Finite) (he : EssentialAtInfinity f) (T : ℝ) :
    ∃ q : ℂ, Function.Injective (fun i : ℕ => (finiteCoordinate f)^[i] q) ∧
      ∀ i : ℕ, (finiteCoordinate f)^[i] q ∈ julia f ∩ live f ∧
        ∀ n : ℕ, atTime f n ((finiteCoordinate f)^[i] q) = ((finiteCoordinate f)^[n+i] q : ℂ) ∧
          max (T+1) (Real.exp ((2:ℝ)^(n+i+1))) < ‖(finiteCoordinate f)^[n+i] q‖ := by
  let g := finiteCoordinate f
  obtain ⟨P, hfP⟩ := exterior_chart_of_finite_poles hf hfin
  have hg : MaximumModulusGrowth g P := maximumModulusGrowth_exterior hfP he
  let c := max 2 P + 1
  have hc : 1 < c := by dsimp [c]; linarith [le_max_left (2:ℝ) P]
  have hcP : P < c := by dsimp [c]; linarith [le_max_right (2:ℝ) P]
  obtain ⟨b, _, hb⟩ := hg.powers 2
  obtain ⟨R, lev, hRb, hRe, hRc, hRM, hRT⟩ := ((fast_levels_exterior hfP he).and
    ((eventually_ge_atTop b).and ((eventually_ge_atTop (Real.exp 2)).and
    ((eventually_gt_atTop (c+1)).and ((eventually_ge_atTop (circleMaximum g c)).and
      (eventually_gt_atTop (T+1))))))).exists
  have hsq (s : ℝ) (hs : R ≤ s) : s^2 ≤ circleMaximum g s := by simpa using hb s (hRb.trans hs)
  obtain ⟨base, grow⟩ := iterated_growth_bounds hRe hsq
  let r (n : ℕ) := (circleMaximum g)^[n+1] R
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono (fun n => grow (n+1))
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 1))))
  have hr (n : ℕ) : c < r n := (by linarith : c < R).trans_le (base _)
  have rs (n : ℕ) : r (n+1) = circleMaximum g (r n) := Function.iterate_succ_apply' _ _ _
  obtain ⟨z, hz⟩ := lev 2
  obtain ⟨q, hq, hdrop⟩ := exists_fast_point_with_drops hfP hg hc hcP hr ht rs
    (fun n => hRM.trans (base _)) ⟨z, fun n => by simpa [r, Nat.add_assoc] using hz n⟩
  let a (n : ℕ) := g^[n] q
  have large (k : ℕ) : R ≤ ‖a k‖ := (base (k+1)).trans (hq k)
  have pos (k : ℕ) : 0 < ‖a k‖ := by linarith [large k]
  have lim : Tendsto (fun k => ‖a k‖) atTop atTop := tendsto_atTop_mono hq ht
  have hj0 : q ∈ julia f := julia_of_coordinate_drops (fun n => hRc.le.trans (large n)) hdrop
  have shift (i n : ℕ) : atTime f n (a i) = (a (n+i) : Sphere) := by
    rw [atTime_eq_coord_of_pos (z := a i) (fun k => by
      change 0 < ‖g^[k] (g^[i] q)‖
      rw [← Function.iterate_add_apply]
      exact pos _)]
    exact congrArg OnePoint.some (Function.iterate_add_apply g n i q).symm
  have hj (i : ℕ) : a i ∈ julia f := by
    induction i with
    | zero => exact hj0
    | succ i ih =>
      intro hfat
      have eq : f (a i) = (a (i+1) : Sphere) := by
        change atTime f 1 (a i) = (a (i+1) : Sphere)
        simpa only [Nat.add_comm 1 i] using shift i 1
      exact ih (MeroJulia.fatou_of_image hf eq hfat)
  refine ⟨q, injective_iterates_of_norm_tendsto lim, fun i => ⟨⟨hj i, fun n =>
    (shift i n) ▸ OnePoint.coe_ne_infty _⟩, fun n => ⟨shift i n, ?_⟩⟩⟩
  apply max_lt (hRT.trans_le (large _))
  have powlt : (2:ℝ)^(n+i+1) < 2^(n+i+1+1) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)
  exact (Real.exp_lt_exp.mpr powlt).trans_le ((grow (n+i+1)).trans (hq (n+i)))

/-- The finite-pole counterpart of the pole-chasing triple. The three targets are consecutive
points of the same orbit, and every iterate is finite and belongs to the Julia set. -/
theorem finite_poles_target_triple {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hfin : (poles f).Finite) (he : EssentialAtInfinity f) (R : ℝ) :
    ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, p i ∈ skeleton f ∩ live f) ∧
      (∀ i : Fin 2, f (p i.castSucc) = (p i.succ : Sphere)) ∧
      ∀ (i : Fin 3) (j : ℕ), ∃ w : ℂ, atTime f j (p i) = w ∧ w ∈ julia f ∩ live f ∧
        max (R+1) (Real.exp ((2:ℝ)^(j+i.val+1))) < ‖w‖ := by
  obtain ⟨q, hinj, h⟩ := finite_poles_julia_orbit hf hfin he R
  let a (k : ℕ) := (finiteCoordinate f)^[k] q
  refine ⟨fun i => a i.val, fun _ _ e => Fin.ext (hinj e), ?_, ?_, ?_⟩
  · intro i
    have hlow (j : ℕ) : Real.exp ((2:ℝ)^(j+1)) ≤ ‖a (j+i.val)‖ := by
      apply le_trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
        (show j+1 ≤ j+i.val+1 by omega)))
      exact (le_max_right ..).trans ((h i.val).2 j).2.le
    have hesc : a i.val ∈ escaping f := ⟨fun j => a (j+i.val), fun j => ((h _).2 j).1,
      tendsto_atTop_mono hlow (Real.tendsto_exp_atTop.comp
        ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp (tendsto_add_atTop_nat 1)))⟩
    exact ⟨⟨⟨hesc, (h i.val).1.1⟩, 0, fun t => ⟨a (t+i.val), by simpa using ((h i.val).2 t).1, hlow t⟩⟩,
      (h i.val).1.2⟩
  · intro i
    change atTime f 1 (a i.val) = (a (i.val+1) : Sphere)
    simpa only [Nat.add_comm 1 i.val] using ((h i.val).2 1).1
  · intro i j
    exact ⟨a (j+i.val), ((h i.val).2 j).1, (h _).1, ((h i.val).2 j).2⟩

/-- The finite-pole triple in the form consumed by the meromorphic target ladder. -/
theorem three_targets_finite_poles {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    (hfin : (poles f).Finite) (he : EssentialAtInfinity f) :
    ∀ R : ℝ, ∃ p : Fin 3 → ℂ, Function.Injective p ∧
      ∀ i, p i ∈ skeleton f ∧ ∀ n, R+1 < ‖orbitValue f n (p i)‖ := by
  intro R
  obtain ⟨p, hp, hs, _, ht⟩ := finite_poles_target_triple hf hfin he R
  refine ⟨p, hp, fun i => ⟨(hs i).1, fun n => ?_⟩⟩
  obtain ⟨w, hw, _, hlarge⟩ := ht i n
  rw [orbitValue_of_eq hw]
  exact (le_max_left ..).trans_lt hlarge

/-- The same target triple for the canonical spherical representative of a mathlib
meromorphic function with finitely many negative-order poles and essential infinity. -/
theorem meromorphic_finite_poles_target_triple {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (hfin : {a | meromorphicOrderAt g a < 0}.Finite) (he : EssentialAtInfinity (sphericalValue g))
    (R : ℝ) :
    ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, p i ∈ skeleton (sphericalValue g) ∩ live (sphericalValue g)) ∧
      (∀ i : Fin 2, sphericalValue g (p i.castSucc) = (p i.succ : Sphere)) ∧
      ∀ (i : Fin 3) (j : ℕ), ∃ w : ℂ, atTime (sphericalValue g) j (p i) = w ∧
        w ∈ julia (sphericalValue g) ∩ live (sphericalValue g) ∧
        max (R+1) (Real.exp ((2:ℝ)^(j+i.val+1))) < ‖w‖ :=
  finite_poles_target_triple (sphericalMeromorphic_of_meromorphicOn hg) (poles_sphericalValue g ▸ hfin) he R

end Escaping.Targets
