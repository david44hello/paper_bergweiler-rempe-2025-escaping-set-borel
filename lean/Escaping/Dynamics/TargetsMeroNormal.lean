/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroJuliaNormal
public import Escaping.Analysis.DipSphere
import Mathlib.Topology.Sequences

/-! # The finite chart and the spherical normality test on a live Fatou neighborhood -/

@[expose] public section
noncomputable section
namespace Escaping.Targets
open Set Filter Metric Orbit PoleChasing Dip ContinuousMap
open scoped Topology OnePoint

/-- The finite coordinate of the meromorphic function; poles receive zero. -/
def finiteCoordinate (f : ℂ → Sphere) (z : ℂ) : ℂ := (f z).elim 0 id

private theorem coe_coordinate {f : ℂ → Sphere} {z : ℂ} (h : f z ≠ ∞) :
    (finiteCoordinate f z : Sphere) = f z := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp h
  simp [finiteCoordinate, ← hw]

theorem atTime_eq_coord_of_live {f : ℂ → Sphere} {z : ℂ} (hz : z ∈ live f) (n : ℕ) :
    atTime f n z = ((finiteCoordinate f)^[n] z : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [atTime_succ_of_eq ih, Function.iterate_succ_apply']
    exact (coe_coordinate ((atTime_succ_of_eq ih) ▸ hz (n+1))).symm

theorem atTime_eq_coord_of_pos {f : ℂ → Sphere} {z : ℂ}
    (hz : ∀ n : ℕ, 0 < ‖(finiteCoordinate f)^[n] z‖) (n : ℕ) :
    atTime f n z = ((finiteCoordinate f)^[n] z : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [atTime_succ_of_eq ih, Function.iterate_succ_apply']
    apply (coe_coordinate _).symm
    intro hp
    have h := hz (n+1)
    simp [Function.iterate_succ_apply', finiteCoordinate, hp] at h

/-- A uniformly large orbit with a bounded image somewhere in every neighborhood is
genuinely in the Julia set defined by compact-open normality of the spherical iterates. -/
theorem julia_of_coordinate_drops {f : ℂ → Sphere} {q : ℂ} {B : ℝ}
    (hq : ∀ n : ℕ, B+1 ≤ ‖(finiteCoordinate f)^[n] q‖)
    (drop : EveryDiskDrops (fun n => (finiteCoordinate f)^[n]) q B) : q ∈ julia f := by
  intro hfat
  obtain ⟨U, hqU, hU, hlive, F, hF, hn⟩ := MeroJulia.mem_fatou_iff.mp hfat
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let c : U := ⟨q, hqU⟩
  let S : Set Sphere := OnePoint.some '' closedBall 0 B
  let T : Set Sphere := (OnePoint.some '' ball (0:ℂ) (B+1))ᶜ
  have hS : IsClosed S := (isCompact_closedBall ..).image OnePoint.continuous_coe |>.isClosed
  have hT : IsClosed T := (OnePoint.isOpenMap_coe _ isOpen_ball).isClosed_compl
  have eq (n : ℕ) (y : U) : F n y = ((finiteCoordinate f)^[n] y.val : ℂ) :=
    (hF n y).trans (atTime_eq_coord_of_live (hlive y.property) n)
  have hcenter (n : ℕ) : F n c ∈ T := by
    rintro ⟨w, hw, he⟩
    have ew := OnePoint.coe_injective (he.trans (eq n c))
    exact (hq n).not_gt (by simpa [mem_ball, ew, c] using hw)
  let A : Set U := {y | ∃ n, F n y ∈ S}
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hqU)
  have hc : c ∈ closure A := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x, hx, n, hsmall⟩ := drop (min d ε) (lt_min hd hε)
    have hxU := hball (ball_subset_ball (min_le_left ..) hx)
    let y : U := ⟨x, hxU⟩
    refine ⟨y, ⟨n, (finiteCoordinate f)^[n] x, by simpa [mem_closedBall] using hsmall, (eq n y).symm⟩, ?_⟩
    change dist q x < ε
    rw [dist_comm]
    exact (mem_ball.mp hx).trans_le (min_le_right ..)
  obtain ⟨y, hyA, hy⟩ := mem_closure_iff_seq_limit.mp hc
  choose u hu using hyA
  obtain ⟨v, hv, g, hg⟩ := hn u
  have gcT : g c ∈ T := hT.mem_of_tendsto (hg.eval (tendsto_const_nhds (x := c)))
    (.of_forall fun j => hcenter _)
  have gcS : g c ∈ S := hS.mem_of_tendsto (hg.eval (hy.comp hv.tendsto_atTop))
    (.of_forall fun j => hu (v j))
  obtain ⟨w, hw, he⟩ := gcS
  exact gcT ⟨w, closedBall_subset_ball (by linarith : B < B+1) hw, he⟩

end Escaping.Targets
