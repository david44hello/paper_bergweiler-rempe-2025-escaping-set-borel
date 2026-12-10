/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroJuliaInvariance
public import Escaping.Analysis.MontelDisk
public import Escaping.Analysis.DipPicardSphere

/-! # Backward target hits in every neighborhood of the meromorphic Julia set -/

@[expose] public section
noncomputable section
namespace Escaping.MeroJulia
open Set Metric Filter Orbit Dip PoleChasing ContinuousMap
open scoped Topology OnePoint

variable {f : ℂ → Sphere} {U : Set ℂ}

/-- On a prepole-free neighborhood meeting the Julia set, two finite targets suffice. -/
theorem hit_on_live_open (hf : SphericalMeromorphic f) (hU : IsOpen U) (hl : U ⊆ live f)
    (hmeet : (U ∩ julia f).Nonempty) {a b : ℂ} (hab : a ≠ b) :
    ∃ z ∈ U, ∃ n, atTime f n z = (a : Sphere) ∨ atTime f n z = (b : Sphere) := by
  by_contra! h
  obtain ⟨q,hq,hJ⟩ := hmeet
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hq)
  have eq (n) {z : ℂ} (hz : z ∈ U) : atTime f n z = (orbitValue f n z : Sphere) := by
    obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp (hl hz n)
    rw [orbitValue_of_eq hv.symm,hv]
  have hd (n) : DifferentiableOn ℂ (orbitValue f n) (ball q δ) := fun z hz =>
    (analyticAt_orbitValue hf n (hl (hu hz) n)).differentiableAt.differentiableWithinAt
  obtain ⟨r,hr,hsub,hn⟩ := montel_omitted_two_values_on_disk hδ hd hab
    (fun n z hz e => (h z (hu hz) n).1 ((eq n (hu hz)).trans (congrArg OnePoint.some e)))
    (fun n z hz e => (h z (hu hz) n).2 ((eq n (hu hz)).trans (congrArg OnePoint.some e)))
  let V := ball q r
  have hVU : V ⊆ U := (ball_subset_ball hsub.le).trans hu
  have hL := hVU.trans hl
  apply hJ
  apply mem_fatou_iff.mpr
  refine ⟨V,mem_ball_self hr,isOpen_ball,hL,liveMap hf hL,fun _ _ => rfl,fun u => ?_⟩
  let e : C(V,closedBall q r) := ⟨Set.inclusion ball_subset_closedBall,continuous_inclusion _⟩
  obtain ⟨v,hv,g,hg⟩ := hn u
  refine ⟨v,hv,g.comp e,((continuous_precomp e).continuousAt.tendsto.comp hg).congr ?_⟩
  intro j
  ext z
  exact (eq (u (v j)) (hVU z.property)).symm

/-- A neighborhood of a prepole covers an exterior through a genuine pole chart.
One further iterate hits one of the prescribed exterior targets. -/
theorem hit_on_prepole_open (hf : SphericalMeromorphic f)
    (hn : ¬ ∃ c : ℂ, ∀ z, f z = (c : Sphere)) (hU : IsOpen U)
    {T : Set ℂ} (hext : ∀ R : ℝ, ∃ w : ℂ, R < ‖w‖ ∧ ∃ p ∈ T, f w = (p : Sphere))
    (hdead : ¬ U ⊆ live f) :
    ∃ z ∈ U, ∃ n, ∃ p ∈ T, atTime f n z = (p : Sphere) := by
  classical
  obtain ⟨x,hx,hp⟩ := not_subset.mp hdead
  have dex : ∃ n, atTime f n x = ∞ := by simpa [live] using hp
  let m := Nat.find dex
  have hm : atTime f m x = ∞ := Nat.find_spec dex
  have hm0 : m ≠ 0 := fun h => OnePoint.coe_ne_infty x (by rw [h] at hm; exact hm)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hkfin : atTime f k x ≠ ∞ := Nat.find_min dex (by change k < m; omega)
  obtain ⟨c,hec⟩ := OnePoint.ne_infty_iff_exists.mp hkfin
  have hpole : f c = ∞ := (atTime_succ_of_eq hec.symm).symm.trans (by rwa [hk] at hm)
  have hW := finiteImage_open hf hn hU k
  obtain ⟨R,hR⟩ := (hf.poleChart hpole).exterior (hW.mem_nhds
    (show c ∈ finiteImage f k U from ⟨x,hx,hec.symm⟩))
  obtain ⟨w,hw,p,hp,he⟩ := hext R
  obtain ⟨v,⟨y,hy,hyv⟩,_,hvw⟩ := hR w hw
  have hyw := (atTime_succ_of_eq hyv).trans hvw
  exact ⟨y,hy,k+2,p,hp,(atTime_succ_of_eq hyw).trans he⟩

private theorem hit_three (hf : SphericalMeromorphic f) (he : EssentialAtInfinity f)
    {p : Fin 3 → ℂ} (hi : Function.Injective p) (hU : IsOpen U)
    (hmeet : (U ∩ julia f).Nonempty) : ∃ z ∈ U, ∃ n i, atTime f n z = (p i : Sphere) := by
  have hn : ¬ ∃ c : ℂ, ∀ z, f z = (c : Sphere) := by
    rintro ⟨c,h⟩
    obtain ⟨z,_,hz⟩ := hmeet
    exact hz (fatou_of_constant h z)
  by_cases hl : U ⊆ live f
  · obtain ⟨z,hz,n,h | h⟩ := hit_on_live_open hf hU hl hmeet (hi.ne (by decide : (0:Fin 3) ≠ 1))
    · exact ⟨z,hz,n,0,h⟩
    · exact ⟨z,hz,n,1,h⟩
  · have hext (R : ℝ) : ∃ w : ℂ, R < ‖w‖ ∧ ∃ v ∈ range p, f w = (v : Sphere) := by
      obtain ⟨w,hw,h | h | h⟩ := exterior_hits_three hf he (hi.ne (by decide : (0:Fin 3) ≠ 1))
        (hi.ne (by decide : (0:Fin 3) ≠ 2)) (hi.ne (by decide : (1:Fin 3) ≠ 2)) R
      · exact ⟨w,hw,p 0,mem_range_self _,h⟩
      · exact ⟨w,hw,p 1,mem_range_self _,h⟩
      · exact ⟨w,hw,p 2,mem_range_self _,h⟩
    obtain ⟨z,hz,n,_,⟨i,rfl⟩,h⟩ := hit_on_prepole_open hf hn hU hext hl
    exact ⟨z,hz,n,i,h⟩

/-- Arbitrarily late hits of any three distinct skeleton targets, on every Julia neighborhood
of a map with an essential singularity at infinity. -/
theorem hit_skeleton_targets_of_essential (hf : SphericalMeromorphic f) (he : EssentialAtInfinity f)
    {p : Fin 3 → ℂ} (hi : Function.Injective p) (hp : ∀ i, p i ∈ skeleton f)
    (hU : IsOpen U) (hmeet : (U ∩ julia f).Nonempty) (N : ℕ) :
    ∃ z ∈ U ∩ skeleton f, ∃ n ≥ N, ∃ i, atTime f n z = (p i : Sphere) := by
  obtain ⟨y,hy,k,i,hy'⟩ := hit_three hf he hi hU hmeet
  have hys := skeleton_before hf hy' (hp i)
  obtain ⟨a,ha,_⟩ := hys.1.1
  have hn : ¬ ∃ c : ℂ, ∀ z, f z = (c : Sphere) := by
    rintro ⟨c,h⟩
    exact hys.1.2 (fatou_of_constant h y)
  let V := finiteImage f N U
  have hV : IsOpen V := finiteImage_open hf hn hU N
  have hit : (V ∩ julia f).Nonempty := ⟨a N,⟨y,hy,ha N⟩,(julia_atTime_iff hf (ha N)).mp hys.1.2⟩
  obtain ⟨w,⟨z,hz,hzw⟩,j,i,hw⟩ := hit_three hf he hi hV hit
  have endpt := (atTime_add_of_eq hzw j).trans hw
  exact ⟨z,⟨hz,skeleton_before hf endpt (hp i)⟩,j+N,by omega,i,endpt⟩

end Escaping.MeroJulia
