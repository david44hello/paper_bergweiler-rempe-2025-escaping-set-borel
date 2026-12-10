/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroJuliaOpen
public import Escaping.Dynamics.MeroJuliaNormal
import Mathlib.Topology.Maps.Proper.Basic

/-! # Invariance of the meromorphic Julia set along finite orbit segments -/

@[expose] public section
noncomputable section
namespace Escaping.MeroJulia
open Set Filter Metric Orbit PoleChasing Dip ContinuousMap
open scoped Topology OnePoint

variable {f : ℂ → Sphere} {z w : ℂ}

theorem fatou_image (hf : SphericalMeromorphic f) (he : f z = (w : Sphere))
    (hz : z ∈ fatou f) : w ∈ fatou f := by
  classical
  by_cases hc : ∃ c : ℂ, ∀ z, f z = (c : Sphere)
  · obtain ⟨c,hc⟩ := hc
    exact fatou_of_constant hc w
  obtain ⟨U,hzU,hU,hL,hn⟩ := mem_fatou_iff.mp hz
  obtain ⟨r,hr,hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hzU)
  let K := closedBall z r
  obtain ⟨F,hF,hN⟩ := normal_restrict hn hrU
  let g := orbitValue f 1
  have eq (x : K) : f x = (g x : Sphere) := by
    obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp (hL (hrU x.property) 1)
    exact hv.symm.trans (congrArg OnePoint.some (orbitValue_of_eq hv.symm).symm)
  have gC : Continuous (fun x : K => g x) := continuous_iff_continuousAt.mpr fun x =>
    (analyticAt_orbitValue hf 1 (hL (hrU x.property) 1)).continuousAt.comp
      continuous_subtype_val.continuousAt
  let S := g '' K
  let e : C(K,S) := ⟨fun x => ⟨g x,mem_image_of_mem _ x.property⟩,gC.subtype_mk _⟩
  have sur : Function.Surjective e := by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have hSL : S ⊆ live f := by
    rintro _ ⟨x,hx,rfl⟩
    exact (live_step_iff (eq ⟨x,hx⟩)).mp (hL (hrU hx))
  let G := liveMap hf hSL
  have hN' : NormalIteratesOn f S := by
    refine ⟨G,fun _ _ => rfl,fun u => ?_⟩
    obtain ⟨v,hv,h,hlim⟩ := hN (fun n => u n + 1)
    let H (x : S) := h ((sur x).choose)
    have agree (x : K) : H (e x) = h x := by
      let b := (sur (e x)).choose
      have heb : e b = e x := (sur (e x)).choose_spec
      apply tendsto_nhds_unique (hlim.eval_const b)
      apply (hlim.eval_const x).congr
      intro i
      rw [hF,hF,time_succ_first (eq x),time_succ_first (eq b)]
      exact congrArg (atTime f _) (congrArg Subtype.val heb).symm
    have hcont : Continuous H := (e.continuous.isClosedMap.isQuotientMap e.continuous sur).continuous_iff.mpr
      (h.continuous.congr fun x => (agree x).symm)
    refine ⟨v,hv,⟨H,hcont⟩,tendsto_nhds_compactOpen.mpr ?_⟩
    intro T hT O hO hTO
    have pre : IsCompact (e ⁻¹' T) := (hT.isClosed.preimage e.continuous).isCompact
    have into : MapsTo h (e ⁻¹' T) O := fun x hx => agree x ▸ hTO hx
    filter_upwards [tendsto_nhds_compactOpen.mp hlim _ pre _ hO into] with i hi
    intro x hx
    obtain ⟨b,rfl⟩ := sur x
    have h' := hi (show b ∈ e ⁻¹' T from hx)
    rwa [hF,time_succ_first (eq b)] at h'
  let W := finiteImage f 1 (ball z r)
  have sub : W ⊆ S := by
    rintro y ⟨x,hx,hxy⟩
    have hxK := ball_subset_closedBall hx
    exact ⟨x,hxK,OnePoint.coe_injective ((eq ⟨x,hxK⟩).symm.trans hxy)⟩
  exact mem_fatou_iff.mpr ⟨W,⟨z,mem_ball_self hr,he⟩,finiteImage_open hf hc isOpen_ball 1,
    sub.trans hSL,normal_restrict hN' sub⟩

/-- Finite-time complete invariance. A finite endpoint suffices to guard all earlier steps. -/
theorem julia_atTime_iff (hf : SphericalMeromorphic f) {n : ℕ}
    (he : atTime f n z = (w : Sphere)) : z ∈ julia f ↔ w ∈ julia f := by
  induction n generalizing z with
  | zero =>
    have e : z = w := OnePoint.coe_injective he
    rw [e]
  | succ n ih =>
    by_cases dead : f z = ∞
    · have fix := Function.iterate_fixed (f := step f) (show step f ∞ = ∞ from rfl) n
      change (step f)^[n+1] (z : Sphere) = _ at he
      rw [Function.iterate_succ_apply] at he
      change (step f)^[n] (f z) = _ at he
      rw [dead] at he
      exact False.elim (OnePoint.coe_ne_infty w (he.symm.trans fix))
    obtain ⟨v,hv⟩ := OnePoint.ne_infty_iff_exists.mp dead
    have hn := (time_succ_first hv.symm n).symm.trans he
    exact (not_congr ⟨fatou_image hf hv.symm,fatou_of_image hf hv.symm⟩).trans (ih hn)

/-- Pull a super-exponential escaping orbit back by any prescribed number of finite steps. -/
theorem skeleton_before (hf : SphericalMeromorphic f) {n : ℕ}
    (he : atTime f n z = (w : Sphere)) (hw : w ∈ skeleton f) : z ∈ skeleton f := by
  obtain ⟨⟨⟨a,ha,hlim⟩,hJ⟩,M,hM⟩ := hw
  have finite (j : ℕ) : atTime f j z ≠ ∞ := by
    by_cases h : j ≤ n
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
      intro hd
      have fix := Function.iterate_fixed (f := step f) (show step f ∞ = ∞ from rfl) k
      have bad : atTime f n z = ∞ := by
        rw [hk,Nat.add_comm,atTime,Function.iterate_add_apply]
        exact (congrArg ((step f)^[k]) hd).trans fix
      exact OnePoint.coe_ne_infty w (he.symm.trans bad)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      rw [Nat.add_comm,atTime_add_of_eq he,ha]
      exact OnePoint.coe_ne_infty _
  choose b hb using fun j => OnePoint.ne_infty_iff_exists.mp (finite j)
  have htail (k : ℕ) : b (k+n) = a k :=
    OnePoint.coe_injective ((hb _).trans ((atTime_add_of_eq he k).trans (ha k)))
  have blim : Tendsto (fun k => ‖b k‖) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat n).mp
    simpa only [htail] using hlim
  refine ⟨⟨⟨b,fun j => (hb j).symm,blim⟩,(julia_atTime_iff hf he).mpr hJ⟩,n+M,fun t => ?_⟩
  obtain ⟨v,hv,hbnd⟩ := hM t
  exact ⟨v,(by rw [show n + M + t = (M+t)+n by omega,atTime_add_of_eq he]; exact hv),hbnd⟩

/-- Forward invariance of the shifted escaping skeleton along every finite orbit segment. -/
theorem skeleton_after (hf : SphericalMeromorphic f) {n : ℕ}
    (he : atTime f n z = (w : Sphere)) (hz : z ∈ skeleton f) : w ∈ skeleton f := by
  obtain ⟨⟨⟨a,ha,hlim⟩,hJ⟩,M,hM⟩ := hz
  have shift (k : ℕ) := (atTime_add_of_eq he k).symm.trans (ha (k+n))
  refine ⟨⟨⟨fun k => a (k+n),shift,hlim.comp (tendsto_add_atTop_nat n)⟩,
    (julia_atTime_iff hf he).mp hJ⟩,M,fun t => ?_⟩
  obtain ⟨v,hv,hl⟩ := hM (t+n)
  refine ⟨v,(atTime_add_of_eq he (M+t)).symm.trans (by simpa only [Nat.add_assoc] using hv), ?_⟩
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) (by omega))).trans hl

end Escaping.MeroJulia
