/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.MeroJuliaDensity
public import Escaping.Dynamics.MeroJuliaGrowth

/-! # A super-exponentially escaping Julia point forces essentiality at infinity -/

@[expose] public section
namespace Escaping.MeroJulia
open Set Filter Metric Orbit PoleChasing Dip
open scoped Topology OnePoint

/-- Essentiality follows from an actual skeleton point. If the germ at infinity were
meromorphic, the ratio f(z)/z would either be bounded there, contradicting the prescribed
growth, or grow to infinity, giving a forward-invariant normal exterior. -/
theorem essential_of_skeleton {f : ℂ → Sphere} (hf : SphericalMeromorphic f) {x : ℂ}
    (hx : x ∈ skeleton f) : EssentialAtInfinity f := by
  intro he
  obtain ⟨R,h2,hstep⟩ := invariant_exterior_of_nonessential he hx
  obtain ⟨⟨⟨a,ha,hlim⟩,hJ⟩,_,_⟩ := hx
  let V := {z : ℂ | R < ‖z‖}
  have forward {z : ℂ} (hz : z ∈ V) (n : ℕ) : ∃ w ∈ V, atTime f n z = (w : Sphere) := by
    induction n with
    | zero => exact ⟨z,hz,rfl⟩
    | succ n ih =>
      obtain ⟨w,hw,he⟩ := ih
      obtain ⟨v,hv,hev⟩ := hstep _ hw
      exact ⟨v,hv,(atTime_succ_of_eq he).trans hev⟩
  have hL : V ⊆ live f := by
    intro z hz n
    obtain ⟨w,_,he⟩ := forward hz n
    exact he ▸ OnePoint.coe_ne_infty _
  obtain ⟨n,hn⟩ := (hlim.eventually_gt_atTop R).exists
  obtain ⟨z,hz,j,hit⟩ := hit_on_live_open hf
    (isOpen_lt continuous_const continuous_norm : IsOpen V) hL
    ⟨a n,hn,(julia_atTime_iff hf (ha n)).mp hJ⟩ (zero_ne_one : (0:ℂ) ≠ 1)
  obtain ⟨w,hw,he⟩ := forward hz j
  have hw2 : (2:ℝ) < ‖w‖ := h2.trans_lt hw
  rcases hit with h | h <;> rw [OnePoint.coe_injective (he.symm.trans h)] at hw2 <;> norm_num at hw2

/-- The local target-hit theorem with only a spherical meromorphic map and three known
skeleton targets as input. The landing time can exceed any prescribed lower bound. -/
theorem hit_skeleton_targets {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    {p : Fin 3 → ℂ} (hi : Function.Injective p) (hp : ∀ i, p i ∈ skeleton f)
    {U : Set ℂ} (hU : IsOpen U) (hmeet : (U ∩ julia f).Nonempty) (N : ℕ) :
    ∃ z ∈ U ∩ skeleton f, ∃ n ≥ N, ∃ i, atTime f n z = (p i : Sphere) :=
  hit_skeleton_targets_of_essential hf (essential_of_skeleton hf (hp 0)) hi hp hU hmeet N

theorem julia_subset_closure_skeleton {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    {p : Fin 3 → ℂ} (hi : Function.Injective p) (hp : ∀ i, p i ∈ skeleton f) :
    julia f ⊆ closure (skeleton f) := by
  intro z hz
  apply _root_.mem_closure_iff.mpr
  intro U hU hzu
  obtain ⟨y,hy,_⟩ := hit_skeleton_targets hf hi hp hU ⟨z,hzu,hz⟩ 0
  exact ⟨y,hy⟩

theorem closure_skeleton_eq_julia {f : ℂ → Sphere} (hf : SphericalMeromorphic f)
    {p : Fin 3 → ℂ} (hi : Function.Injective p) (hp : ∀ i, p i ∈ skeleton f) :
    closure (skeleton f) = julia f := by
  have hop : IsOpen (fatou f) := isOpen_sUnion fun _ h => h.1
  exact Subset.antisymm (closure_minimal (fun _ h => h.1.2) hop.isClosed_compl)
    (julia_subset_closure_skeleton hf hi hp)

end Escaping.MeroJulia

