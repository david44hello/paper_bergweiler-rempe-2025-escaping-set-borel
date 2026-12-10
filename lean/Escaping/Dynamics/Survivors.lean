/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.DipSphere
public import Escaping.Dynamics.PoleChasingJulia
public import Escaping.Dynamics.Readout
import Escaping.Dynamics.MeroJuliaNormal
import Escaping.Dynamics.MeroJuliaOpen

/-! # Open finite iterates at Julia points with surviving orbits -/

@[expose] public section
noncomputable section
namespace Escaping.Orbit
open Set Filter Topology Metric PoleChasing Dip
open scoped OnePoint Topology

variable {f : ℂ → Sphere} {z w : ℂ}

theorem atTime_add_of_eq {s : ℕ} (hw : atTime f s z = (w : Sphere)) (j : ℕ) :
    atTime f (s+j) z = atTime f j w := by
  rw [Nat.add_comm s]
  exact (Function.iterate_add_apply _ _ _ _).trans (congrArg ((step f)^[j]) hw)

theorem live_shift {s : ℕ} (hw : atTime f s z = (w : Sphere)) :
    z ∈ live f ↔ w ∈ live f := by
  constructor
  · intro hz n
    rw [← atTime_add_of_eq hw]; exact hz _
  · intro hw' n
    rcases le_total s n with h|h
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [atTime_add_of_eq hw]; exact hw' _
    · intro he
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      have hfixed := Function.iterate_fixed (f := step f) (show step f ∞ = ∞ from rfl) j
      have eq : atTime f (n+j) z = ∞ := by
        rw [atTime,Nat.add_comm n,Function.iterate_add_apply]
        exact (congrArg _ he).trans hfixed
      exact OnePoint.coe_ne_infty w (hw.symm.trans eq)

theorem finite_orbitValue (hl : z ∈ live f) (s : ℕ) : atTime f s z = (orbitValue f s z : Sphere) := by
  obtain ⟨w,he⟩ := OnePoint.ne_infty_iff_exists.mp (hl s)
  rw [orbitValue_of_eq he.symm,he]

theorem escaping_live_iff : z ∈ escaping f ↔ z ∈ live f ∧ Tendsto (fun n => ‖orbitValue f n z‖) atTop atTop := by
  constructor
  · rintro ⟨a,h,lim⟩
    exact ⟨fun n => h n ▸ OnePoint.coe_ne_infty _,by simpa only [orbitValue_of_eq (h _)] using lim⟩
  · rintro ⟨hz,lim⟩
    exact ⟨_,finite_orbitValue hz,lim⟩

theorem bounded_live_iff : z ∈ bounded f ↔ z ∈ live f ∧ ∃ M : ℕ, ∀ n, ‖orbitValue f n z‖ ≤ M := by
  constructor
  · rintro ⟨a,M,h,b⟩
    exact ⟨fun n => h n ▸ OnePoint.coe_ne_infty _,M,fun n => by rw [orbitValue_of_eq (h n)]; exact b n⟩
  · rintro ⟨hz,M,b⟩
    exact ⟨_,M,finite_orbitValue hz,b⟩

theorem live_of_unbounded (h : ¬ ∃ M : ℕ, ∀ n, ‖orbitValue f n z‖ ≤ M) : z ∈ live f := by
  classical
  by_contra! dead
  obtain ⟨n,hn⟩ : ∃ n, atTime f n z = ∞ := by simpa [live] using dead
  let M := ∑ j ∈ Finset.range n, ‖orbitValue f j z‖
  obtain ⟨K,hK⟩ := exists_nat_ge M
  apply h
  refine ⟨K,fun j => ?_⟩
  by_cases hj : j < n
  · exact (Finset.single_le_sum (fun i _ => norm_nonneg (orbitValue f i z)) (Finset.mem_range.mpr hj)).trans hK
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    have he : atTime f (n+i) z = ∞ := by
      rw [atTime,Nat.add_comm n,Function.iterate_add_apply]
      exact (congrArg ((step f)^[i]) hn).trans (Function.iterate_fixed (f := step f) (show step f ∞ = ∞ from rfl) i)
    simp [orbitValue,he]

/-- Finite iterates map neighborhoods of surviving Julia points onto neighborhoods. -/
theorem finite_iterate_openAt (hf : SphericalMeromorphic f) (hz : z ∈ PoleChasing.julia f)
    (hl : z ∈ live f) (s : ℕ) : 𝓝 (orbitValue f s z) ≤ map (orbitValue f s) (𝓝 z) := by
  have hn : ¬ ∃ c : ℂ, ∀ x, f x = (c : Sphere) := by
    rintro ⟨c,hc⟩
    exact hz (MeroJulia.fatou_of_constant hc z)
  intro V hV
  obtain ⟨O,sub,op,zo⟩ := _root_.mem_nhds_iff.mp (show (orbitValue f s) ⁻¹' V ∈ 𝓝 z from hV)
  apply mem_of_superset ((MeroJulia.finiteImage_open hf hn op s).mem_nhds
    (show orbitValue f s z ∈ MeroJulia.finiteImage f s O from ⟨z,zo,finite_orbitValue hl s⟩))
  rintro y ⟨x,hx,he⟩
  exact (orbitValue_of_eq he) ▸ sub hx

end Escaping.Orbit
