/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingDisks
public import Escaping.Dynamics.PoleChasingPullback
public import Escaping.Dynamics.PoleChasingJulia
public import Escaping.Dynamics.PoleChasingMeromorphic

/-! # Section 2. Pole chasing at any prescribed escape rate -/

@[expose] public section
namespace Escaping.PoleChasing

open Set Metric Filter Orbit
open scoped Topology OnePoint

variable {f : ℂ → Sphere}

/-- For any prescribed lower bounds there is a single actual orbit exceeding them, strictly
increasing in modulus, escaping to infinity, and contained in the closure of the prepoles. -/
theorem fast_orbit (hf : SphericalMeromorphic f) (hinf : (poles f).Infinite) (B : ℕ → ℝ) :
    ∃ a : ℕ → ℂ, (∀ n, atTime f n (a 0) = (a n : Sphere)) ∧
      (∀ n, a n ∈ closure ((live f)ᶜ)) ∧ (∀ n, B n < ‖a n‖) ∧
      StrictMono (fun n => ‖a n‖) ∧ Tendsto (fun n => ‖a n‖) atTop atTop := by
  obtain ⟨d, hlarge, hout, hcover⟩ := exists_pole_disks hf hinf B
  obtain ⟨z, a, htime, hmem⟩ := compact_prepole_pullback hf.continuous (fun i => (d i).carrier)
    (fun i => isCompact_closedBall ..) (fun i => ⟨(d i).center, mem_closedBall_self (d i).pos.le,
      fun hl => hl 1 (show atTime f 1 (d i).center = ∞ from (d i).pole)⟩)
    (fun i w hw => by
      obtain ⟨v, hv, _, he⟩ := hcover i w hw
      exact ⟨v, ball_subset_closedBall hv, he⟩)
  have h0 : z = a 0 := OnePoint.coe_injective (htime 0)
  have hg (n : ℕ) := hlarge n (a n) (hmem n).1
  refine ⟨a, h0 ▸ htime, fun n => (hmem n).2, fun n => (le_max_right ..).trans_lt (hg n),
    strictMono_nat_of_lt_succ (fun n => hout n _ (hmem n).1 _ (hmem (n + 1)).1), ?_⟩
  exact tendsto_atTop_mono (fun n => (le_max_left ..).trans (hg n).le) tendsto_natCast_atTop_atTop

/-- The three consecutive targets satisfy the shifted bounds of the printed proposition.
Julia membership at each time follows from the same nested pullback through prepoles. -/
theorem target_triple (hf : SphericalMeromorphic f) (hinf : (poles f).Infinite) (R : ℝ) :
    ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, p i ∈ skeleton f) ∧
      (∀ i : Fin 2, f (p i.castSucc) = (p i.succ : Sphere)) ∧
      ∀ (i : Fin 3) (j : ℕ), ∃ w : ℂ, atTime f j (p i) = w ∧ w ∈ julia f ∧
        max (R + 1) (Real.exp ((2 : ℝ) ^ (j + i.val + 1))) < ‖w‖ := by
  let B (n : ℕ) := max (R + 1) (Real.exp ((2 : ℝ) ^ (n + 1)))
  obtain ⟨a, ht, hJ, hB, hmono, hlim⟩ := fast_orbit hf hinf B
  have shift (i j : ℕ) : atTime f j (a i) = (a (j + i) : Sphere) := by
    change (step f)^[j] (a i : Sphere) = _
    rw [← ht i]
    simpa only [atTime, Function.iterate_add_apply] using ht (j + i)
  have hjulia (n : ℕ) := prepole_closure_subset_julia f (hJ n)
  refine ⟨fun i => a i.val, fun i k h => Fin.ext (hmono.injective (congrArg norm h)), ?_, ?_, ?_⟩
  · intro i
    have hesc : a i.val ∈ escaping f := ⟨fun j => a (j + i.val), shift i.val,
      hlim.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j i.val) tendsto_id)⟩
    refine ⟨⟨hesc, hjulia _⟩, 0, fun t => ⟨a (t + i.val), by simpa using shift i.val t, ?_⟩⟩
    have hp : (2 : ℝ) ^ (t + 1) ≤ 2 ^ (t + i.val + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact ((Real.exp_le_exp.mpr hp).trans (le_max_right ..)).trans (hB _).le
  · intro i
    change f (a i.val) = (a (i.val + 1) : Sphere)
    have h := shift i.val 1
    change f (a i.val) = (a (1 + i.val) : Sphere) at h
    rwa [Nat.add_comm] at h
  · exact fun i j => ⟨a (j + i.val), shift i.val j, hjulia _, hB _⟩

/-- Arbitrarily fast escape for every mathlib meromorphic function with infinitely many
negative-order poles. Each iterate remains in the Julia set. -/
theorem meromorphic_fast_orbit {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (hinf : {a | meromorphicOrderAt g a < 0}.Infinite) (B : ℕ → ℝ) :
    ∃ z ∈ escaping (sphericalValue g) ∩ julia (sphericalValue g), ∃ a : ℕ → ℂ,
      (∀ n, atTime (sphericalValue g) n z = (a n : Sphere)) ∧
      ∀ n, a n ∈ julia (sphericalValue g) ∧ B n < ‖a n‖ := by
  obtain ⟨a, ht, hc, hB, _, hlim⟩ := fast_orbit (sphericalMeromorphic_of_meromorphicOn hg)
    (poles_sphericalValue g ▸ hinf) B
  have hj (n : ℕ) := prepole_closure_subset_julia _ (hc n)
  exact ⟨a 0, ⟨⟨a, ht, hlim⟩, hj 0⟩, a, ht, fun n => ⟨hj n, hB n⟩⟩

/-- The elementary pole-chasing proposition for a mathlib meromorphic function, using only
global meromorphicity and infinitude of its actual negative-order poles. -/
theorem meromorphic_target_triple {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (hinf : {a | meromorphicOrderAt g a < 0}.Infinite) (R : ℝ) :
    ∃ p : Fin 3 → ℂ, Function.Injective p ∧ (∀ i, p i ∈ skeleton (sphericalValue g)) ∧
      (∀ i : Fin 2, sphericalValue g (p i.castSucc) = (p i.succ : Sphere)) ∧
      ∀ (i : Fin 3) (j : ℕ), ∃ w : ℂ, atTime (sphericalValue g) j (p i) = w ∧
        w ∈ julia (sphericalValue g) ∧ max (R + 1) (Real.exp ((2 : ℝ) ^ (j + i.val + 1))) < ‖w‖ :=
  target_triple (sphericalMeromorphic_of_meromorphicOn hg) (poles_sphericalValue g ▸ hinf) R

end Escaping.PoleChasing

