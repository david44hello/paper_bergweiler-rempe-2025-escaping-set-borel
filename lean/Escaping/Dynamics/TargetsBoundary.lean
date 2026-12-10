/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Closed exterior fast levels and distinct escaping iterates -/

@[expose] public section
namespace Escaping.Targets
open Set Filter Metric
open scoped Topology

/-- An exterior fast level is closed even if the function is discontinuous at its poles.
Each finite survival condition cuts out a closed subset on which the next iterate is safe. -/
theorem closed_exterior_level {f : ℂ → ℂ} {P : ℝ} (hf : ContinuousOn f {z | P < ‖z‖})
    (a : ℕ → ℝ) (ha : ∀ n, P < a n) : IsClosed {z : ℂ | ∀ n, a n ≤ ‖f^[n] z‖} := by
  let E (i m : ℕ) := {z : ℂ | ∀ j ≤ m, a (i+j) ≤ ‖f^[j] z‖}
  have hE (i m : ℕ) : IsClosed (E i m) := by
    induction m generalizing i with
    | zero => simpa [E] using (isClosed_le continuous_const continuous_norm : IsClosed {z : ℂ | a i ≤ ‖z‖})
    | succ m ih =>
      let K := {z : ℂ | a i ≤ ‖z‖}
      have he : E i (m+1) = K ∩ f ⁻¹' E (i+1) m := by
        ext z
        constructor
        · intro hz
          change ∀ j ≤ m+1, a (i+j) ≤ ‖f^[j] z‖ at hz
          refine ⟨by simpa [K] using hz 0 (Nat.zero_le _), ?_⟩
          intro j hj
          simpa only [Function.iterate_succ_apply, Nat.add_right_comm i 1 j, Nat.add_assoc] using
            hz (j+1) (Nat.succ_le_succ hj)
        · rintro ⟨hz, hzf⟩ j hj
          change ∀ j ≤ m, a (i+1+j) ≤ ‖f^[j] (f z)‖ at hzf
          cases j with
          | zero => simpa [K] using hz
          | succ j =>
            simpa only [Function.iterate_succ_apply, Nat.add_right_comm i 1 j, Nat.add_assoc] using
              hzf j (Nat.le_of_succ_le_succ hj)
      rw [he]
      exact (hf.mono (fun _ hz => (ha i).trans_le hz)).preimage_isClosed_of_isClosed
        (isClosed_le continuous_const continuous_norm) (ih (i+1))
  have he : {z : ℂ | ∀ n, a n ≤ ‖f^[n] z‖} = ⋂ m, E 0 m := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, E, Nat.zero_add]
    exact ⟨fun h _ j _ => h j, fun h n => h n n le_rfl⟩
  rw [he]
  exact isClosed_iInter (hE 0)

/-- Every escaping orbit has pairwise distinct iterates. -/
theorem injective_iterates_of_norm_tendsto {f : ℂ → ℂ} {x : ℂ}
    (he : Tendsto (fun n : ℕ => ‖f^[n] x‖) atTop atTop) :
    Function.Injective (fun n : ℕ => f^[n] x) := by
  suffices aux : ∀ {i j : ℕ}, i < j → f^[i] x ≠ f^[j] x by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (aux h hij).elim
    · exact h
    · exact (aux h hij.symm).elim
  intro i j hij h
  have hp : Function.IsPeriodicPt f (j-i) (f^[i] x) := by
    change f^[j-i] (f^[i] x) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact h.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually_gt_atTop ‖f^[i] x‖)
  have hbig : N ≤ (j-i)*N+i := by
    have := Nat.mul_le_mul_right N (show 1 ≤ j-i by omega)
    omega
  have eq : f^[(j-i)*N+i] x = f^[i] x := (Function.iterate_add_apply ..).trans (hp.mul_const N).eq
  exact (hN _ hbig).ne (congrArg norm eq).symm

end Escaping.Targets
