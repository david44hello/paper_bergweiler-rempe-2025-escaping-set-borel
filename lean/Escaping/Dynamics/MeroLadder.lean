/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Survivors
public import Escaping.Analysis.DipUniversal

/-! # Target ladders for true meromorphic iterates -/

@[expose] public section
noncomputable section
namespace Escaping.Orbit
open Set Filter Metric Topology PoleChasing Dip

def ThreeTargets (f : ℂ → Sphere) : Prop := ∀ R : ℝ, ∃ p : Fin 3 → ℂ, Function.Injective p ∧
  ∀ i, p i ∈ skeleton f ∧ ∀ n, R+1 < ‖orbitValue f n (p i)‖

theorem skeleton_live {f : ℂ → Sphere} {z : ℂ} (hz : z ∈ skeleton f) : z ∈ live f :=
  (escaping_live_iff.mp hz.1.1).1

theorem skeleton_bound {f : ℂ → Sphere} {z : ℂ} (hz : z ∈ skeleton f) :
    ∃ M : ℕ, ∀ n, Real.exp (2^(n+1) : ℝ) ≤ ‖orbitValue f (M+n) z‖ := by
  obtain ⟨M,hM⟩ := hz.2
  refine ⟨M,fun n => ?_⟩
  obtain ⟨v,he,h⟩ := hM n
  rwa [orbitValue_of_eq he]

structure Ladder (f : ℂ → Sphere) where
  r : ℕ → ℝ
  one_le : ∀ i, 1 ≤ r i
  inc : Monotone r
  grow : Tendsto r atTop atTop
  pts : ℕ → Fin 3 → ℂ
  inj : ∀ i, Function.Injective (pts i)
  mem : ∀ i a, pts i a ∈ skeleton f
  upper : ∀ i a, ‖pts i a‖ < r (i+1)
  lower : ∀ i a n, r i+1 < ‖orbitValue f n (pts i a)‖

def ladder {f : ℂ → Sphere} (ht : ThreeTargets f) : Ladder f := by
  choose p inj h using ht
  let step (R : ℝ) := max ‖p R 0‖ (max ‖p R 1‖ ‖p R 2‖) + 2
  have bound (R) (i : Fin 3) : ‖p R i‖ < step R := by
    have a := le_max_left ‖p R 0‖ (max ‖p R 1‖ ‖p R 2‖)
    have b := le_max_right ‖p R 0‖ (max ‖p R 1‖ ‖p R 2‖)
    have le : ‖p R i‖ ≤ max ‖p R 0‖ (max ‖p R 1‖ ‖p R 2‖) := by
      fin_cases i
      · exact a
      · exact (le_max_left ..).trans b
      · exact (le_max_right ..).trans b
    exact le.trans_lt (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2))
  let r (i : ℕ) := step^[i] 1
  have suc (i) : r (i+1) = step (r i) := Function.iterate_succ_apply' .. 
  have add (i : ℕ) : r i + 1 ≤ r (i+1) := by
    have lo := (h (r i) 0).2 0
    change r i + 1 < ‖p (r i) 0‖ at lo
    exact lo.le.trans ((suc i).symm ▸ (bound (r i) 0).le)
  have mono : Monotone r := monotone_nat_of_le_succ fun i => by linarith [add i]
  have natle (i : ℕ) : (i:ℝ) ≤ r i := by
    induction i with
    | zero => simp [r]
    | succ i ih => push_cast; linarith [add i]
  exact ⟨r,fun i => (mono (Nat.zero_le i) : r 0 ≤ r i),mono,tendsto_atTop_mono natle tendsto_natCast_atTop_atTop,
    fun i => p (r i),fun i => inj _,fun i a => (h _ _).1,fun i a => (suc i).symm ▸ bound (r i) a,
    fun i a n => (h _ _).2 _⟩

def BackwardSeeds (f : ℂ → Sphere) : Prop :=
  ∀ (n : ℕ) (z w : ℂ), atTime f n z = (w : Sphere) → w ∈ skeleton f → z ∈ skeleton f

def ForwardSeeds (f : ℂ → Sphere) : Prop :=
  ∀ n z, z ∈ skeleton f → orbitValue f n z ∈ skeleton f

/-- The meromorphic dip lemma delivers one of the three marked points,
with the whole finite orbit free of poles. -/
theorem Ladder.land {f : ℂ → Sphere} (T : Ladder f) (hf : SphericalMeromorphic f)
    (he : EssentialAtInfinity f) (i : ℕ) {q : ℂ} (hq : q ∈ skeleton f)
    (high : ∀ n, max (T.r (i+1)) (Real.exp (2^(n+1) : ℝ)) ≤ ‖orbitValue f n q‖)
    {W : Set ℂ} (hW : W ∈ 𝓝 q) :
    ∃ w ∈ W, ∃ t : ℕ, ∃ a : Fin 3, atTime f t w = (T.pts i a : Sphere) ∧
      ∀ j ≤ t, T.r i < ‖orbitValue f j w‖ := by
  have R := T.one_le i
  have lo (a : Fin 3) : T.r i < ‖T.pts i a‖ := by
    have h := T.lower i a 0
    change T.r i+1 < ‖T.pts i a‖ at h; linarith
  have gap : T.r i < T.r (i+1) := (lo 0).trans (T.upper i 0)
  obtain ⟨w,hw,t,safe,hit⟩ := universal_meromorphic_dip hf he hW (by linarith : 0 < T.r i)
    hq.1.2 (T.inj i |>.ne (by decide : (0:Fin 3) ≠ 1)) ((T.inj i).ne (by decide : (0:Fin 3) ≠ 2))
    ((T.inj i).ne (by decide : (1:Fin 3) ≠ 2)) (lo 0) (lo 1) (lo 2)
    (fun j => ⟨_,finite_orbitValue (skeleton_live hq) j,gap.trans_le ((le_max_left ..).trans (high j)),
      (le_max_right ..).trans (high j)⟩)
  obtain ⟨a,ha⟩ : ∃ a : Fin 3, atTime f t w = (T.pts i a : Sphere) := by
    rcases hit with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  exact ⟨w,hw,t,a,ha,fun j hj => by obtain ⟨v,hv,hb⟩ := safe j hj; rwa [orbitValue_of_eq hv]⟩

end Escaping.Orbit
