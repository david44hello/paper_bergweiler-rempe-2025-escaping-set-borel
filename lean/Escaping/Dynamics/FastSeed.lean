/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Julia
public import Escaping.Dynamics.Pullback
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Invariant fast Julia seeds, target pairs and the increasing ladder -/

@[expose] public section
noncomputable section
namespace Escaping.Julia
open Set Filter Metric Topology Itinerary

variable (f : ℂ → ℂ) (hf : Continuous f) (b : ℕ → ℝ)

def seeds := julia f hf ∩ {z | dominates f b z}

theorem dominates_image (hb : Monotone b) (z : ℂ) :
    dominates f b (f z) ↔ dominates f b z := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨L+1,fun n => ?_⟩
    rw [show L+1+n=(L+n)+1 by omega,Function.iterate_succ_apply]
    exact h n
  · rintro ⟨L,h⟩
    refine ⟨L,fun n => ?_⟩
    rw [← Function.iterate_succ_apply]
    exact (hb (Nat.le_succ n)).trans (by rw [show (L+n).succ = L+(n+1) by omega]; exact h (n+1))

theorem seeds_invariant (ho : IsOpenMap f) (hb : Monotone b) (z : ℂ) :
    f z ∈ seeds f hf b ↔ z ∈ seeds f hf b :=
  and_congr (invariant hf ho z) (dominates_image f b hb z)

theorem escape_of_dominates {z : ℂ} (h : dominates f b z) (grow : Tendsto b atTop atTop) :
    Tendsto (fun n => ‖f^[n] z‖) atTop atTop := by
  obtain ⟨L,hL⟩ := h
  apply Filter.tendsto_atTop.mpr
  intro R
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp grow R)
  refine eventually_atTop.mpr ⟨L+N,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show L ≤ n by omega)
  exact (hN i (by omega)).trans (hL i)

theorem tail_targets (ho : IsOpenMap f) (hb : Monotone b) (grow : Tendsto b atTop atTop)
    {z : ℂ} (hz : z ∈ seeds f hf b) (R : ℝ) :
    ∃ a ∈ seeds f hf b, ∃ c ∈ seeds f hf b, a ≠ c ∧
      (∀ n, R < ‖f^[n] a‖) ∧ ∀ n, R < ‖f^[n] c‖ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((escape_of_dominates f b hz.2 grow).eventually (eventually_gt_atTop R))
  have mem (n : ℕ) : f^[n] z ∈ seeds f hf b := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact (seeds_invariant f hf b ho hb _).mpr ih
  let a := f^[N] z
  have ha : a ∈ seeds f hf b := mem N
  have haLim := escape_of_dominates f b ha.2 grow
  refine ⟨a,ha,f a,(seeds_invariant f hf b ho hb _).mpr ha,?_,?_,?_⟩
  · intro he
    have hh := haLim.eventually (eventually_gt_atTop ‖a‖)
    obtain ⟨n,hn⟩ := hh.exists
    exact hn.not_ge (by rw [Function.iterate_fixed he.symm n])
  · intro n
    rw [show f^[n] a=f^[n+N] z from (Function.iterate_add_apply ..).symm]
    exact hN _ (by omega)
  · intro n
    rw [← Function.iterate_succ_apply,show f^[n+1] a=f^[n+1+N] z from (Function.iterate_add_apply ..).symm]
    exact hN _ (by omega)

/-- Each pair of targets starts below the next cutoff and remains above
the current cutoff for the rest of its orbit. -/
structure TargetLadder where
  r : ℕ → ℝ
  one_le : ∀ i, 1 ≤ r i
  inc : Monotone r
  unbounded : Tendsto r atTop atTop
  first : ℕ → ℂ
  second : ℕ → ℂ
  first_mem : ∀ i, first i ∈ seeds f hf b
  second_mem : ∀ i, second i ∈ seeds f hf b
  ne : ∀ i, first i ≠ second i
  above : ∀ i n, r i + 1 < ‖f^[n] (first i)‖ ∧ r i + 1 < ‖f^[n] (second i)‖
  next : ∀ i, max ‖first i‖ ‖second i‖ + 2 = r (i+1)

def targetLadder (ho : IsOpenMap f) (hb : Monotone b) (grow : Tendsto b atTop atTop)
    {z : ℂ} (hz : z ∈ seeds f hf b) : TargetLadder f hf b := by
  choose a ha c hc ne high high' using fun R => tail_targets f hf b ho hb grow hz (R+1)
  let step (R : ℝ) := max ‖a R‖ ‖c R‖ + 2
  let r (i : ℕ) := step^[i] 1
  have suc (i) : r (i+1) = step (r i) := Function.iterate_succ_apply' .. 
  have add (i) : r i + 1 ≤ r (i+1) := by
    rw [suc]
    have h : r i + 1 < ‖a (r i)‖ := high (r i) 0
    dsimp [step]; linarith [le_max_left ‖a (r i)‖ ‖c (r i)‖]
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by linarith [add i])
  have natle (i : ℕ) : (i:ℝ) ≤ r i := by
    induction i with
    | zero => simp [r]
    | succ i ih => push_cast; linarith [add i]
  exact ⟨r,fun i => (mono (Nat.zero_le i) : r 0 ≤ r i),mono,
    tendsto_atTop_mono natle tendsto_natCast_atTop_atTop,
    fun i => a (r i),fun i => c (r i),fun i => ha _,fun i => hc _,fun i => ne _,
    fun i n => ⟨high _ _,high' _ _⟩,fun i => (suc i).symm⟩

end Escaping.Julia
