/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.DST.Hierarchy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

/-! # Borel bounds for plane maps with spherical poles -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Metric
open scoped OnePoint Topology

namespace Orbit
abbrev Sphere := OnePoint ℂ

/-- Infinity is absorbing solely to record that a finite orbit has stopped. -/
def step (f : ℂ → Sphere) : Sphere → Sphere := OnePoint.rec ∞ f
def atTime (f : ℂ → Sphere) (n : ℕ) (z : ℂ) := (step f)^[n] (z : Sphere)
def live (f : ℂ → Sphere) := {z | ∀ n, atTime f n z ≠ ∞}

def escaping (f : ℂ → Sphere) : Set ℂ :=
  {z | ∃ a : ℕ → ℂ, (∀ n, atTime f n z = a n) ∧ Tendsto (fun n => ‖a n‖) atTop atTop}

def bounded (f : ℂ → Sphere) : Set ℂ :=
  {z | ∃ (a : ℕ → ℂ) (M : ℕ), (∀ n, atTime f n z = a n) ∧ ∀ n, ‖a n‖ ≤ M}

def bungee (f : ℂ → Sphere) := live f \ (escaping f ∪ bounded f)

private theorem dead (f : ℂ → Sphere) (n : ℕ) : (step f)^[n] ∞ = ∞ :=
  Function.iterate_fixed (f := step f) (show step f ∞ = ∞ from rfl) n

/-- The finite preimage after n steps automatically excludes all earlier prepoles. -/
def pull (f : ℂ → Sphere) (n : ℕ) (U : Set ℂ) := (atTime f n) ⁻¹' (OnePoint.some '' U)

theorem pull_succ (f : ℂ → Sphere) (n : ℕ) (U : Set ℂ) :
    pull f (n+1) U = f ⁻¹' (OnePoint.some '' pull f n U) := by
  ext z
  change (step f)^[n+1] (z : Sphere) ∈ OnePoint.some '' U ↔ _
  rw [Function.iterate_succ_apply]
  change (step f)^[n] (f z) ∈ OnePoint.some '' U ↔ f z ∈ OnePoint.some '' pull f n U
  rcases eq_or_ne (f z) ∞ with h|h
  · rw [h,dead]; simp
  · obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp h
    rw [← hw]
    simp [pull,atTime]

theorem open_pull (f : ℂ → Sphere) (hf : Continuous f) (n : ℕ) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (pull f n U) := by
  induction n with
  | zero =>
    have e : pull f 0 U = U := by
      ext z; change (z : Sphere) ∈ OnePoint.some '' U ↔ z ∈ U
      simp
    rwa [e]
  | succ n ih => rw [pull_succ]; exact (OnePoint.isOpenMap_coe _ ih).preimage hf

theorem live_gδ (f : ℂ → Sphere) (hf : Continuous f) : IsGδ (live f) := by
  have e : live f = ⋂ n : ℕ, pull f n univ := by
    ext z
    simp only [live,mem_ofPred_eq,mem_iInter,pull,mem_preimage,image_univ,mem_range,
      OnePoint.ne_infty_iff_exists]
  rw [e]
  exact IsGδ.iInter_of_isOpen fun n => open_pull f hf n isOpen_univ

/-- The complement of each finite-level prepole set is open. -/
theorem closed_prepoles (f : ℂ → Sphere) (hf : Continuous f) (n : ℕ) :
    IsClosed {z | atTime f n z = ∞} := by
  have e : {z | atTime f n z = ∞} = (pull f n univ)ᶜ := by
    ext z
    change atTime f n z = ∞ ↔ ¬ atTime f n z ∈ OnePoint.some '' univ
    rw [image_univ,mem_range,← OnePoint.ne_infty_iff_exists,not_ne_iff]
  rw [e]
  exact (open_pull f hf n isOpen_univ).isClosed_compl

def tailLarge (f : ℂ → Sphere) (m N : ℕ) : Set ℂ := ⋂ n ≥ N, (pull f n (ball 0 m))ᶜ

theorem escaping_formula (f : ℂ → Sphere) :
    escaping f = live f ∩ ⋂ m, ⋃ N, tailLarge f m N := by
  ext z
  constructor
  · rintro ⟨a,ha,lim⟩
    refine ⟨fun n => (ha n) ▸ OnePoint.coe_ne_infty _, mem_iInter.mpr fun m => ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_atTop.mp lim (m:ℝ))
    refine mem_iUnion.mpr ⟨N,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
    rintro ⟨w,hw,he⟩
    have hwa : w = a n := OnePoint.coe_injective (he.trans (ha n))
    exact (hN n hn).not_gt (by simpa [mem_ball,dist_zero_right,hwa] using hw)
  · rintro ⟨livez,tail⟩
    choose a ha using fun n => OnePoint.ne_infty_iff_exists.mp (livez n)
    refine ⟨a,fun n => (ha n).symm,tendsto_atTop.mpr fun b => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_ge b
    obtain ⟨N,hN⟩ := mem_iUnion.mp (mem_iInter.mp tail m)
    apply eventually_atTop.mpr
    refine ⟨N,fun n hn => hm.trans ?_⟩
    by_contra! small
    exact (mem_iInter.mp (mem_iInter.mp hN n) hn) ⟨a n,by simpa [mem_ball,dist_zero_right] using small,ha n⟩

theorem escaping_pi₃ (f : ℂ → Sphere) (hf : Continuous f) : Pi₃ (escaping f) := by
  obtain ⟨O,hO,hl⟩ := (live_gδ f hf).eq_iInter_nat
  rw [escaping_formula,hl]
  use fun m => O m ∩ ⋃ N, tailLarge f m N
  constructor
  · intro m
    obtain ⟨F,hF,hFO⟩ : Sigma₂ (O m) := by
      simpa only [compl_compl] using sigma₂_compl_of_isGδ (hO m).isClosed_compl.isGδ
    let H (n : ℕ) := ⋃ i : Fin (n+1), F i
    have hH (n : ℕ) : IsClosed (H n) := isClosed_iUnion_of_finite fun i => hF i
    have hT (N) : IsClosed (tailLarge f m N) :=
      isClosed_iInter fun n => isClosed_iInter fun _ => (open_pull f hf n isOpen_ball).isClosed_compl
    refine ⟨fun n => H n ∩ tailLarge f m n, fun n => (hH n).inter (hT n),?_⟩
    ext z
    simp only [hFO,mem_inter_iff,mem_iUnion,H]
    constructor
    · rintro ⟨⟨i,hi⟩,N,hN⟩
      let n := max i N
      refine ⟨n,⟨⟨i,Nat.lt_succ_of_le (le_max_left ..)⟩,hi⟩,?_⟩
      exact mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
        mem_iInter.mp (mem_iInter.mp hN j) ((le_max_right ..).trans hj)
    · rintro ⟨n,⟨i,hi⟩,hn⟩
      exact ⟨⟨i,hi⟩,n,hn⟩
  · ext z; simp [forall_and]

/-- Surviving the first n steps inside a compact disk is a compact condition,
even when f has poles and its absorbing extension is discontinuous at infinity. -/
def diskSurvivors (f : ℂ → Sphere) (M : ℕ) : ℕ → Set ℂ
  | 0 => closedBall 0 M
  | n+1 => closedBall 0 M ∩ f ⁻¹' (OnePoint.some '' diskSurvivors f M n)

theorem compact_diskSurvivors (f : ℂ → Sphere) (hf : Continuous f) (M n : ℕ) :
    IsCompact (diskSurvivors f M n) := by
  induction n with
  | zero => exact isCompact_closedBall ..
  | succ n ih =>
    exact (isCompact_closedBall (0:ℂ) (M:ℝ)).inter_right
      ((ih.image OnePoint.continuous_coe).isClosed.preimage hf)

theorem mem_diskSurvivors (f : ℂ → Sphere) (M n : ℕ) (z : ℂ) :
    z ∈ diskSurvivors f M n ↔ ∀ j ≤ n, ∃ w : ℂ, ‖w‖ ≤ M ∧ (w : Sphere) = atTime f j z := by
  induction n generalizing z with
  | zero => simp [diskSurvivors,atTime,mem_closedBall,dist_zero_right]
  | succ n ih =>
    constructor
    · rintro ⟨hz,w,hw,he⟩ j hj
      cases j with
      | zero => exact ⟨z,by simpa [mem_closedBall] using hz,rfl⟩
      | succ j =>
        obtain ⟨v,hv,eq⟩ := (ih w).mp hw j (Nat.le_of_succ_le_succ hj)
        refine ⟨v,hv,?_⟩
        simpa only [atTime,Function.iterate_succ_apply,show step f (z : Sphere) = f z from rfl,← he] using eq
    · intro hall
      have hz := hall 0 (Nat.zero_le _)
      obtain ⟨v,hv,eq⟩ := hall 1 (by omega)
      change (v : Sphere) = f z at eq
      refine ⟨?_,v,(ih v).mpr ?_,eq⟩
      · simpa [atTime,mem_closedBall,dist_zero_right] using hz
      · intro j hj
        simpa only [atTime,Function.iterate_succ_apply,show step f (z : Sphere) = f z from rfl,← eq] using
          hall (j+1) (Nat.succ_le_succ hj)

theorem bounded_sigma₂ (f : ℂ → Sphere) (hf : Continuous f) : Sigma₂ (bounded f) := by
  refine ⟨fun M => ⋂ n, diskSurvivors f M n, fun M => isClosed_iInter
    (fun n => (compact_diskSurvivors f hf M n).isClosed),?_⟩
  ext z
  constructor
  · rintro ⟨a,M,ha,hM⟩
    exact mem_iUnion.mpr ⟨M,mem_iInter.mpr fun n => (mem_diskSurvivors f M n z).mpr
      (fun j _ => ⟨a j,hM j,(ha j).symm⟩)⟩
  · intro hz
    obtain ⟨M,hM⟩ := mem_iUnion.mp hz
    choose a h using fun j => (mem_diskSurvivors f M j z).mp (mem_iInter.mp hM j) j le_rfl
    exact ⟨a,M,fun n => (h n).2.symm,fun n => (h n).1⟩

theorem bungee_sigma₃ (f : ℂ → Sphere) (hf : Continuous f) : Sigma₃ (bungee f) := by
  obtain ⟨G,hG,e⟩ := (escaping_pi₃ f hf).compl_sigma₃
  refine ⟨fun n => live f ∩ (G n ∩ (bounded f)ᶜ),fun n => (live_gδ f hf).inter
    ((hG n).inter (bounded_sigma₂ f hf).compl_isGδ),?_⟩
  ext z
  have he : z ∉ escaping f ↔ ∃ n, z ∈ G n := by change z ∈ (escaping f)ᶜ ↔ _; rw [e,mem_iUnion]
  simp only [bungee,Set.mem_sdiff,mem_union,mem_iUnion,mem_inter_iff,mem_compl_iff,not_or,he]
  aesop

end Orbit
end Escaping
