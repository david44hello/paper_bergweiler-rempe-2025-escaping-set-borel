/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Landing

/-! # Simultaneous escape, unboundedness and slow escape on a landing tree -/

@[expose] public section
noncomputable section
namespace Escaping.Itinerary
open Set Metric PiNat Filter Topology

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

theorem embedding_from_local_landings (u : ℕ → X → ℝ) (r rate : ℕ → ℝ)
    (hr : Monotone r) (grow : Tendsto r atTop atTop)
    (valid : ℕ → State X → Prop) (hu : ∀ m p, valid m p → ∀ n, ContinuousAt (u n) p.center)
    (land : CanLand u r rate valid)
    {U : Set X} (hU : IsOpen U) (p : State X) (hp : valid 0 p) (hpU : p.center ∈ U) :
    ∃ f : BaireSeq → X, IsEmbedding f ∧ range f ⊆ U ∧
      (∀ a, Tendsto (fun n => u n (f a)) atTop atTop ↔ a ∈ C₃) ∧
      (∀ a, ¬ ∃ M : ℕ, ∀ n, u n (f a) ≤ M) ∧
      ∀ a, ¬ ∃ L, ∀ n, rate n ≤ u (n+L) (f a) := by
  classical
  obtain ⟨ε,hε,hsub⟩ := isOpen_iff.mp hU p.center hpU
  let root : Node X := ⟨p,0, min 1 ε,lt_min zero_lt_one hε⟩
  let nodes : (l : List ℕ) → {q : Node X // valid l.length q.st} := List.rec
    (motive := fun l : List ℕ => {q : Node X // valid l.length q.st}) ⟨root,hp⟩
    (fun a l prev =>
      let h := choose_family hu land l.length prev.val prev.property
      ⟨h.choose a,(h.choose_spec.1 a).1⟩)
  let q (l) := (nodes l).val
  let V (l) := ball (q l).st.center (q l).rad
  have spec (l : List ℕ) (a : ℕ) := ((choose_family hu land l.length (q l) (nodes l).property).choose_spec.1 a)
  have descend (l : List ℕ) (a : ℕ) : closedBall (q (a::l)).st.center (q (a::l)).rad ⊆
      V l ∩ window u r l.length a (q l).st (q (a::l)).st (q (a::l)).spike := (spec l a).2.2.2.2.2.2.2
  have boundedRad (l : List ℕ) : (q l).rad ≤ (1/2:ℝ)^l.length := by
    cases l with
    | nil => exact (by simp [q,nodes,root])
    | cons a l => exact (spec l a).2.2.2.2.2.2.1
  have nest : CantorScheme.ClosureAntitone V := fun l a =>
    closure_ball_subset_closedBall.trans ((descend l a).trans inter_subset_left)
  have sep : CantorScheme.Disjoint V := by
    intro l a b hab
    exact ((choose_family hu land l.length (q l) (nodes l).property).choose_spec.2 hab).mono
      ball_subset_closedBall ball_subset_closedBall
  have small : CantorScheme.VanishingDiam V := by
    intro x
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    have lim := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (2:ℝ))).mul ht)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (h := fun n => ENNReal.ofReal (2*(1/2:ℝ)^n))
      tendsto_const_nhds (by simpa using lim) (.of_forall fun _ => bot_le)
    apply Filter.Eventually.of_forall
    intro n
    apply ediam_le_of_forall_dist_le
    intro y hy z hz
    have h₁ : dist y (q (res x n)).st.center < (q (res x n)).rad := hy
    have h₂ : dist z (q (res x n)).st.center < (q (res x n)).rad := hz
    have hb := boundedRad (res x n)
    rw [res_length] at hb
    linarith only [h₁,h₂,hb,dist_triangle_right y z (q (res x n)).st.center]
  obtain ⟨f,hemb,hm⟩ := embedding_of_open_scheme V nest sep small (fun _ => isOpen_ball)
    (fun l => ⟨_,mem_ball_self (q l).pos⟩)
  have loc (a : BaireSeq) : f a ∈ U :=
    hsub (ball_subset_ball (min_le_right ..) (hm a 0))
  refine ⟨f,hemb,by rintro _ ⟨a,rfl⟩; exact loc a,?_⟩
  let endAt (a : BaireSeq) (i : ℕ) := (q (res a (i+1))).st.time
  let peak (a : BaireSeq) (i : ℕ) := (q (res a (i+1))).spike
  have labels (a : BaireSeq) (i : ℕ) : (q (res a (i+1))).st.label = a i := (spec _ _).2.1
  have lands (a : BaireSeq) (i : ℕ) :
      f a ∈ window u r i (a i) (q (res a i)).st (q (res a (i+1))).st (peak a i) := by
    have h := (descend (res a i) (a i) (ball_subset_closedBall (hm a (i+1)))).2
    simpa only [peak,endAt,res_succ,res_length] using h
  have times (a : BaireSeq) : StrictMono (endAt a) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := spec (res a (i+1)) (a (i+1))
    exact h.2.2.1.trans_le h.2.2.2.1
  have dip (a : BaireSeq) (i : ℕ) : u (endAt a i) (f a) ≤ r (a i+1) := (lands a i).2.1.le
  refine ⟨fun a => escape_iff (times a) hr grow (dip a) ?_,
    fun a => spikes_unbounded grow (fun i => (lands a i).1.le),
    fun a => not_fast (a := a) (r := r) (rate := rate) (u := fun n => u n (f a)) (t := endAt a) (fun i => ?_) (dip a) (fun i => ?_)⟩
  · intro i n lo hi
    have hh := (lands a (i+1)).2.2 n ⟨lo,hi⟩
    simpa only [labels] using hh.le
  · simpa only [peak,endAt,res_succ,res_length] using (spec (res a i) (a i)).2.2.2.2.1
  · simpa only [peak,endAt,res_succ,res_length] using (spec (res a i) (a i)).2.2.2.2.2.1

theorem embedding_from_landings (u : ℕ → X → ℝ) (hu : ∀ n, Continuous (u n)) (r rate : ℕ → ℝ)
    (hr : Monotone r) (grow : Tendsto r atTop atTop)
    (valid : ℕ → State X → Prop) (land : CanLand u r rate valid)
    {U : Set X} (hU : IsOpen U) (p : State X) (hp : valid 0 p) (hpU : p.center ∈ U) :
    ∃ f : BaireSeq → X, IsEmbedding f ∧ range f ⊆ U ∧
      (∀ a, Tendsto (fun n => u n (f a)) atTop atTop ↔ a ∈ C₃) ∧
      (∀ a, ¬ ∃ M : ℕ, ∀ n, u n (f a) ≤ M) ∧
      ∀ a, ¬ ∃ L, ∀ n, rate n ≤ u (n+L) (f a) :=
  embedding_from_local_landings u r rate hr grow valid (fun _ _ _ n => (hu n).continuousAt) land hU p hp hpU

end Escaping.Itinerary
