/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Defs
import Mathlib.Order.Interval.Set.Nat

/-! # Reading an orbit from its successive spikes, dips and transition floors -/

@[expose] public section
namespace Escaping
open Set Filter
namespace Itinerary

/-- The endpoint of the first coded interval need not be time zero. -/
theorem covers_tail {t : ℕ → ℕ} (ht : StrictMono t) {n i : ℕ} (hi : t i ≤ n) :
    ∃ j ≥ i, t j ≤ n ∧ n < t (j+1) := by
  have hn : ∃ j, n < t j := ⟨n+1,(Nat.lt_succ_self n).trans_le (ht.id_le _)⟩
  let j := Nat.find hn
  have hj : n < t j := Nat.find_spec hn
  have hip : i < j := ht.lt_iff_lt.mp (hi.trans_lt hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine ⟨k,by omega,?_,by simpa [hk] using hj⟩
  exact le_of_not_gt (Nat.find_min hn (show k < j by omega))

/-- A branch escapes precisely when its digits tend to infinity. Each time
between successive dips is controlled, even if the gaps between dips grow. -/
theorem escape_iff {a t : ℕ → ℕ} {r u : ℕ → ℝ} (ht : StrictMono t) (hr : Monotone r)
    (grow : Tendsto r atTop atTop) (dip : ∀ i, u (t i) ≤ r (a i + 1))
    (floor : ∀ i n, t i ≤ n → n ≤ t (i+1) → r (min (a i) (a (i+1))) ≤ u n) :
    Tendsto u atTop atTop ↔ a ∈ C₃ := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro k
    have ev := (h.comp ht.tendsto_atTop).eventually (eventually_gt_atTop (r k))
    filter_upwards [ev] with i hi
    by_contra! hl
    have := (dip i).trans (hr (by omega : a i+1 ≤ k))
    exact hi.not_ge this
  · intro h
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨k,hk⟩ := eventually_atTop.mp (tendsto_atTop.mp grow b)
    obtain ⟨I,hI⟩ := eventually_atTop.mp (tendsto_atTop.mp h k)
    refine eventually_atTop.mpr ⟨t I,fun n hn => ?_⟩
    obtain ⟨j,hj,lo,hi⟩ := covers_tail ht hn
    exact (hk _ (le_min (hI j hj) (hI (j+1) (by omega)))).trans (floor j n lo hi.le)

/-- One spike above each growing radius rules out boundedness. -/
theorem spikes_unbounded {s : ℕ → ℕ} {r u : ℕ → ℝ} (grow : Tendsto r atTop atTop)
    (spike : ∀ i, r i ≤ u (s i)) : ¬ ∃ M : ℕ, ∀ n, u n ≤ M := by
  rintro ⟨M,hM⟩
  obtain ⟨i,hi⟩ := (grow.eventually (eventually_gt_atTop (M:ℝ))).exists
  exact hi.not_ge ((spike i).trans (hM _))

/-- A delayed escape rate fails at its own diagonal dip. -/
theorem not_fast {a t : ℕ → ℕ} {r u rate : ℕ → ℝ}
    (ht : ∀ i, i ≤ t i) (dip : ∀ i, u (t i) ≤ r (a i+1))
    (below : ∀ i, r (a i+1) < rate (t i-i)) :
    ¬ ∃ L, ∀ n, rate n ≤ u (n+L) := by
  rintro ⟨L,hL⟩
  have h := hL (t L-L)
  rw [Nat.sub_add_cancel (ht L)] at h
  exact (below L).not_ge (h.trans (dip L))

end Itinerary
end Escaping
