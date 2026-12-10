/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.BoundedJuliaReturn
public import Escaping.Dynamics.FatouTargets
import Escaping.Analysis.Montel
import Escaping.Dynamics.TargetsBoundary
import Mathlib.Analysis.Complex.OpenMapping

/-! # Bounded orbits are dense on the Julia set of a transcendental entire function -/

@[expose] public section
namespace Escaping.Entire
open Set Filter Metric
open scoped Topology

private theorem bounded_before_one {f : ℂ → ℂ} {z : ℂ} (h : f z ∈ bounded f) :
    z ∈ bounded f := by
  obtain ⟨B, hb⟩ := h
  obtain ⟨C, hc⟩ := exists_nat_ge ‖z‖
  refine ⟨max B C, fun n => ?_⟩
  cases n with
  | zero => exact hc.trans (by exact_mod_cast le_max_right B C)
  | succ j => exact (hb j).trans (by exact_mod_cast le_max_left B C)

private theorem open_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) : IsOpenMap f :=
  (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).is_constant_or_isOpenMap.resolve_left
    (by rintro ⟨c,h⟩; exact hn ⟨Polynomial.C c,fun z => by simp [h z]⟩)

/-- Two distinct bounded Julia points obtained from positive returns to a compact disk. -/
theorem exists_distinct_bounded_on_julia {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∃ x y : ℂ, x ≠ y ∧ x ∈ bounded f ∩ Julia.julia f hf.continuous ∧
      y ∈ bounded f ∩ Julia.julia f hf.continuous := by
  let J := Julia.julia f hf.continuous
  have ho := open_entire hf hn
  obtain ⟨x, b, c, _, _, _, ht⟩ := Fatou.exists_fast_escaping_julia_targets hf hn (R₀ := 1) zero_le_one 0
  obtain ⟨hxJ, _, high⟩ := ht x (by simp)
  have he : Tendsto (fun n : ℕ => ‖f^[n] x‖) atTop atTop := tendsto_atTop_mono (fun n => (high n).2)
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp
      (tendsto_add_atTop_nat 1)))
  have nonfix : x ≠ f x := (Targets.injective_iterates_of_norm_tendsto he).ne (by decide : (0:ℕ) ≠ 1)
  obtain ⟨A,B,hA,hB,xA,fxB,sep⟩ := t2_separation nonfix
  have hfx : f x ∈ J := (Julia.invariant hf.continuous ho x).mpr hxJ
  obtain ⟨d,hd,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem (hB.mem_nhds fxB)
    ((ho A hA).mem_nhds (mem_image_of_mem _ xA)))
  let K := closedBall (f x) (d/2)
  let O := ball (f x) (d/2)
  have sub : K ⊆ B ∩ f '' A := (closedBall_subset_ball (half_lt_self hd)).trans inside
  have center : f x ∈ O := mem_ball_self (half_pos hd)
  have back (n : ℕ) (y : ℂ) : f^[n] y ∈ J → y ∈ J := by
    induction n generalizing y with
    | zero => exact id
    | succ n ih => exact fun h => (Julia.invariant hf.continuous ho y).mp (ih (f y) h)
  -- Start one step ahead so that even a time-zero Montel hit gives a positive return.
  have imageN : f '' O ∈ 𝓝 (f (f x)) := (ho O isOpen_ball).mem_nhds (mem_image_of_mem f center)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp imageN
  have hfx2 : f (f x) ∈ J := (Julia.invariant hf.continuous ho _).mpr hfx
  have returns (w : ℂ) (hw : w ∈ K ∩ J) : ∃ j : ℕ, 0 < j ∧ w ∈ f^[j] '' O := by
    obtain ⟨v, hvA, hv⟩ := (sub hw.1).2
    have hvw : v ≠ w := fun eq => Set.disjoint_left.mp sep hvA (eq ▸ (sub hw.1).1)
    obtain ⟨j,u,hub,hit⟩ := Dip.hits_one_of_two_of_not_normalAt (fun n => (hf.iterate n).continuous)
      hδ (fun n => (hf.iterate n).differentiableOn) hfx2 hvw
    obtain ⟨y, hy, ey⟩ := hball hub
    have first : f^[j+1] y = f^[j] u := by rw [Function.iterate_succ_apply, ey]
    rcases hit with ev | ew
    · exact ⟨j+2, by omega, y, hy, by rw [Function.iterate_succ_apply' f (j+1), first, ev, hv]⟩
    · exact ⟨j+1, by omega, y, hy, first.trans ew⟩
  obtain ⟨w, hw, hbounded⟩ := bounded_point_of_compact_returns hf.continuous ho
    (K := K) (J := J) (isCompact_closedBall ..) (Julia.isClosed_julia ..)
    ⟨f x, ball_subset_closedBall center, hfx⟩ back isOpen_ball ball_subset_closedBall returns
  obtain ⟨v, hvA, hv⟩ := (sub hw.1).2
  have hvw : v ≠ w := fun eq => Set.disjoint_left.mp sep hvA (eq ▸ (sub hw.1).1)
  refine ⟨v, w, hvw, ⟨bounded_before_one (hv ▸ hbounded), ?_⟩, hbounded, hw.2⟩
  exact (Julia.invariant hf.continuous ho v).mp (hv ▸ hw.2)

/-- Bounded orbits are dense in the Julia set with its relative topology. -/
theorem dense_bounded_on_julia {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    Dense (Subtype.val ⁻¹' bounded f : Set (Julia.julia f hf.continuous)) := by
  obtain ⟨a,b,hab,ha,hb⟩ := exists_distinct_bounded_on_julia hf hn
  intro q
  rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe]
  exact Dip.mem_closure_of_not_normalAt_iterates (E := bounded f ∩ Julia.julia f hf.continuous) hf
    (fun z h => ⟨bounded_before_one h.1, (Julia.invariant hf.continuous (open_entire hf hn) z).mp h.2⟩)
    ha hb hab q.property

end Escaping.Entire
