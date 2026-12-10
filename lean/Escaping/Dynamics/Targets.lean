/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Section 2.1. Annulus geometry and compact pullback for variable iterate lengths -/

@[expose] public section
namespace Escaping.Targets
open Set Metric
noncomputable section

/-- The closed annulus of inner radius r/2 and outer radius 2r. -/
def annulus (r : ℝ) : Set ℂ := {z | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * r}

theorem compact_annulus (r : ℝ) : IsCompact (annulus r) := by
  have he : annulus r = closedBall 0 (2*r) ∩ {z : ℂ | r/2 ≤ ‖z‖} := by
    ext z
    simp [annulus, mem_closedBall, and_comm]
  rw [he]
  exact (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)

theorem annulus_nonempty {r : ℝ} (hr : 0 ≤ r) : (annulus r).Nonempty := by
  refine ⟨(r : ℂ), ?_⟩
  simp only [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  constructor <;> linarith

/-- The geometric dichotomy for the two separated compact annuli of Proposition 2.3. -/
theorem annulus_dichotomy_of_diam {S : Set ℂ} {M : ℝ} (hM : 0 < M)
    (hdiam : diam (closedBall 0 (50*M) \ S) < M) :
    annulus (4*M) ⊆ S ∨ annulus (20*M) ⊆ S := by
  by_contra! h
  obtain ⟨u, hu, hus⟩ := not_subset.mp h.1
  obtain ⟨v, hv, hvs⟩ := not_subset.mp h.2
  obtain ⟨ul, uu⟩ := hu
  obtain ⟨vl, vu⟩ := hv
  have ub : u ∈ closedBall (0 : ℂ) (50*M) := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have vb : v ∈ closedBall (0 : ℂ) (50*M) := by
    rw [mem_closedBall, dist_zero_right]; linarith
  have sep := dist_le_diam_of_mem (isBounded_closedBall.subset (sdiff_subset (t := S)))
    (show v ∈ closedBall 0 (50*M) \ S from ⟨vb, hvs⟩) ⟨ub, hus⟩
  rw [dist_eq_norm] at sep
  linarith [norm_sub_norm_le v u]

private def survivors {X : Type*} (K : ℕ → Set X) (g : ℕ → X → X) (i : ℕ) : ℕ → Set X
  | 0 => K i
  | n+1 => K i ∩ g i ⁻¹' survivors K g (i+1) n

/-- Compact pullback along variable forward iterates. Continuity is needed only on each
source compactum, so poles elsewhere do not affect the orbit. -/
theorem compact_iterate_pullback {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (K : ℕ → Set X) (t d : ℕ → ℕ) (ht : t 0 = 0)
    (hstep : ∀ n, t (n+1) = d n + t n) (hc : ∀ n, IsCompact (K n))
    (hne : ∀ n, (K n).Nonempty) (hf : ∀ n, ContinuousOn (f^[d n]) (K n))
    (hcov : ∀ n, K (n+1) ⊆ f^[d n] '' K n) :
    ∃ x, ∀ n, f^[t n] x ∈ K n := by
  let g (i : ℕ) := f^[d i]
  let E := survivors K g
  have sub (i m : ℕ) : E i m ⊆ K i := by
    cases m with
    | zero => exact Subset.rfl
    | succ m => exact inter_subset_left
  have closed (i m : ℕ) : IsClosed (E i m) := by
    induction m generalizing i with
    | zero => exact (hc i).isClosed
    | succ m ih => exact (hf i).preimage_isClosed_of_isClosed (hc i).isClosed (ih (i+1))
  have ne (i m : ℕ) : (E i m).Nonempty := by
    induction m generalizing i with
    | zero => exact hne i
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih (i+1)
      obtain ⟨v, hv, he⟩ := hcov i (sub _ _ hw)
      refine ⟨v, hv, ?_⟩
      change f^[d i] v ∈ E (i+1) m
      rwa [he]
  have dec (i m : ℕ) : E i (m+1) ⊆ E i m := by
    induction m generalizing i with
    | zero => exact inter_subset_left
    | succ m ih => exact inter_subset_inter_right _ (preimage_mono (ih (i+1)))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (E 0) (dec 0) (ne 0) (hc 0) (closed 0)
  have good (i : ℕ) : ∀ m, f^[t i] x ∈ E i m := by
    induction i with
    | zero => simpa [ht] using mem_iInter.mp hx
    | succ i ih =>
      intro m
      rw [hstep, Function.iterate_add_apply]
      exact (ih (m+1)).2
  exact ⟨x, fun i => good i 0⟩

/-- All nonnegative fast-escape levels follow from a single annulus-covering dichotomy. -/
theorem fast_levels_of_annulus_covers (f : ℂ → ℂ) (M : ℝ → ℝ) {R₀ R : ℝ}
    (h₀ : 0 < R₀) (hR : R₀ ≤ R) (hm : MonotoneOn M (Ici R₀))
    (hg : ∀ r ≥ R₀, r ≤ M r) (hc : ∀ r ≥ R₀, ContinuousOn f (annulus r))
    (cover : ∀ r ≥ R₀, annulus (4*M r) ⊆ f '' annulus r ∨
      annulus (20*M r) ⊆ f '' annulus r) :
    ∀ L : ℕ, ∃ z : ℂ, ∀ n : ℕ, M^[n+L] R ≤ ‖f^[n] z‖ := by
  classical
  let next (r : ℝ) := if annulus (4*M r) ⊆ f '' annulus r then 4*M r else 20*M r
  have spec (r : ℝ) (hr : R₀ ≤ r) : 2*M r ≤ next r ∧ annulus (next r) ⊆ f '' annulus r := by
    have hpos := (h₀.trans_le hr).le.trans (hg r hr)
    dsimp only [next]
    split_ifs with h
    · exact ⟨by linarith, h⟩
    · exact ⟨by linarith, (cover r hr).resolve_left h⟩
  let r (i : ℕ) := next^[i] (2*R)
  have mr (i : ℕ) : R₀ ≤ M^[i] R := by
    induction i with
    | zero => exact hR
    | succ i ih => exact (Function.iterate_succ_apply' M i R) ▸ ih.trans (hg _ ih)
  have lower (i : ℕ) : 2*M^[i] R ≤ r i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hle : M^[i] R ≤ r i := by linarith [mr i]
      have hr := (mr i).trans hle
      change 2*M^[i+1] R ≤ next^[i+1] (2*R)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (mul_le_mul_of_nonneg_left (hm (mr i) hr hle) (by norm_num)).trans (spec _ hr).1
  have rad (i : ℕ) : R₀ ≤ r i := by linarith [lower i, mr i]
  obtain ⟨x, hx⟩ := compact_iterate_pullback f (fun i => annulus (r i)) id (fun _ => 1)
    rfl (fun n => by simp [Nat.add_comm]) (fun _ => compact_annulus _)
    (fun i => annulus_nonempty (h₀.le.trans (rad i))) (fun i => by simpa using hc _ (rad i))
    (fun i => by
      have step : r (i+1) = next (r i) := Function.iterate_succ_apply' next i _
      rw [step]
      exact (spec _ (rad i)).2)
  intro L
  refine ⟨f^[L] x, fun n => ?_⟩
  rw [← Function.iterate_add_apply]
  have hn : r (n+L) / 2 ≤ ‖f^[n+L] x‖ := (hx (n+L)).1
  linarith [lower (n+L)]

end
end Escaping.Targets
