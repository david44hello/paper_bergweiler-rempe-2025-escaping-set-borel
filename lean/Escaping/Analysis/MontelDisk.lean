/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Montel
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-! # Montel's theorem for a family defined only on an open disk -/

@[expose] public section
namespace Escaping.Dip
open Complex Set Filter Metric
open scoped Topology OnePoint

/-- Compact-open spherical subsequential convergence on a fixed positive closed subdisk,
assuming holomorphy and omission on the open disk alone. -/
theorem montel_omitted_two_values_on_disk {F : ℕ → ℂ → ℂ} {q a b : ℂ} {δ : ℝ}
    (hd : 0 < δ) (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ)) (hab : a ≠ b)
    (ha : ∀ n z, z ∈ ball q δ → F n z ≠ a) (hb : ∀ n z, z ∈ ball q δ → F n z ≠ b) :
    ∃ r, 0 < r ∧ ∃ hr : r < δ, ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧
      ∃ g : C(closedBall q r, OnePoint ℂ), Tendsto (fun j ↦
        (⟨fun z ↦ (F (u (v j)) z : OnePoint ℂ), OnePoint.continuous_coe.comp
          (((hf _).continuousOn.mono (closedBall_subset_ball hr)).domRestrict)⟩ :
          C(closedBall q r, OnePoint ℂ))) atTop (𝓝 g) := by
  let K := closedBall q (δ/2)
  have hsub : K ⊆ ball q δ := closedBall_subset_ball (by linarith)
  let f (n : ℕ) : C(K, ℂ) := ⟨_, ((hf n).continuousOn.mono hsub).domRestrict⟩
  let _ : TietzeExtension.{0, 0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  choose G hG using fun n ↦ (f n).exists_restrict_eq (isClosed_closedBall (x := q) (ε := δ/2))
  have he (n : ℕ) : EqOn (G n) (F n) K := fun _ hx ↦
    DFunLike.congr_fun (hG n) (⟨_,hx⟩ : K)
  have hball : ball q (δ/2) ⊆ K := ball_subset_closedBall
  have agree (n : ℕ) := (he n).mono hball
  have dG (n : ℕ) : DifferentiableOn ℂ (G n) (ball q (δ/2)) :=
    ((hf n).mono (hball.trans hsub)).congr (fun _ hx ↦ agree n hx)
  obtain ⟨R, hR, conv⟩ := montel_omitted_two_values (fun n ↦ (G n).continuous)
    (show 0 < δ/2 by positivity) dG hab
    (fun n z hz ↦ by rw [agree n hz]; exact ha n z (hsub (hball hz)))
    (fun n z hz ↦ by rw [agree n hz]; exact hb n z (hsub (hball hz)))
  let r := min R (δ/2)
  have rR : r ≤ R := min_le_left ..
  have rr : r ≤ δ/2 := min_le_right ..
  have rδ : r < δ := by linarith
  refine ⟨r, lt_min hR (by positivity), rδ, fun u ↦ ?_⟩
  obtain ⟨v, hv, g, hlim⟩ := conv u
  let e : C(closedBall q r, closedBall q R) :=
    ⟨Set.inclusion (closedBall_subset_closedBall rR), continuous_inclusion _⟩
  refine ⟨v, hv, g.comp e, ?_⟩
  apply ((ContinuousMap.continuous_precomp e).continuousAt.tendsto.comp hlim).congr
  intro j
  ext z
  exact congrArg OnePoint.some (he _ (closedBall_subset_closedBall rr z.2))

end Escaping.Dip
