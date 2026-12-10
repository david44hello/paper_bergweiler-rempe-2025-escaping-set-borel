/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.AhlforsDisk
public import Escaping.Analysis.AhlforsSupport
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

/-! # Ahlfors' Schwarz lemma for continuous metrics with supporting submetrics -/

@[expose] public section
namespace Escaping
open Complex Metric Set InnerProductSpace Filter
open scoped Topology Laplacian

/-- The comparison at an interior positive maximum of the disk-weighted pullback. -/
theorem ahlfors_at_localMax {σ : ℂ → ℝ} {g : ℂ → ℂ} {R : ℝ} {x : ℂ}
    (hx : ‖x‖ < R) (hg : AnalyticAt ℂ g x) (hd : deriv g x ≠ 0)
    (hs : HasAhlforsSupportAt σ (g x))
    (hm : IsLocalMax (fun z ↦ σ (g z) * ‖deriv g z‖ * (R ^ 2 - ‖z‖ ^ 2)) x) :
    σ (g x) * ‖deriv g x‖ * (R ^ 2 - ‖x‖ ^ 2) ≤ 2 * R := by
  obtain ⟨τ, hτ, hpos, heq, hle, hcurv⟩ := hs
  let D := fun z : ℂ ↦ R ^ 2 - ‖z‖ ^ 2
  let A := (Real.log ∘ τ) ∘ g
  let B := fun z ↦ Real.log ‖deriv g z‖
  let C := Real.log ∘ D
  have Rp := (norm_nonneg x).trans_lt hx
  have Dp : 0 < D x := by
    dsimp [D]
    nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < R + ‖x‖ by positivity)]
  have Dsmooth : ContDiffAt ℝ 2 D x := contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)
  have hAr : ContDiffAt ℝ 2 (Real.log ∘ τ) (g x) := hτ.log hpos.ne'
  have hA : ContDiffAt ℝ 2 A x := hAr.comp x (hg.contDiffAt.restrict_scalars ℝ)
  have hB : HarmonicAt B x := hg.deriv.harmonicAt_log_norm hd
  have hC : ContDiffAt ℝ 2 C x := Dsmooth.log Dp.ne'
  have hm' : IsLocalMax ((A + B) + C) x := by
    have tp : 0 < τ (g x) := hpos
    have np := norm_pos_iff.mpr hd
    filter_upwards [hm, hg.continuousAt hle,
      continuousAt_const.eventually_lt (hτ.continuousAt.comp hg.continuousAt) tp,
      continuousAt_const.eventually_lt hg.deriv.continuousAt.norm np,
      continuousAt_const.eventually_lt Dsmooth.continuousAt Dp] with y hy hly hty hny hDy
    change 0 < τ (g y) at hty
    change 0 < ‖deriv g y‖ at hny
    change 0 < D y at hDy
    have hy' : τ (g y) * ‖deriv g y‖ * D y ≤ σ (g x) * ‖deriv g x‖ * D x :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hly hny.le) hDy.le).trans hy
    have H := Real.log_le_log (mul_pos (mul_pos hty hny) hDy) hy'
    rw [← heq, Real.log_mul (mul_pos hty hny).ne' hDy.ne', Real.log_mul hty.ne' hny.ne',
      Real.log_mul (mul_pos tp np).ne' Dp.ne', Real.log_mul tp.ne' np.ne'] at H
    exact H
  have hAB : ContDiffAt ℝ 2 (A + B) x := hA.add hB.1
  have H : Δ ((A + B) + C) x ≤ 0 := laplacian_nonpos_of_localMax (hAB.add hC) hm'
  rw [hAB.laplacian_add hC, hA.laplacian_add hB.1] at H
  have hBh : Δ B x = 0 := hB.2.eq_of_nhds
  have hCh : Δ C x = -(2 * R / D x) ^ 2 := laplacian_log_disk_gap Dp
  have hAh : Δ A x = Δ (Real.log ∘ τ) (g x) * ‖deriv g x‖ ^ 2 :=
    laplacian_comp_holomorphic hAr hg
  rw [hBh, hCh, hAh] at H
  rw [← heq]
  have sqb : (τ (g x) * ‖deriv g x‖) ^ 2 ≤ (2 * R / D x) ^ 2 := by
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_right hcurv (sq_nonneg ‖deriv g x‖)]
  exact (le_div_iff₀ Dp).mp ((sq_le_sq₀ (by positivity) (by positivity)).mp sqb)

/-- The closed subdisk maximum argument. The comparison product vanishes on the boundary. -/
theorem ahlfors_closed_subdisk {Ω : Set ℂ} {σ : ℂ → ℝ} {g : ℂ → ℂ} {R : ℝ}
    (hΩ : IsOpen Ω) (hc : ContinuousOn σ Ω) (hs : ∀ w ∈ Ω, HasAhlforsSupportAt σ w)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmap : MapsTo g (ball 0 1) Ω)
    (hR : 0 < R) (hR1 : R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) :
    σ (g z) * ‖deriv g z‖ * (R ^ 2 - ‖z‖ ^ 2) ≤ 2 * R := by
  let K := closedBall (0 : ℂ) R
  let U := fun w ↦ σ (g w) * ‖deriv g w‖ * (R ^ 2 - ‖w‖ ^ 2)
  have sub : K ⊆ ball 0 1 := closedBall_subset_ball hR1
  have ha (x : ℂ) (hx : x ∈ K) : AnalyticAt ℂ g x := hg.analyticAt (isOpen_ball.mem_nhds (sub hx))
  have hU : ContinuousOn U K := by
    intro x hx
    have gC := (ha x hx).continuousAt
    have c₁ := (hc.continuousAt (hΩ.mem_nhds (hmap (sub hx)))).comp gC
    have c₂ := (ha x hx).deriv.continuousAt.norm
    have c₃ : ContinuousAt (fun w : ℂ ↦ R ^ 2 - ‖w‖ ^ 2) x := by fun_prop
    exact ((c₁.mul c₂).mul c₃).continuousWithinAt
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (nonempty_closedBall.mpr hR.le) hU
  have xn : ‖x‖ ≤ R := by simpa [K, mem_closedBall] using hx
  have zn : z ∈ K := by simpa [K, mem_closedBall] using hz
  apply (hm zn).trans
  rcases xn.lt_or_eq with xlt | xb
  · by_cases hd : deriv g x = 0
    · simp [U, hd, hR.le]
    · exact ahlfors_at_localMax xlt (ha x hx) hd (hs _ (hmap (sub hx)))
        (hm.isLocalMax (closedBall_mem_nhds_of_mem (by simpa [mem_ball] using xlt)))
  · simp [U, xb, hR.le]

/-- Ahlfors' Schwarz lemma on the unit disk for a positive continuous target metric
with a curvature-bounded supporting submetric at each point. -/
theorem ahlfors_schwarz {Ω : Set ℂ} {σ : ℂ → ℝ} {g : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hc : ContinuousOn σ Ω) (hs : ∀ w ∈ Ω, HasAhlforsSupportAt σ w)
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hmap : MapsTo g (ball 0 1) Ω)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    σ (g z) * ‖deriv g z‖ ≤ 2 / (1 - ‖z‖ ^ 2) := by
  have hn : ‖z‖ < 1 := by simpa [mem_ball] using hz
  have dp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 1 + ‖z‖ by positivity)]
  apply (le_div_iff₀ dp).2
  have H : ∀ᶠ R in 𝓝[<] (1 : ℝ), σ (g z) * ‖deriv g z‖ * (R ^ 2 - ‖z‖ ^ 2) ≤ 2 * R := by
    filter_upwards [Ioo_mem_nhdsLT hn] with R hR
    exact ahlfors_closed_subdisk hΩ hc hs hg hmap ((norm_nonneg z).trans_lt hR.1) hR.2 hR.1.le
  have left : Continuous (fun R : ℝ ↦ σ (g z) * ‖deriv g z‖ * (R ^ 2 - ‖z‖ ^ 2)) := by fun_prop
  have right : Continuous (fun R : ℝ ↦ 2 * R) := by fun_prop
  simpa using le_of_tendsto_of_tendsto (left.continuousWithinAt (s := Iio 1) (x := 1))
    right.continuousWithinAt H

end Escaping
