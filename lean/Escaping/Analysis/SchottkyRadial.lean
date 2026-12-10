/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Radial comparison up to the first crossing of a target circle -/

@[expose] public section
namespace Escaping
open Complex Metric Set Filter
open scoped Topology

private theorem first_level {u : ℝ → ℝ} {s A : ℝ} (hs : 0 ≤ s)
    (hc : ContinuousOn u (Icc 0 s)) (h0 : A < u 0) (h1 : u s ≤ A) :
    ∃ b ∈ Icc 0 s, u b = A ∧ ∀ t ∈ Icc 0 b, A ≤ u t := by
  let K := {t ∈ Icc 0 s | u t = A}
  have hK : IsClosed K := isClosed_Icc.isClosed_eq hc continuousOn_const
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc' hs hc ⟨h1, h0.le⟩
  have compactK : IsCompact K := isCompact_Icc.of_isClosed_subset hK (fun _ h ↦ h.1)
  obtain ⟨b, hb, hmin⟩ := compactK.exists_isMinOn (show K.Nonempty from ⟨w, hw, he⟩)
    (continuousOn_id (α := ℝ))
  refine ⟨b, hb.1, hb.2, fun t ht ↦ ?_⟩
  by_contra! h
  obtain ⟨v, hv, hev⟩ := intermediate_value_Icc' ht.1
    (hc.mono (Icc_subset_Icc_right (ht.2.trans hb.1.2))) ⟨h.le, h0.le⟩
  have hbv : b ≤ v := hmin ⟨⟨hv.1, hv.2.trans (ht.2.trans hb.1.2)⟩, hev⟩
  have htb : t = b := le_antisymm ht.2 (hbv.trans hv.2)
  simp [htb, hb.2] at h

private theorem disk_length_deriv {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - t ^ 2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  convert! ((((hasDerivAt_id t).const_add 1).log hp.ne').sub
    (((hasDerivAt_id t).const_sub 1).log hm.ne')) using 1
  simp only [id_eq]
  have hq : 0 < 1 - t ^ 2 := by nlinarith [mul_pos hp hm]
  field_simp [hp.ne', hm.ne', hq.ne']
  ring

/-- Radial Schottky comparison from the infinitesimal bound in the exterior region. -/
theorem schottky_radial_comparison {g : ℂ → ℂ} {ζ : ℂ} {A : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hs : ‖ζ‖ < 1)
    (hA : 2 ≤ A) (h0 : A < ‖g 0‖) (h1 : ‖g ζ‖ ≤ A)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, 2 ≤ ‖g z‖ →
      1 / (‖g z‖ * (Real.log ‖g z‖ + 100)) * ‖deriv g z‖ ≤ 2 / (1 - ‖z‖ ^ 2)) :
    Real.log ((Real.log ‖g 0‖ + 100) / (Real.log A + 100)) ≤
      Real.log ((1 + ‖ζ‖) / (1 - ‖ζ‖)) ∧
    1 - ‖ζ‖ ≤ 2 * (Real.log A + 100) / (Real.log ‖g 0‖ + 100) := by
  have hz : ζ ≠ 0 := by rintro rfl; linarith
  let s := ‖ζ‖
  let e := ζ / (s : ℂ)
  have sp : 0 < s := norm_pos_iff.mpr hz
  have en : ‖e‖ = 1 := by simp [e, s, hz]
  let ray := fun t : ℝ ↦ (t : ℂ) * e
  let γ := g ∘ ray
  let u := fun t ↦ ‖γ t‖
  have rn {t : ℝ} (ht : 0 ≤ t) : ‖ray t‖ = t := by simp [ray, en, abs_of_nonneg ht]
  have rball {t : ℝ} (ht : t ∈ Icc 0 s) : ray t ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, rn ht.1] using ht.2.trans_lt hs
  have gder {t : ℝ} (ht : t ∈ Icc 0 s) : HasDerivAt γ (deriv g (ray t) * e) t := by
    have H := (hg.differentiableAt (isOpen_ball.mem_nhds (rball ht))).hasDerivAt
    simpa [γ, ray, Function.comp_def, mul_comm] using
      (H.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const e)).comp_ofReal
  have u0 : u 0 = ‖g 0‖ := by simp [u, γ, ray]
  have us : u s = ‖g ζ‖ := by
    have sn : (s : ℂ) ≠ 0 := by exact_mod_cast sp.ne'
    simp [u, γ, ray, e, mul_div_cancel₀ _ sn]
  have uc : ContinuousOn u (Icc 0 s) := fun t ht ↦ (gder ht).continuousAt.norm.continuousWithinAt
  obtain ⟨b, hb, ub, hab⟩ := first_level sp.le uc (u0 ▸ h0) (us ▸ h1)
  let L := fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t)
  let P := fun t : ℝ ↦ Real.log (Real.log (u t) + 100) + L t
  have inc (t : ℝ) (ht : t ∈ Icc 0 b) : ∃ d, HasDerivAt P d t ∧ 0 ≤ d := by
    have hts : t ∈ Icc 0 s := ⟨ht.1, ht.2.trans hb.2⟩
    have hu := hA.trans (hab t ht)
    have up : 0 < u t := by linarith
    have lp : 0 < Real.log (u t) + 100 := by linarith [Real.log_nonneg (by linarith : 1 ≤ u t)]
    have dn : DifferentiableAt ℝ (fun x : ℂ ↦ ‖x‖) (γ t) :=
      (contDiffAt_norm ℝ (norm_pos_iff.mp up)).differentiableAt (n := 1) one_ne_zero
    let v := deriv g (ray t) * e
    let a := fderiv ℝ (fun x : ℂ ↦ ‖x‖) (γ t) v
    have du : HasDerivAt u a t := dn.hasFDerivAt.comp_hasDerivAt t (gder hts)
    have hd := (((du.log up.ne').add_const 100).log lp.ne').add
      (disk_length_deriv ht.1 (hts.2.trans_lt hs))
    refine ⟨_, hd, ?_⟩
    have hnorm := (fderiv ℝ (fun x : ℂ ↦ ‖x‖) (γ t)).le_opNorm v
    rw [norm_fderiv_norm dn, one_mul] at hnorm
    have ha : -a ≤ ‖deriv g (ray t)‖ := by
      calc -a ≤ |a| := neg_le_abs a
           _ ≤ ‖v‖ := hnorm
           _ = _ := by simp [v, en]
    have H := hbound (ray t) (rball hts) hu
    change 1 / (u t * (Real.log (u t) + 100)) * _ ≤ _ at H
    rw [rn ht.1] at H
    have H' : ‖deriv g (ray t)‖ / (u t * (Real.log (u t) + 100)) ≤ 2 / (1 - t ^ 2) := by
      simpa only [one_div, inv_mul_eq_div] using H
    change 0 ≤ a / u t / (Real.log (u t) + 100) + _
    rw [div_div]
    have hneg := (div_le_div_of_nonneg_right ha (mul_pos up lp).le).trans H'
    rw [neg_div] at hneg
    linarith only [hneg]
  have hmono : MonotoneOn P (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx ↦ (inc x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx ↦ (inc x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_, hd, hd0⟩ := inc x (interior_subset hx)
      rwa [hd.deriv]
  have cmp := hmono (left_mem_Icc.mpr hb.1) (right_mem_Icc.mpr hb.1) hb.1
  have LL : L b ≤ L s := sub_le_sub
    (Real.log_le_log (by linarith [hb.1]) (by linarith [hb.2]))
    (Real.log_le_log (by linarith [hs]) (by linarith [hb.2]))
  have pA : 0 < Real.log A + 100 := by linarith [Real.log_nonneg (show 1 ≤ A by linarith)]
  have p0 : 0 < Real.log ‖g 0‖ + 100 := by linarith [Real.log_nonneg (show 1 ≤ ‖g 0‖ by linarith)]
  have pp : 0 < 1 + s := by linarith
  have pm : 0 < 1 - s := by linarith
  have distBound : Real.log ((Real.log ‖g 0‖ + 100) / (Real.log A + 100)) ≤
      Real.log ((1 + s) / (1 - s)) := by
    rw [Real.log_div p0.ne' pA.ne', Real.log_div pp.ne' pm.ne']
    simp [P, u0, ub, L] at cmp
    dsimp [L] at LL
    linarith
  refine ⟨distBound, (le_div_iff₀ p0).2 ?_⟩
  have H := (Real.log_le_log_iff (div_pos p0 pA) (div_pos pp pm)).mp distBound
  rw [div_le_div_iff₀ pA pm] at H
  change (1 - s) * _ ≤ _
  nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith) pA.le]

end Escaping
