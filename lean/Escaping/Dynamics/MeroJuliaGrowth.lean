/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.PoleChasingJulia
public import Escaping.Analysis.DipSphere
public import Mathlib.Analysis.Meromorphic.Order

/-! # A super-exponentially escaping Julia point forces essentiality at infinity -/

@[expose] public section
namespace Escaping.MeroJulia
open Set Filter Metric Orbit PoleChasing Dip
open scoped Topology OnePoint

/-- An eventual linear recurrence bound is incompatible with the growth in the skeleton. -/
private theorem no_linear_bound {s : ℕ → ℝ} {C : ℝ} (hs : ∀ n, 0 ≤ s n)
    (H : ∀ᶠ n in atTop, s (n+1) ≤ C * s n) {M : ℕ}
    (hM : ∀ t : ℕ, Real.exp ((2:ℝ)^(t+1)) ≤ s (M+t)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  let I := N+M
  let D := max 1 (max C (s I))
  have hd : 1 ≤ D := le_max_left ..
  have hD : D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hC : C ≤ Real.exp D := ((le_max_left ..).trans (le_max_right ..)).trans hD
  have hbase : s I ≤ Real.exp D := ((le_max_right ..).trans (le_max_right ..)).trans hD
  have hu (k : ℕ) : s (I+k) ≤ Real.exp (((k:ℝ)+1)*D) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := hN (I+k) (by dsimp [I]; omega)
      refine h.trans ((mul_le_mul hC ih (hs _) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
  have hl (k : ℕ) : (2:ℝ)^(k+1) ≤ ((k:ℝ)+1)*D := by
    have lo := hM (N+k)
    rw [show M+(N+k)=I+k by dsimp [I]; omega] at lo
    exact (pow_le_pow_right₀ (by norm_num) (by omega : k+1 ≤ N+k+1)).trans
      (Real.exp_le_exp.mp (lo.trans (hu k)))
  obtain ⟨k,hk⟩ := exists_nat_gt D
  have powlb (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; push_cast; linarith
  have h := hl (k+k)
  rw [pow_succ,pow_add] at h
  push_cast at h
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (k:ℝ)+1) (powlb k),
    mul_nonneg (by positivity : 0 ≤ (k:ℝ)) (sub_nonneg.mpr hk.le)]

/-- A nonessential meromorphic germ at infinity with a super-exponentially growing orbit
has a forward-invariant finite exterior. This follows by testing the order of f(z)/z. -/
theorem invariant_exterior_of_nonessential {f : ℂ → Sphere} {x : ℂ}
    (he : MeromorphicAt (fun z : ℂ => (f z⁻¹).elim 0 id) 0) (hx : x ∈ skeleton f) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → ∃ w : ℂ, R < ‖w‖ ∧ f z = (w : Sphere) := by
  obtain ⟨⟨⟨a,ha,hlim⟩,hJ⟩,M,hM⟩ := hx
  let A (z : ℂ) := (f z).elim 0 id
  let H (t : ℂ) := t * A t⁻¹
  have hm : MeromorphicAt H 0 := (analyticAt_id : AnalyticAt ℂ id (0:ℂ)).meromorphicAt.mul he
  have hval (n : ℕ) : A (a n) = a (n+1) := by
    have eq := (atTime_succ_of_eq (ha n)).symm.trans (ha (n+1))
    simp [A,eq]
  by_cases hp : meromorphicOrderAt H 0 < 0
  · have far := ((tendsto_norm_atTop_iff_cobounded.mpr
        (tendsto_cobounded_of_meromorphicOrderAt_neg hp)).comp
        (tendsto_inv₀_cobounded' (α := ℂ))).eventually_gt_atTop 1
    obtain ⟨R,_,hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp far
    let V := {z : ℂ | max 2 R < ‖z‖}
    have hstep {z : ℂ} (hz : z ∈ V) : ∃ w ∈ V, f z = (w : Sphere) := by
      have hlarge : R < ‖z‖ := (le_max_right ..).trans_lt hz
      have hn : 0 < ‖z‖ := (by positivity : (0:ℝ)<2).trans_le ((le_max_left ..).trans hz.le)
      have hh := hR (show z ∈ {y : ℂ | R ≤ ‖y‖} from hlarge.le)
      change 1 < ‖H z⁻¹‖ at hh
      simp only [H,inv_inv,norm_mul,norm_inv] at hh
      have hg : ‖z‖ < ‖A z‖ := by
        rwa [← div_eq_inv_mul,lt_div_iff₀ hn,one_mul] at hh
      rcases eq_or_ne (f z) ∞ with hd | hd
      · simp [A,hd] at hg
        linarith
      · obtain ⟨w,hw⟩ := OnePoint.ne_infty_iff_exists.mp hd
        exact ⟨w,by simpa [V,A,← hw] using hz.trans hg,hw.symm⟩
    exact ⟨max 2 R,le_max_left ..,fun _ hz => hstep hz⟩
  · obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm (le_of_not_gt hp)
    have hInv := (tendsto_inv₀_cobounded' (α := ℂ)).comp (tendsto_norm_atTop_iff_cobounded.mp hlim)
    have hlin := (hc.comp hInv).norm.eventually_lt_const (by linarith : ‖c‖ < ‖c‖ + 1)
    have hlower (t : ℕ) : Real.exp ((2:ℝ)^(t+1)) ≤ ‖a (M+t)‖ := by
      obtain ⟨w,hw,hl⟩ := hM t
      rwa [OnePoint.coe_injective (hw.symm.trans (ha _))] at hl
    exfalso
    apply no_linear_bound (s := fun n => ‖a n‖) (C := ‖c‖+1) (fun _ => norm_nonneg _) ?_ hlower
    filter_upwards [hlin,hlim.eventually_gt_atTop 0] with n hh hn
    change ‖H (a n)⁻¹‖ < _ at hh
    simp only [H,inv_inv,hval,← div_eq_inv_mul,norm_div,div_lt_iff₀ hn] at hh
    exact hh.le

end Escaping.MeroJulia
