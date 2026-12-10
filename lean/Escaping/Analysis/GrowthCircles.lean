/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Analysis.Growth
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic

/-! # Hadamard three circles on an exterior domain -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Metric Complex.HadamardThreeLines
open scoped Topology

theorem continuousOn_growthSphere {f : ℂ → ℂ} {R r : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (hr : R < r) :
    ContinuousOn f (sphere 0 r) :=
  hf.continuousOn.mono fun z hz ↦ by
    have hz' : ‖z‖ = r := by simpa using hz
    change R < ‖z‖
    simpa only [hz'] using hr

/-- Three-circles interpolation, including the case of a zero boundary maximum. -/
theorem circleMaximum_three_circles {f : ℂ → ℂ} {R l t u : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (hl : R < Real.exp l)
    (hlu : l < u) (hlt : l ≤ t) (htu : t ≤ u) :
    circleMaximum f (Real.exp t) ≤
      circleMaximum f (Real.exp l) ^ (1 - (t - l) / (u - l)) *
      circleMaximum f (Real.exp u) ^ ((t - l) / (u - l)) := by
  let ann := closedBall (0 : ℂ) (Real.exp u) ∩ {w : ℂ | Real.exp l ≤ ‖w‖}
  have hc : IsCompact ann := (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  have hfa : ContinuousOn f ann := hf.continuousOn.mono fun _ hw ↦ hl.trans_le hw.2
  have maps : MapsTo Complex.exp (verticalClosedStrip l u) ann := by
    intro z hz
    exact ⟨by simpa [mem_closedBall, Complex.norm_exp] using Real.exp_le_exp.mpr hz.2,
      by simpa [Complex.norm_exp] using Real.exp_le_exp.mpr hz.1⟩
  let F := f ∘ Complex.exp
  have hD : DiffContOnCl ℂ F (verticalStrip l u) := by
    apply DifferentiableOn.diffContOnCl
    apply hf.comp Complex.differentiable_exp.differentiableOn
    intro z hz
    have hclosed : IsClosed (verticalClosedStrip l u) := isClosed_Icc.preimage Complex.continuous_re
    have hz' : z ∈ verticalClosedStrip l u :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) hclosed hz
    exact hl.trans_le (maps hz').2
  obtain ⟨B, hB⟩ := (hc.image_of_continuousOn hfa.norm).bddAbove
  have line (v : ℝ) (hv : l ≤ v) (z : ℂ) (hz : z ∈ Complex.re ⁻¹' {v}) :
      ‖F z‖ ≤ circleMaximum f (Real.exp v) := by
    have hzv : z.re = v := hz
    apply (isGreatest_circleMaximum (Real.exp_pos v).le
      (continuousOn_growthSphere hf (hl.trans_le (Real.exp_le_exp.mpr hv)))).2
    exact ⟨Complex.exp z, by simp [Complex.norm_exp, hzv], rfl⟩
  obtain ⟨w, hw, hwmax⟩ := (isGreatest_circleMaximum (Real.exp_pos t).le
    (continuousOn_growthSphere hf (hl.trans_le (Real.exp_le_exp.mpr hlt)))).1
  have hwn : ‖w‖ = Real.exp t := by simpa [mem_sphere] using hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hwn]; exact Real.exp_pos t)
  have hlog : w.log.re = t := by simp [Complex.log_re, hwn]
  have H := norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := w.log) hlu
    (show w.log ∈ verticalClosedStrip l u from ⟨hlog ▸ hlt, hlog ▸ htu⟩) hD
    (show BddAbove ((norm ∘ F) '' verticalClosedStrip l u) from
      ⟨B, by rintro _ ⟨z, hz, rfl⟩; exact hB ⟨Complex.exp z, maps hz, rfl⟩⟩)
    (line l le_rfl) (line u hlu.le)
  simpa [F, Complex.exp_log hw0, hlog, ← hwmax] using H

/-- The logarithmic maximum modulus is convex on every interval of exterior log-radii. -/
theorem convexOn_log_circleMaximum {f : ℂ → ℂ} {R : ℝ} {s : Set ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (hs : Convex ℝ s)
    (hR : ∀ t ∈ s, R < Real.exp t) (hp : ∀ t ∈ s, 0 < circleMaximum f (Real.exp t)) :
    ConvexOn ℝ s (fun t ↦ Real.log (circleMaximum f (Real.exp t))) := by
  apply LinearOrder.convexOn_of_lt hs
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  let t := a * x + b * y
  have ht : t ∈ s := hs hx hy ha.le hb.le hab
  have he : t - x = b * (y - x) := by dsimp [t]; nlinarith [congrArg (· * x) hab]
  have hty : y - t = a * (y - x) := by dsimp [t]; nlinarith [congrArg (· * y) hab]
  have h1 : x ≤ t := sub_nonneg.mp (he ▸ mul_nonneg hb.le (sub_nonneg.mpr hxy.le))
  have h2 : t ≤ y := sub_nonneg.mp (hty ▸ mul_nonneg ha.le (sub_nonneg.mpr hxy.le))
  have H := circleMaximum_three_circles hf (hR x hx) hxy h1 h2
  rw [he, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy.ne'), show 1 - b = a by linarith] at H
  simpa [Real.log_mul (Real.rpow_pos_of_pos (hp x hx) a).ne'
    (Real.rpow_pos_of_pos (hp y hy) b).ne', Real.log_rpow (hp x hx), Real.log_rpow (hp y hy), t]
    using Real.log_le_log (hp t ht) H

/-! ## Convexity and scale separation -/

/-- Exactly the logarithmic radii of positive circles exterior to radius `R`. -/
def exteriorLogRadii (R : ℝ) : Set ℝ := {t | R < Real.exp t}

@[simp] theorem exteriorLogRadii_zero : exteriorLogRadii 0 = univ :=
  eq_univ_of_forall Real.exp_pos

theorem exteriorLogRadii_of_pos {R : ℝ} (hR : 0 < R) :
    exteriorLogRadii R = Ioi (Real.log R) := by
  ext t
  exact (Real.log_lt_iff_lt_exp hR).symm

private theorem convex_exteriorLogRadii (R : ℝ) : Convex ℝ (exteriorLogRadii R) := by
  by_cases hR : 0 < R
  · rw [exteriorLogRadii_of_pos hR]; exact convex_Ioi _
  · have : exteriorLogRadii R = univ := eq_univ_of_forall fun t ↦
      (le_of_not_gt hR).trans_lt (Real.exp_pos t)
    rw [this]; exact convex_univ

private theorem tendsto_convex_increments {φ : ℝ → ℝ} {s : Set ℝ} (hc : ConvexOn ℝ s φ)
    (hs : ∀ᶠ t in atTop, t ∈ s) (hg : ∀ C : ℝ, ∀ᶠ t in atTop, C * t ≤ φ t)
    {d : ℝ} (hd : 0 < d) : Tendsto (fun t ↦ φ t - φ (t - d)) atTop atTop := by
  obtain ⟨x, hx⟩ := hs.exists
  refine tendsto_atTop.2 fun K ↦ ?_
  -- A secant from the fixed point x eventually has slope at least K / d.
  let A := K / d
  have hshift : Tendsto (fun t : ℝ ↦ t - d) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-d) tendsto_id
  filter_upwards [hs, hshift.eventually (hg (A + 1)), hshift.eventually_gt_atTop x,
    hshift.eventually_ge_atTop (φ x - A * x)] with t ht hg' hxy hy'
  let y := t - d
  have hyt : y < t := by dsimp [y]; linarith
  have hslope := hc.slope_mono_adjacent hx ht hxy hyt
  have hy : A * (y - x) ≤ φ y - φ x := by
    change (A + 1) * y ≤ φ y at hg'
    change φ x - A * x ≤ y at hy'
    nlinarith
  have hm := (le_div_iff₀ (sub_pos.mpr hyt)).mp
    (((le_div_iff₀ (sub_pos.mpr hxy)).mpr hy).trans hslope)
  have hlen : t - y = d := by dsimp [y]; ring
  simpa [hlen, A, hd.ne'] using hm

theorem tendsto_circleMaximum_ratio {f : ℂ → ℂ} {R ρ : ℝ}
    (hc : ConvexOn ℝ (exteriorLogRadii R) (fun t ↦ Real.log (circleMaximum f (Real.exp t))))
    (hg : ∀ C : ℝ, ∀ᶠ r : ℝ in atTop, r ^ C ≤ circleMaximum f r)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun r ↦ circleMaximum f (ρ * r) / circleMaximum f r) atTop (𝓝 0) := by
  let φ := fun t ↦ Real.log (circleMaximum f (Real.exp t))
  have hs : ∀ᶠ t in atTop, t ∈ exteriorLogRadii R := Real.tendsto_exp_atTop.eventually_gt_atTop R
  have hφ (C : ℝ) : ∀ᶠ t in atTop, C * t ≤ φ t := by
    filter_upwards [Real.tendsto_exp_atTop.eventually (hg C)] with t ht
    simpa [φ, Real.log_rpow (Real.exp_pos t)] using
      Real.log_le_log (Real.rpow_pos_of_pos (Real.exp_pos t) C) ht
  have h := (tendsto_convex_increments hc hs hφ (neg_pos.mpr (Real.log_neg hρ hρ1))).comp
    Real.tendsto_log_atTop
  apply (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).congr'
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < circleMaximum f r := by
    filter_upwards [hg 0] with r hr
    exact zero_lt_one.trans_le (by simpa using hr)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos,
    (tendsto_id.const_mul_atTop hρ).eventually hpos] with r hr hm hmρ
  change 0 < circleMaximum f (ρ * r) at hmρ
  change Real.exp (-(Real.log (circleMaximum f (Real.exp (Real.log r))) -
    Real.log (circleMaximum f (Real.exp (Real.log r - -Real.log ρ))))) = _
  rw [Real.exp_log hr, sub_neg_eq_add, Real.exp_add, Real.exp_log hr, Real.exp_log hρ,
    mul_comm r ρ, neg_sub, Real.exp_sub, Real.exp_log hmρ, Real.exp_log hm]

/-- Both conclusions of the frozen Appendix A growth lemma for the actual circle maxima. -/
structure MaximumModulusGrowth (f : ℂ → ℂ) (R : ℝ) : Prop where
  positive : ∀ r, 0 < r → R < r → 0 < circleMaximum f r
  logGrowth : Tendsto (fun r ↦ Real.log (circleMaximum f r) / Real.log r) atTop atTop
  powers : ∀ C : ℝ, ∃ rC > max 1 R, ∀ r ≥ rC, r ^ C ≤ circleMaximum f r
  convex : ConvexOn ℝ (exteriorLogRadii R) (fun t ↦ Real.log (circleMaximum f (Real.exp t)))
  ratio : ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    Tendsto (fun r ↦ circleMaximum f (ρ * r) / circleMaximum f r) atTop (𝓝 0)

theorem maximumModulusGrowth_of_bounds {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖})
    (hp : ∀ r, 0 < r → R < r → 0 < circleMaximum f r)
    (hg : ∀ C : ℝ, ∀ᶠ r : ℝ in atTop, r ^ C ≤ circleMaximum f r) :
    MaximumModulusGrowth f R := by
  have hc := convexOn_log_circleMaximum hf (convex_exteriorLogRadii R)
    (fun _ ht ↦ ht) (fun t ht ↦ hp _ (Real.exp_pos t) ht)
  refine ⟨hp, tendsto_log_circleMaximum_div_log hg, ?_, hc, fun _ ↦ tendsto_circleMaximum_ratio hc hg⟩
  intro C
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hg C)
  exact ⟨max a (max 1 R + 1), by linarith [le_max_right a (max 1 R + 1)],
    fun r hr ↦ ha _ ((le_max_left ..).trans hr)⟩

/-- A non-polynomial entire function satisfies both Appendix A growth conclusions. -/
theorem maximumModulusGrowth_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) : MaximumModulusGrowth f 0 := by
  apply maximumModulusGrowth_of_bounds hf.differentiableOn _ (eventually_rpow_le_circleMaximum_entire hf hn)
  obtain ⟨n, _, hd⟩ := exists_iteratedDeriv_ne_zero_of_not_polynomial hf hn 0
  intro r hr _
  exact lt_of_lt_of_le (mul_pos (div_pos (norm_pos_iff.mpr hd) (by positivity)) (pow_pos hr n))
    (cauchy_circleMaximum hf n hr)

/-! ## Essential singularities at infinity -/

/-- A polynomial upper bound on the exterior makes infinity at most a pole.
Multiplication by one extra power ensures that the regularized function tends to zero. -/
theorem meromorphicAt_inv_of_polynomial_bound {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) {n : ℕ}
    (hbound : ∀ᶠ r : ℝ in atTop, circleMaximum f r ≤ r ^ n) :
    MeromorphicAt (fun z : ℂ ↦ f z⁻¹) 0 := by
  let g := fun z : ℂ ↦ z ^ (n + 1) * f z⁻¹
  have hfar : Tendsto (fun z : ℂ ↦ ‖z⁻¹‖) (𝓝[≠] 0) atTop := tendsto_norm_inv_nhdsNE_zero_atTop
  have hopen : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [hfar.eventually_gt_atTop R, self_mem_nhdsWithin] with z hR hz
    have hdiff := hf.differentiableAt (hopen.mem_nhds hR)
    exact (differentiableAt_id.pow _).mul (hdiff.comp z (differentiableAt_inv (show z ≠ 0 from hz)))
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖g z‖ ≤ ‖z‖ := by
    filter_upwards [hfar.eventually hbound, hfar.eventually_gt_atTop R,
      self_mem_nhdsWithin] with z hM hR hz
    have hz0 : z ≠ 0 := hz
    have hb : ‖f z⁻¹‖ ≤ ‖z⁻¹‖ ^ n :=
      ((isGreatest_circleMaximum (norm_nonneg _) (continuousOn_growthSphere hf hR)).2
        ⟨z⁻¹, by simp, rfl⟩).trans hM
    calc
      ‖g z‖ = ‖z‖ ^ (n + 1) * ‖f z⁻¹‖ := by simp [g]
      _ ≤ ‖z‖ ^ (n + 1) * ‖z⁻¹‖ ^ n := by gcongr
      _ = ‖z‖ := by rw [norm_inv, inv_pow, pow_succ]; field_simp [norm_ne_zero_iff.mpr hz0]
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 0) := squeeze_zero_norm' hsmall
    (by simpa using (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds)
  have hc : ContinuousAt g 0 := continuousAt_iff_punctured_nhds.mpr (by simpa [g] using hlim)
  refine ⟨n + 1, ?_⟩
  simpa [g, smul_eq_mul] using
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc

/-- At an essential singularity the maximum exceeds every fixed integer power arbitrarily far out. -/
theorem frequently_pow_lt_circleMaximum {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (he : ¬ MeromorphicAt (fun z : ℂ ↦ f z⁻¹) 0)
    (n : ℕ) : ∃ᶠ r : ℝ in atTop, r ^ n < circleMaximum f r := by
  by_contra h
  apply he
  apply meromorphicAt_inv_of_polynomial_bound hf (n := n)
  simpa using (not_frequently.mp h)

private theorem circleMaximum_pos_exterior {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (he : ¬ MeromorphicAt (fun z : ℂ ↦ f z⁻¹) 0)
    {r : ℝ} (hr : 0 < r) (hR : R < r) : 0 < circleMaximum f r := by
  obtain ⟨s, hrs, hs⟩ := frequently_atTop'.1 (frequently_pow_lt_circleMaximum hf he 0) r
  have hs0 := hr.trans hrs
  have hls := Real.log_lt_log hr hrs
  have hlt : Real.log s < Real.log s + 1 := by linarith
  have H := circleMaximum_three_circles hf (l := Real.log r) (t := Real.log s)
    (u := Real.log s + 1) (by simpa [Real.exp_log hr]) (hls.trans hlt) hls.le hlt.le
  rw [Real.exp_log hr, Real.exp_log hs0] at H
  by_contra! h
  obtain ⟨z, _, hz⟩ := (isGreatest_circleMaximum hr.le (continuousOn_growthSphere hf hR)).1
  have hz0 : circleMaximum f r = 0 := le_antisymm h (by rw [← hz]; exact norm_nonneg _)
  have hpow : 0 < 1 - (Real.log s - Real.log r) / (Real.log s + 1 - Real.log r) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [hz0, Real.zero_rpow hpow.ne', zero_mul] at H
  simp only [pow_zero] at hs
  linarith

/-- Appendix A for any function holomorphic on an open exterior with an essential singularity
at infinity. Values inside the excluded disk are arbitrary. -/
theorem maximumModulusGrowth_exterior {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z | R < ‖z‖}) (he : ¬ MeromorphicAt (fun z : ℂ ↦ f z⁻¹) 0) :
    MaximumModulusGrowth f R := by
  have hp := fun r hr hR ↦ circleMaximum_pos_exterior hf he (r := r) hr hR
  have hc := convexOn_log_circleMaximum hf (convex_exteriorLogRadii R)
    (fun _ ht ↦ ht) (fun t ht ↦ hp _ (Real.exp_pos t) ht)
  apply maximumModulusGrowth_of_bounds hf hp
  intro C
  let φ := fun t ↦ Real.log (circleMaximum f (Real.exp t))
  obtain ⟨x, hx⟩ := (Real.tendsto_exp_atTop.eventually_gt_atTop R).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  obtain ⟨s, hs, hlarge⟩ := frequently_atTop'.1 (frequently_pow_lt_circleMaximum hf he n)
    (Real.exp (max x (max 0 (φ x - C * x))))
  have hs0 := (Real.exp_pos _).trans hs
  let y := Real.log s
  have hmax : max x (max 0 (φ x - C * x)) < y := (Real.lt_log_iff_exp_lt hs0).mpr hs
  have hxy : x < y := (le_max_left ..).trans_lt hmax
  have hy0 : 0 < y := ((le_max_left ..).trans (le_max_right ..)).trans_lt hmax
  have hyx : φ x - C * x < y := ((le_max_right ..).trans (le_max_right ..)).trans_lt hmax
  have hh : (n : ℝ) * y ≤ φ y := by
    simpa [φ, y, Real.exp_log hs0, Real.log_pow] using
      Real.log_le_log (pow_pos hs0 n) hlarge.le
  have hy : C * y ≤ φ y := by nlinarith [mul_lt_mul_of_pos_right hn hy0]
  -- A single secant of slope at least C bounds every later adjacent secant below.
  have hsec : C ≤ (φ y - φ x) / (y - x) := by
    apply (le_div_iff₀ (sub_pos.mpr hxy)).mpr
    nlinarith [mul_lt_mul_of_pos_right hn hy0]
  filter_upwards [eventually_gt_atTop s, eventually_gt_atTop R] with r hsr hR
  have hr := hs0.trans hsr
  have hyt : y < Real.log r := Real.log_lt_log hs0 hsr
  have ht : Real.log r ∈ exteriorLogRadii R := by simpa [exteriorLogRadii, Real.exp_log hr]
  have H := (le_div_iff₀ (sub_pos.mpr hyt)).mp
    (hsec.trans (hc.slope_mono_adjacent hx ht hxy hyt))
  have hlog : C * Real.log r ≤ φ (Real.log r) := by change C * (Real.log r - y) ≤ φ (Real.log r) - φ y at H; linarith
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hr _) (hp r hr hR)).mp
  simpa [Real.log_rpow hr, φ, Real.exp_log hr] using hlog

end Escaping
