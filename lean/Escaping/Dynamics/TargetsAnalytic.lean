/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.TargetsDisk
public import Escaping.Dynamics.TargetsRates
public import Escaping.Analysis.Schottky

/-! # Large annulus coverings and fast orbit levels at an essential singularity -/

@[expose] public section
noncomputable section
namespace Escaping.Targets
open Set Filter Metric
open scoped Topology

private theorem exists_halfDiskBound : ∃ B : ℝ, 0 < B ∧ HalfDiskBound B := by
  let B := max 102 (Real.exp (4*(Real.log 102+100)))
  refine ⟨B, (by norm_num : (0:ℝ) < 102).trans_le (le_max_left ..), ?_⟩
  intro g hg hom hs
  rcases le_or_gt ‖g 0‖ 102 with small | large
  · exact small.trans (le_max_left ..)
  · have hn : ‖(-1/2 : ℂ)‖ = 1/2 := by norm_num [norm_div]
    have H := (schottky_distance (ζ := -1/2) hg hom (by rw [hn]; norm_num)
      (by norm_num : (2 : ℝ) ≤ 102) large hs).2
    rw [hn] at H
    have hlog := Real.log_pos (by linarith : 1 < ‖g 0‖)
    have mul := (le_div_iff₀ (by linarith : 0 < Real.log ‖g 0‖ + 100)).mp H
    apply le_trans _ (le_max_right ..)
    rw [← Real.log_le_log_iff (by linarith : 0 < ‖g 0‖) (Real.exp_pos _), Real.log_exp]
    linarith

/-- The omitted subset of the disk of radius 50M has diameter at most M/2 eventually.
The proof compares the radii r and 5r/4 using one Schottky disk. -/
theorem eventually_omitted_diam {f : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (hg : MaximumModulusGrowth f P) :
    ∀ᶠ r : ℝ in atTop,
      diam (closedBall 0 (50*circleMaximum f r) \ f '' openAnnulus r) ≤ circleMaximum f r/2 := by
  obtain ⟨B, hB, hsch⟩ := exists_halfDiskBound
  let C := 100*B+50
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [eventually_outer_peak hg hC, eventually_gt_atTop (0:ℝ), eventually_gt_atTop (2*P)]
    with r peak hr hrP
  have hP : P < r := by linarith
  have hr' : 0 < (5/4)*r := by positivity
  have hP' : P < (5/4)*r := by linarith
  have hm := hg.positive _ hr hP
  obtain ⟨z, hz, he⟩ := (isGreatest_circleMaximum hr'.le (continuousOn_growthSphere hf hP')).1
  apply omitted_diam_le_of_peak hsch hB.le hr hm
    (hf.mono fun w hw => by have := hw.1; change P < ‖w‖; linarith)
    (fun w hw => (isGreatest_circleMaximum hr.le (continuousOn_growthSphere hf hP)).2
      ⟨w, by simpa [mem_sphere] using hw, rfl⟩) (by simpa [mem_sphere] using hz)
  change ‖f z‖ = circleMaximum f ((5/4)*r) at he
  rw [he]
  exact peak

theorem eventually_annulus_dichotomy {f : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (hg : MaximumModulusGrowth f P) :
    ∀ᶠ r : ℝ in atTop, annulus (4*circleMaximum f r) ⊆ f '' openAnnulus r ∨
      annulus (20*circleMaximum f r) ⊆ f '' openAnnulus r := by
  filter_upwards [eventually_omitted_diam hf hg, eventually_gt_atTop P, eventually_gt_atTop (0:ℝ)]
    with r hd hrP hr
  have hm := hg.positive r hr hrP
  exact annulus_dichotomy_of_diam hm (hd.trans_lt (by linarith))

/-- The annulus alternative for actual transcendental entire functions. -/
theorem annulus_dichotomy_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ r : ℝ in atTop, annulus (4*circleMaximum f r) ⊆ f '' openAnnulus r ∨
      annulus (20*circleMaximum f r) ⊆ f '' openAnnulus r :=
  eventually_annulus_dichotomy hf.differentiableOn (maximumModulusGrowth_entire hf hn)

/-- The same alternative holds with arbitrary poles confined inside the excluded disk. -/
theorem annulus_dichotomy_exterior {f : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (he : ¬ MeromorphicAt (fun z : ℂ => f z⁻¹) 0) :
    ∀ᶠ r : ℝ in atTop, annulus (4*circleMaximum f r) ⊆ f '' openAnnulus r ∨
      annulus (20*circleMaximum f r) ⊆ f '' openAnnulus r :=
  eventually_annulus_dichotomy hf (maximumModulusGrowth_exterior hf he)

theorem eventually_fast_levels_of_growth {f : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (hg : MaximumModulusGrowth f P) :
    ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, ∀ n : ℕ, (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖ := by
  obtain ⟨a, ha, hmono, hgr⟩ := growth_ray hg
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_annulus_dichotomy hf hg)
  let c := max a b
  have hc : 0 < c := ((le_max_left ..).trans_lt ha).trans_le (le_max_left ..)
  apply eventually_atTop.mpr
  refine ⟨c, fun R hR => fast_levels_of_annulus_covers f _ hc hR
    (hmono.mono (Ici_subset_Ici.mpr (le_max_left ..))) (fun r hr => hgr _ ((le_max_left ..).trans hr))
    (fun r hr => hf.continuousOn.mono ?_) (fun r hr => ((hb _ ((le_max_right ..).trans hr))).imp
      (fun h => h.trans (image_mono (openAnnulus_subset_annulus r)))
      (fun h => h.trans (image_mono (openAnnulus_subset_annulus r))))⟩
  intro z hz
  have ha' : 2*P < c := ((le_max_right ..).trans_lt ha).trans_le (le_max_left ..)
  change P < ‖z‖
  linarith [hz.1]

/-- All nonnegative fast-escaping levels are occupied for an actual transcendental entire map. -/
theorem fast_levels_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, ∀ n : ℕ, (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖ :=
  eventually_fast_levels_of_growth hf.differentiableOn (maximumModulusGrowth_entire hf hn)

/-- The same conclusions hold for a function holomorphic outside its pole disk and essential
at infinity. Values assigned inside that disk play no role in the orbit constructed here. -/
theorem fast_levels_exterior {f : ℂ → ℂ} {P : ℝ}
    (hf : DifferentiableOn ℂ f {z | P < ‖z‖}) (he : ¬ MeromorphicAt (fun z : ℂ => f z⁻¹) 0) :
    ∀ᶠ R : ℝ in atTop, ∀ L : ℕ, ∃ z : ℂ, ∀ n : ℕ, (circleMaximum f)^[n+L] R ≤ ‖f^[n] z‖ :=
  eventually_fast_levels_of_growth hf (maximumModulusGrowth_exterior hf he)

end Escaping.Targets
