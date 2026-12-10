/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic

/-! # Spherical normality of a holomorphic family avoiding a disk -/

@[expose] public section
noncomputable section
namespace Escaping.Dip
open Set Filter Metric
open scoped Topology OnePoint BoundedContinuousFunction NNReal

/-- Normality on a neighborhood of the center. Convergence is in the compact-open
topology on continuous sphere-valued maps on a closed disk of positive radius. -/
def SphericallyNormalAt (F : ℕ → ℂ → ℂ) (hc : ∀ n, Continuous (F n)) (q : ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(closedBall q r, OnePoint ℂ),
    Tendsto (fun j ↦ (⟨fun z ↦ (F (u (v j)) z : OnePoint ℂ),
      OnePoint.continuous_coe.comp ((hc _).comp continuous_subtype_val)⟩ :
        C(closedBall q r, OnePoint ℂ))) atTop (𝓝 g)

private theorem sphere_tendsto_infty {α : Type*} {l : Filter α} {f : α → ℂ}
    (h : Tendsto (fun x ↦ ‖f x‖) l atTop) :
    Tendsto (fun x ↦ (f x : OnePoint ℂ)) l (𝓝 ∞) := by
  change Tendsto (OnePoint.some ∘ f) _ _
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.mp h

/-- Spherical inversion chart, including its value at zero. -/
private def fromReciprocal : C(ℂ, OnePoint ℂ) where
  toFun z := if z = 0 then ∞ else (z⁻¹ : ℂ)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [continuousAt_iff_punctured_nhds, ite_eq_left rfl]
      apply Tendsto.congr' _ (sphere_tendsto_infty (tendsto_norm_cobounded_atTop.comp tendsto_inv₀_nhdsNE_zero))
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [show z ≠ 0 from hz]
    · apply ContinuousAt.congr_of_eventuallyEq (f := fun w : ℂ ↦ OnePoint.some w⁻¹)
      · exact OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      · filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        simp [show w ≠ 0 from hw]

variable {F : ℕ → ℂ → ℂ} {q : ℂ} {B δ : ℝ}

/-- Cauchy's derivative estimate and Arzelà–Ascoli applied to the reciprocals.
The sphere-valued subsequential limits include poles and the constant infinity map. -/
theorem normalDisk_of_avoids_ball (hd : 0 < δ) (hB : 0 < B)
    (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ))
    (hout : ∀ n z, z ∈ ball q δ → B < ‖F n z‖) :
    ∃ r > (0:ℝ), r < δ ∧ ∃ M : ℕ → C(closedBall q r, OnePoint ℂ),
      (∀ n z, M n z = (F n z : OnePoint ℂ)) ∧
      ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(closedBall q r, OnePoint ℂ),
        Tendsto (fun j ↦ M (u (v j))) atTop (𝓝 g) := by
  let r := δ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let K := closedBall q r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  let G := fun n z ↦ (F n z)⁻¹
  have nz (n z) (hz : z ∈ ball q δ) : F n z ≠ 0 := norm_pos_iff.mp (hB.trans (hout n z hz))
  have dG (n) : DifferentiableOn ℂ (G n) (ball q δ) := (hf n).inv (nz n)
  have bG (n z) (hz : z ∈ ball q δ) : ‖G n z‖ ≤ B⁻¹ := by
    change ‖(F n z)⁻¹‖ ≤ B⁻¹
    rw [norm_inv]
    exact inv_anti₀ hB (hout n z hz).le
  have inside {x : ℂ} (hx : x ∈ K) : closedBall x r ⊆ ball q δ := by
    intro z hz
    have hx' : dist x q ≤ r := hx
    have hz' : dist z x ≤ r := hz
    rw [mem_ball]
    calc
      _ ≤ dist z x + dist x q := dist_triangle .. 
      _ ≤ r + r := add_le_add hz' hx'
      _ < δ := by dsimp [r]; linarith
  have inK {x : ℂ} (hx : x ∈ K) := inside hx (mem_closedBall_self hr.le)
  let L : ℝ≥0 := ⟨B⁻¹/r, by positivity⟩
  have lip (n : ℕ) : LipschitzOnWith L (G n) K := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le _ _ (convex_closedBall ..)
    · exact fun x hx ↦ (dG n).differentiableAt (isOpen_ball.mem_nhds (inK hx))
    · intro x hx
      change ‖deriv (G n) x‖ ≤ B⁻¹/r
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((dG n).diffContOnCl_ball (inside hx)) (fun z hz ↦ bG n z (inside hx (sphere_subset_closedBall hz)))
  let E := ContinuousMap.isometryEquivBoundedOfCompact K ℂ
  let Gc (n : ℕ) : C(K, ℂ) := ⟨_, ((lip n).to_restrict).continuous⟩
  let Gb (n : ℕ) := E (Gc n)
  have evalGb (n : ℕ) (x : K) : Gb n x = G n x := rfl
  have hcomp : IsCompact (closure (range Gb)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 B⁻¹) (isCompact_closedBall ..)
    · rintro _ x ⟨n, rfl⟩
      simpa [mem_closedBall, evalGb] using bG n x (inK x.2)
    · apply Metric.equicontinuous_of_continuity_modulus (fun t ↦ (L:ℝ)*t)
        (by simpa using (tendsto_const_nhds (x := (L:ℝ))).mul (tendsto_id (x := 𝓝 (0:ℝ)))) 
      rintro x y ⟨_, n, rfl⟩
      change dist (Gb n x) (Gb n y) ≤ _
      exact (lip n).to_restrict.dist_le_mul x y
  refine ⟨r, hr, by dsimp [r]; linarith, fun n ↦ fromReciprocal.comp (Gc n), ?_, fun u ↦ ?_⟩
  · intro n z
    change (if (F n z)⁻¹ = 0 then ∞ else OnePoint.some (((F n z)⁻¹)⁻¹)) = _
    simp [nz _ _ (inK z.2)]
  obtain ⟨g, _, v, hv, hvg⟩ := hcomp.tendsto_subseq (fun j ↦ subset_closure (mem_range_self (u j)) :
    ∀ j, Gb (u j) ∈ closure (range Gb))
  refine ⟨v, hv, fromReciprocal.comp (E.symm g), ?_⟩
  have lim := ((ContinuousMap.continuous_postcomp fromReciprocal).continuousAt.tendsto.comp
    (E.symm.continuous.continuousAt.tendsto.comp hvg))
  exact lim.congr (fun _ ↦ rfl)

/-- In particular a family of globally continuous maps holomorphic on the
disk is spherically normal on a neighborhood of the center. -/
theorem normalAt_of_avoids_ball (hc : ∀ n, Continuous (F n))
    (hd : 0 < δ) (hB : 0 < B) (hf : ∀ n, DifferentiableOn ℂ (F n) (ball q δ))
    (hout : ∀ n z, z ∈ ball q δ → B < ‖F n z‖) : SphericallyNormalAt F hc q := by
  obtain ⟨r, hr, _, M, hm, hM⟩ := normalDisk_of_avoids_ball hd hB hf hout
  refine ⟨r, hr, fun u ↦ ?_⟩
  obtain ⟨v, hv, g, hg⟩ := hM u
  exact ⟨v, hv, g, hg.congr (fun j ↦ ContinuousMap.ext (hm _))⟩

end Escaping.Dip
