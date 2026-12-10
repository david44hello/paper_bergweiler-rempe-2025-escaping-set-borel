/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.LocalComplexity
public import Escaping.Dynamics.FastSeed
public import Escaping.Dynamics.FatouTargets
public import Escaping.Analysis.Montel
public import Escaping.Analysis.DipEntire
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Simultaneous Baire coding for transcendental entire maps -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Metric Topology Julia Itinerary
open scoped Topology

def dyadicGrowth (n : ℕ) := Real.exp (2^(n+1) : ℝ)

theorem dyadicGrowth_monotone : Monotone dyadicGrowth := by
  intro i j hij
  exact Real.exp_le_exp.mpr (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hij))

theorem dyadicGrowth_tendsto : Tendsto dyadicGrowth atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1))

theorem fast_seed_exists {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    (seeds f hf.continuous dyadicGrowth).Nonempty := by
  obtain ⟨R,hr,hj⟩ := ((Fatou.eventually_iterated_radii hf hn).and
    (Fatou.julia_fast_levels_entire hf hn)).exists
  obtain ⟨z,jz,hz⟩ := hj 0
  refine ⟨z,jz,0,fun n => ?_⟩
  rw [Nat.zero_add,dyadicGrowth]
  exact (hr n).2.trans (by simpa only [Nat.add_zero] using hz n)

theorem ladder_dips {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (T : TargetLadder f hf.continuous dyadicGrowth) :
    dips f (seeds f hf.continuous dyadicGrowth) dyadicGrowth T.r := by
  intro a q hq hg W hW qW
  have H := T.above a 0
  change T.r a + 1 < ‖T.first a‖ ∧ T.r a + 1 < ‖T.second a‖ at H
  have hR := T.one_le a
  have hg' (n : ℕ) := hg n
  rw [← T.next] at hg'
  obtain ⟨w,hw,t,safe,ht⟩ := Dip.entire_two_target_dip_of_not_normalAt hf
    (hW.mem_nhds qW) (by linarith : 0 < T.r a) (T.ne a)
    (by linarith [H.1] : T.r a + 1/2 < ‖T.first a‖)
    (by linarith [H.2] : T.r a + 1/2 < ‖T.second a‖) hg' hq.1
  have hi : ‖T.first a‖ < T.r (a+1) ∧ ‖T.second a‖ < T.r (a+1) := by
    rw [← T.next]; constructor <;> linarith [le_max_left ‖T.first a‖ ‖T.second a‖,le_max_right ‖T.first a‖ ‖T.second a‖]
  refine ⟨w,hw,t,ht.elim (fun e => e ▸ T.first_mem a) (fun e => e ▸ T.second_mem a),
    ht.elim (fun e => e ▸ hi.1) (fun e => e ▸ hi.2),fun j hj => by linarith [safe j hj],?_⟩
  intro j
  rcases ht with h|h
  · rw [h]; linarith [(T.above a j).1]
  · rw [h]; linarith [(T.above a j).2]

/-- A single Baire embedding simultaneously detects escape, slow escape,
and bungee behavior in every open set meeting the actual Julia set.
Any divergent comparison sequence can be used for the slow-escape guard. -/
theorem entire_wadge_embedding {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) (rate : ℕ → ℝ) (rg : Tendsto rate atTop atTop)
    {U : Set ℂ} (hU : IsOpen U) (hne : (U ∩ julia f hf.continuous).Nonempty) :
    ∃ Φ : BaireSeq → ℂ, IsEmbedding Φ ∧
      range Φ ⊆ (U ∩ julia f hf.continuous) \ (Entire.bounded f ∪ Entire.fast f rate) ∧
      Φ ⁻¹' Entire.escaping f = C₃ ∧ Φ ⁻¹' Entire.bungee f = C₃ᶜ ∧
      Φ ⁻¹' Entire.slow f rate = C₃ ∧
      ¬ Sigma₃ (U ∩ julia f hf.continuous ∩ Entire.escaping f) ∧
      ¬ Pi₃ (U ∩ julia f hf.continuous ∩ Entire.bungee f) ∧
      ¬ Sigma₃ (U ∩ julia f hf.continuous ∩ Entire.slow f rate) := by
  have ho : IsOpenMap f := (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).is_constant_or_isOpenMap.resolve_left (by
    rintro ⟨c,h⟩; exact hn ⟨Polynomial.C c, fun z => by simp [h z]⟩)
  obtain ⟨z,hz⟩ := fast_seed_exists hf hn
  let T := targetLadder f hf.continuous dyadicGrowth ho dyadicGrowth_monotone dyadicGrowth_tendsto hz
  let E := seeds f hf.continuous dyadicGrowth
  have hinv := seeds_invariant f hf.continuous dyadicGrowth ho dyadicGrowth_monotone
  obtain ⟨q,hqU,hqJ⟩ := hne
  have dense := Dip.mem_closure_of_not_normalAt_iterates hf (E := E) (fun x => (hinv x).mp)
    (T.first_mem 0) (T.second_mem 0) (T.ne 0) hqJ
  have patch : (U ∩ E).Nonempty := mem_closure_iff.mp dense U hU hqU
  exact local_complexity_from_dips f hf.continuous ho _ E (isClosed_julia ..) inter_subset_left
    hinv dyadicGrowth T.r rate dyadicGrowth_monotone dyadicGrowth_tendsto T.inc T.unbounded rg
    (fun _ h => h.2) (ladder_dips hf T) U hU patch

end Escaping
