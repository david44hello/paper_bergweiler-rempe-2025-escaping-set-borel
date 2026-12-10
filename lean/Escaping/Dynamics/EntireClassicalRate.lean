/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.EntireWadge
public import Escaping.Dynamics.Evasion

/-! # The classical maximum-modulus rate and the complete slow-escape test -/

@[expose] public section
noncomputable section
namespace Escaping
open Set Filter Topology Julia Entire

theorem entire_classical_embedding {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop, ∀ U : Set ℂ, IsOpen U → (U ∩ julia f hf.continuous).Nonempty →
      let rate := fun n : ℕ => (circleMaximum f)^[n] R
      ∃ Φ : BaireSeq → ℂ, IsEmbedding Φ ∧
        range Φ ⊆ (U ∩ julia f hf.continuous) \ (bounded f ∪ fast f rate) ∧
        Φ ⁻¹' escaping f = C₃ ∧ Φ ⁻¹' bungee f = C₃ᶜ ∧ Φ ⁻¹' slow f rate = C₃ ∧
        ¬ Sigma₃ (U ∩ julia f hf.continuous ∩ escaping f) ∧
        ¬ Pi₃ (U ∩ julia f hf.continuous ∩ bungee f) ∧
        ¬ Sigma₃ (U ∩ julia f hf.continuous ∩ slow f rate) := by
  filter_upwards [Fatou.eventually_iterated_radii hf hn] with R h
  exact fun _ hU hm => entire_wadge_embedding hf hn _
    (tendsto_atTop_mono (fun n => (h n).1) (tendsto_atTop_add_const_left atTop R tendsto_natCast_atTop_atTop))
    hU hm

theorem entire_forward_orbit_evasion {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) {U B : Set ℂ}
    (hU : IsOpen U) (hm : (U ∩ julia f hf.continuous).Nonempty)
    (hB : Sigma₃ B) (sub : B ⊆ escaping f) :
    ∃ z ∈ U ∩ julia f hf.continuous, z ∈ escaping f ∧ ∀ n : ℕ, f^[n] z ∉ B := by
  obtain ⟨φ,emb,loc,ee,_⟩ := entire_wadge_embedding hf hn (fun n : ℕ => (n:ℝ))
    tendsto_natCast_atTop_atTop hU hm
  exact orbit_evasion_of_reduction hf.continuous emb.continuous (fun _ h => (loc h).1) ee hB sub

end Escaping
