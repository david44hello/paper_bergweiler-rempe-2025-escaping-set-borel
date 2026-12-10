/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Escaping.Dynamics.Orbits
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.GDelta.MetrizableSpace

/-! # Entire iterates and Borel classes for the five orbit sets -/

@[expose] public section
namespace Escaping.Entire
open Set Filter

def escaping (f : ℂ → ℂ) : Set ℂ := {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop}
def bounded (f : ℂ → ℂ) : Set ℂ := {z | ∃ M : ℕ, ∀ n, ‖f^[n] z‖ ≤ M}
def bungee (f : ℂ → ℂ) : Set ℂ := (escaping f ∪ bounded f)ᶜ

/-- For the fast escaping set take the comparison sequence to be the
successive iterates of the maximum modulus at the admissible radius. -/
def fast (f : ℂ → ℂ) (rate : ℕ → ℝ) : Set ℂ :=
  {z | ∃ L, ∀ n, rate n ≤ ‖f^[n+L] z‖}
def slow (f : ℂ → ℂ) (rate : ℕ → ℝ) := escaping f \ fast f rate

theorem finite_eq (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    Orbit.atTime (OnePoint.some ∘ f) n z = (f^[n] z : Orbit.Sphere) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (f z)

theorem escaping_eq (f : ℂ → ℂ) : escaping f = Orbit.escaping (OnePoint.some ∘ f) := by
  ext z
  constructor
  · intro h
    exact ⟨fun n => f^[n] z,fun n => finite_eq _ _ _,h⟩
  · rintro ⟨a,he,ha⟩
    have eq : (fun n => f^[n] z) = a :=
      funext fun n => OnePoint.coe_injective ((finite_eq f n z).symm.trans (he n))
    change Tendsto (fun n => ‖(fun i => f^[i] z) n‖) atTop atTop
    rwa [eq]

theorem bounded_eq (f : ℂ → ℂ) : bounded f = Orbit.bounded (OnePoint.some ∘ f) := by
  ext z
  constructor
  · rintro ⟨M,h⟩
    exact ⟨fun n => f^[n] z,M,fun _ => finite_eq ..,h⟩
  · rintro ⟨a,M,he,ha⟩
    refine ⟨M,fun n => ?_⟩
    rw [show f^[n] z = a n from OnePoint.coe_injective ((finite_eq f n z).symm.trans (he n))]
    exact ha n

theorem fast_sigma₂ {f : ℂ → ℂ} (hf : Continuous f) (rate : ℕ → ℝ) : Sigma₂ (fast f rate) := by
  use fun L => ⋂ n, {z | rate n ≤ ‖f^[n+L] z‖}
  exact ⟨fun L => isClosed_iInter fun n => isClosed_le continuous_const (hf.iterate _).norm,
    by ext z; simp [fast]⟩

theorem bungee_eq (f : ℂ → ℂ) : bungee f = Orbit.bungee (OnePoint.some ∘ f) := by
  have live : Orbit.live (OnePoint.some ∘ f) = univ := by
    ext z
    simp only [Orbit.live,mem_ofPred_eq,mem_univ,iff_true]
    intro n
    rw [finite_eq]; exact OnePoint.coe_ne_infty _
  rw [bungee,Orbit.bungee,live,escaping_eq,bounded_eq,Set.sdiff_eq_compl_inter,inter_univ]

/-- Continuous plane maps satisfy all the Borel upper bounds, for any
comparison sequence. No holomorphicity or lower-growth assumption is needed. -/
theorem upper_bounds (f : ℂ → ℂ) (hf : Continuous f) (rate : ℕ → ℝ) :
    Pi₃ (escaping f) ∧ Sigma₂ (bounded f) ∧ Sigma₃ (bungee f) ∧ Sigma₂ (fast f rate) ∧ Pi₃ (slow f rate) := by
  have hc := OnePoint.continuous_coe.comp hf
  have esc : Pi₃ (escaping f) := escaping_eq f ▸ Orbit.escaping_pi₃ _ hc
  have bound : Sigma₂ (bounded f) := bounded_eq f ▸ Orbit.bounded_sigma₂ _ hc
  have bun : Sigma₃ (bungee f) := bungee_eq f ▸ Orbit.bungee_sigma₃ _ hc
  have hfast := fast_sigma₂ hf rate
  refine ⟨esc,bound,bun,hfast,?_⟩
  obtain ⟨S,hS,hs⟩ := esc
  obtain ⟨O,hO,ho⟩ := hfast.compl_isGδ.eq_iInter_nat
  have inter {s t : Set ℂ} (a : Sigma₂ s) (b : Sigma₂ t) : Sigma₂ (s ∩ t) := by
    obtain ⟨F,hF,rfl⟩ := a
    obtain ⟨G,hG,rfl⟩ := b
    refine ⟨fun n => F n.unpair.1 ∩ G n.unpair.2,fun n => (hF _).inter (hG _),?_⟩
    ext x
    simp only [mem_inter_iff,mem_iUnion]
    constructor
    · rintro ⟨⟨i,hi⟩,j,hj⟩
      exact ⟨Nat.pair i j,by simpa using And.intro hi hj⟩
    · rintro ⟨n,hi,hj⟩; exact ⟨⟨_,hi⟩,_,hj⟩
  refine ⟨fun n => S n ∩ O n,fun n => inter (hS n) ?_,?_⟩
  · simpa using sigma₂_compl_of_isGδ (hO n).isClosed_compl.isGδ
  · change escaping f ∩ (fast f rate)ᶜ = _
    rw [hs,ho]
    ext z; simp [forall_and]

end Escaping.Entire
