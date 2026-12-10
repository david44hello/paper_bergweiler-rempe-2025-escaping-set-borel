/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Standalone Palomar Challenge — Bergweiler and Rempe's (2025) Borel Complexity Problem

Standalone pure-Mathlib statements for the eight main formalized theorems of
*Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a Negative Answer*
(Dave Goel, v1.01):
1. `Escaping.Orbit.meromorphic_classification` (Theorem 1.1 & Theorem 1.4 local coding);
2. `Escaping.meromorphic_local_wadge_complete` (Theorem 1.4 constructive local Wadge completeness);
3. `Escaping.Orbit.meromorphic_forward_orbit_evasion` (Corollary 1.2 dense forward-orbit evasion);
4. `Escaping.entire_five_set_classification` (Theorem 1.5 & Proposition 5.1 complete 5-set classification);
5. `Escaping.entire_wadge_embedding` (Theorem 1.4 entire simultaneous embedding for any divergent rate);
6. `Escaping.Dip.meromorphic_three_target_dip` (Lemma 3.1 Universal Meromorphic Dip Lemma);
7. `Escaping.explicit_punctured_metric` (Proposition A.2 explicit ultrahyperbolic metric on `ℂ \ {0, 1}`);
8. `Escaping.schottky_distance` (Corollary A.3 explicit quantitative Schottky-Ahlfors inequality).
-/

@[expose] public section
noncomputable section
open Set Filter Metric Topology InnerProductSpace
namespace Escaping
abbrev BaireSeq := ℕ → ℕ
abbrev CantorSeq := ℕ → Bool

def C₃ : Set BaireSeq := {x | Tendsto x atTop atTop}
def C₂ : Set CantorSeq := {x | ∃ N, ∀ n ≥ N, x n = false}

variable {X : Type*} [TopologicalSpace X]

def Sigma₂ (s : Set X) : Prop := ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n
def Pi₃ (s : Set X) : Prop := ∃ F : ℕ → Set X, (∀ n, Sigma₂ (F n)) ∧ s = ⋂ n, F n
def Sigma₃ (s : Set X) : Prop := ∃ G : ℕ → Set X, (∀ n, IsGδ (G n)) ∧ s = ⋃ n, G n

def Reduces {Y : Type*} [TopologicalSpace Y] (s : Set X) (t : Set Y) : Prop :=
  ∃ f : X → Y, Continuous f ∧ f ⁻¹' t = s
end Escaping

namespace Escaping.Orbit
open scoped OnePoint
abbrev Sphere := OnePoint ℂ

/-- Infinity is absorbing solely to record that a finite orbit has stopped. -/
def step (f : ℂ → Sphere) : Sphere → Sphere := OnePoint.rec ∞ f
def atTime (f : ℂ → Sphere) (n : ℕ) (z : ℂ) := (step f)^[n] (z : Sphere)
def live (f : ℂ → Sphere) := {z | ∀ n, atTime f n z ≠ ∞}

def escaping (f : ℂ → Sphere) : Set ℂ :=
  {z | ∃ a : ℕ → ℂ, (∀ n, atTime f n z = a n) ∧ Tendsto (fun n => ‖a n‖) atTop atTop}

def bounded (f : ℂ → Sphere) : Set ℂ :=
  {z | ∃ (a : ℕ → ℂ) (M : ℕ), (∀ n, atTime f n z = a n) ∧ ∀ n, ‖a n‖ ≤ M}

def bungee (f : ℂ → Sphere) := live f \ (escaping f ∪ bounded f)
end Escaping.Orbit

namespace Escaping.PoleChasing
open Orbit
open scoped OnePoint
def NormalIteratesOn (f : ℂ → Sphere) (U : Set ℂ) : Prop :=
  ∃ F : ℕ → C(U, Sphere), (∀ n z, F n z = atTime f n z.val) ∧
    ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(U, Sphere),
      Tendsto (fun n => F (u (v n))) atTop (𝓝 g)

/-- The Fatou set is the union of the open prepole-free regions of spherical normality. -/
def fatou (f : ℂ → Sphere) : Set ℂ :=
  ⋃₀ {U : Set ℂ | IsOpen U ∧ U ⊆ live f ∧ NormalIteratesOn f U}

def julia (f : ℂ → Sphere) : Set ℂ := (fatou f)ᶜ
noncomputable def sphericalValue (g : ℂ → ℂ) (a : ℂ) : Sphere :=
  if meromorphicOrderAt g a < 0 then ∞ else (toMeromorphicNFAt g a a : ℂ)
end Escaping.PoleChasing

namespace Escaping.Dip
open Orbit
def EssentialAtInfinity (f : ℂ → Sphere) : Prop :=
  ¬ MeromorphicAt (fun z : ℂ ↦ (f z⁻¹).elim 0 id) 0

def orbitValue (f : ℂ → Sphere) (n : ℕ) (z : ℂ) : ℂ := (atTime f n z).elim 0 id

def SphericallyNormalAt (F : ℕ → ℂ → ℂ) (hc : ∀ n, Continuous (F n)) (q : ℂ) : Prop :=
  ∃ r > (0 : ℝ), ∀ u : ℕ → ℕ, ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ g : C(closedBall q r, OnePoint ℂ),
    Tendsto (fun j ↦ (⟨fun z ↦ (F (u (v j)) z : OnePoint ℂ),
      OnePoint.continuous_coe.comp ((hc _).comp continuous_subtype_val)⟩ :
        C(closedBall q r, OnePoint ℂ))) atTop (𝓝 g)
end Escaping.Dip

namespace Escaping.Julia
def normal (f : ℂ → ℂ) (hf : Continuous f) (z : ℂ) := Dip.SphericallyNormalAt (fun n => f^[n]) (fun n => hf.iterate n) z

def julia (f : ℂ → ℂ) (hf : Continuous f) : Set ℂ := {z | ¬ normal f hf z}
end Escaping.Julia

namespace Escaping.Entire
def escaping (f : ℂ → ℂ) : Set ℂ := {z | Tendsto (fun n => ‖f^[n] z‖) atTop atTop}
def bounded (f : ℂ → ℂ) : Set ℂ := {z | ∃ M : ℕ, ∀ n, ‖f^[n] z‖ ≤ M}
def bungee (f : ℂ → ℂ) : Set ℂ := (escaping f ∪ bounded f)ᶜ

/-- For the fast escaping set take the comparison sequence to be the
successive iterates of the maximum modulus at the admissible radius. -/
def fast (f : ℂ → ℂ) (rate : ℕ → ℝ) : Set ℂ :=
  {z | ∃ L, ∀ n, rate n ≤ ‖f^[n+L] z‖}
def slow (f : ℂ → ℂ) (rate : ℕ → ℝ) := escaping f \ fast f rate
end Escaping.Entire

namespace Escaping
def circleMaximum (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' sphere 0 r)

def LocalSecondLevel.{u} (J S : Set ℂ) : Prop :=
  Sigma₂ S ∧ Dense (Subtype.val ⁻¹' S : Set J) ∧ IsMeagre (Subtype.val ⁻¹' S : Set J) ∧
    ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
      (∃ φ : CantorSeq → ℂ, IsClosedEmbedding φ ∧ range φ ⊆ U ∩ J ∧ φ ⁻¹' S = C₂) ∧
      ¬ IsGδ (U ∩ (J ∩ S)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
        (E : Set X), Sigma₂ E → Reduces E (U ∩ (J ∩ S))

def twicePuncturedPlane : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}

def sigmaMid (z : ℂ) : ℝ :=
  (1 + Real.sqrt ‖z‖) ^ (1/4 : ℝ) * (1 + Real.sqrt ‖z - 1‖) ^ (1/4 : ℝ) /
    (25 * ‖z‖ ^ (3/4 : ℝ) * ‖z - 1‖ ^ (3/4 : ℝ))

def sigmaInfty (z : ℂ) : ℝ := 1 / (‖z‖ * (Real.log ‖z‖ + 100))

def sigma (z : ℂ) : ℝ :=
  if ‖z‖ ≤ 2 then sigmaMid z else max (sigmaMid z) (sigmaInfty z)
end Escaping

namespace Escaping.Orbit
open PoleChasing Dip
def LocalCoding (f : ℂ → Sphere) (U : Set ℂ) (rate : ℕ → ℝ) : Prop :=
  ∃ Φ : BaireSeq → ℂ, IsEmbedding Φ ∧
    range Φ ⊆ (U ∩ julia f ∩ live f) \ bounded f ∧
    (∀ a, ¬ ∃ L : ℕ, ∀ n, rate n ≤ ‖orbitValue f (n+L) (Φ a)‖) ∧
    Φ ⁻¹' escaping f = C₃ ∧ Φ ⁻¹' bungee f = C₃ᶜ ∧
    ¬ Sigma₃ (U ∩ julia f ∩ escaping f) ∧ ¬ Pi₃ (U ∩ julia f ∩ bungee f)

theorem meromorphic_classification {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) :
    let f := sphericalValue g
    Pi₃ (escaping f) ∧ ¬ Sigma₃ (escaping f) ∧ Sigma₃ (bungee f) ∧ ¬ Pi₃ (bungee f) ∧
      ∀ (U : Set ℂ), IsOpen U → (U ∩ julia f).Nonempty → ∀ (rate : ℕ → ℝ),
        Tendsto rate atTop atTop → LocalCoding f U rate := by
  sorry

theorem meromorphic_forward_orbit_evasion {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {U B : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) (hB : Sigma₃ B)
    (sub : B ⊆ escaping (sphericalValue g)) :
    ∃ z ∈ U ∩ julia (sphericalValue g) ∩ escaping (sphericalValue g),
      ∀ n : ℕ, ∃ w : ℂ, atTime (sphericalValue g) n z = (w : Sphere) ∧ w ∉ B := by
  sorry
end Escaping.Orbit

namespace Escaping
open Orbit PoleChasing Dip
theorem meromorphic_local_wadge_complete.{u} {g : ℂ → ℂ} (hg : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {U : Set ℂ} (hU : IsOpen U)
    (hmeet : (U ∩ julia (sphericalValue g)).Nonempty) :
    let f := sphericalValue g
    let I := U ∩ julia f ∩ escaping f
    let B := U ∩ julia f ∩ bungee f
    Pi₃ I ∧ ¬ Sigma₃ I ∧ Sigma₃ B ∧ ¬ Pi₃ B ∧
      ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
        (S : Set X), (Pi₃ S → Reduces S I) ∧ (Sigma₃ S → Reduces S B) := by
  sorry

open Julia Entire in
theorem entire_five_set_classification.{u} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : ¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z) :
    ∀ᶠ R : ℝ in atTop,
      let rate := fun n : ℕ => (circleMaximum f)^[n] R
      let J := julia f hf.continuous
      let I := escaping f
      let S := slow f rate
      let B := bungee f
      LocalSecondLevel.{u} J (fast f rate) ∧ LocalSecondLevel.{u} J (bounded f) ∧
        Pi₃ I ∧ Pi₃ S ∧ Sigma₃ B ∧
        Dense (Subtype.val ⁻¹' I : Set J) ∧ IsMeagre (Subtype.val ⁻¹' I : Set J) ∧
        Dense (Subtype.val ⁻¹' S : Set J) ∧ IsMeagre (Subtype.val ⁻¹' S : Set J) ∧
        Dense (Subtype.val ⁻¹' B : Set J) ∧ (Subtype.val ⁻¹' B : Set J) ∈ residual _ ∧
        ∀ U : Set ℂ, IsOpen U → (U ∩ J).Nonempty →
          ¬ Sigma₃ (U ∩ J ∩ I) ∧ ¬ Sigma₃ (U ∩ J ∩ S) ∧ ¬ Pi₃ (U ∩ J ∩ B) ∧
          ∀ (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]
            (E : Set X), (Pi₃ E → Reduces E (U ∩ J ∩ S) ∧ Reduces E (U ∩ J ∩ I)) ∧
              (Sigma₃ E → Reduces E (U ∩ J ∩ B)) := by
  sorry

open Julia in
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
  sorry
open scoped Laplacian ContDiff in
theorem explicit_punctured_metric :
    ContinuousOn sigma twicePuncturedPlane ∧ (∀ z ∈ twicePuncturedPlane, 0 < sigma z) ∧
    (∀ z : ℂ, 2 ≤ ‖z‖ → 1/(‖z‖*(Real.log ‖z‖+100)) ≤ sigma z) ∧
    ∀ z ∈ twicePuncturedPlane, ∃ V : Set ℂ, ∃ τ : ℂ → ℝ,
      IsOpen V ∧ z ∈ V ∧ V ⊆ twicePuncturedPlane ∧ (τ = sigmaMid ∨ τ = sigmaInfty) ∧ τ z = sigma z ∧
      ∀ w ∈ V, ContDiffAt ℝ ∞ τ w ∧ 0 < τ w ∧ τ w ≤ sigma w ∧ τ w ^ 2 ≤ Δ (Real.log ∘ τ) w := by
  sorry

theorem schottky_distance {g : ℂ → ℂ} {ζ : ℂ} {A : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (homit : MapsTo g (ball 0 1) twicePuncturedPlane)
    (hζ : ‖ζ‖ < 1) (hA : 2 ≤ A) (h0 : A < ‖g 0‖) (h1 : ‖g ζ‖ ≤ A) :
    Real.log ((Real.log ‖g 0‖ + 100) / (Real.log A + 100)) ≤
      Real.log ((1 + ‖ζ‖) / (1 - ‖ζ‖)) ∧
    1 - ‖ζ‖ ≤ 2 * (Real.log A + 100) / (Real.log ‖g 0‖ + 100) := by
  sorry
end Escaping

namespace Escaping.Dip
open PoleChasing Orbit
theorem meromorphic_three_target_dip {g : ℂ → ℂ} (hmer : MeromorphicOn g univ)
    (he : EssentialAtInfinity (sphericalValue g)) {q a b c : ℂ} {R : ℝ} {W : Set ℂ}
    (hR : 0 < R) (hW : W ∈ 𝓝 q) (hj : q ∈ PoleChasing.julia (sphericalValue g))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : R+1 < ‖a‖) (hb : R+1 < ‖b‖) (hc : R+1 < ‖c‖)
    (hq : ∀ n, ∃ v : ℂ, atTime (sphericalValue g) n q = v ∧
      max (2 * (max (max ‖a‖ ‖b‖) ‖c‖ + 2)) (Real.exp (2^(n+1) : ℝ)) ≤ ‖v‖) :
    ∃ z ∈ W, ∃ n : ℕ, (∀ t ≤ n, ∃ w : ℂ, atTime (sphericalValue g) t z = w ∧ R+1/2 < ‖w‖) ∧
      (atTime (sphericalValue g) n z = (a : Sphere) ∨ atTime (sphericalValue g) n z = (b : Sphere) ∨
        atTime (sphericalValue g) n z = (c : Sphere)) := by
  sorry
end Escaping.Dip
