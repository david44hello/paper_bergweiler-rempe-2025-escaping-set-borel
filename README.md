# Unconditional Negative Answer to Bergweiler and Rempe's (2025) Borel Complexity Problem — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.01 (December 7, 2026)  
**Paper:** *Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a Negative Answer* (26 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24920877 (v1.01: https://doi.org/10.5281/zenodo.24920878)  
**Hexagon:** https://hexagonmath.org/2612.00665

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of **Theorem 1.1** (unconditional negative answer to Bergweiler–Rempe Question 7.1 for every transcendental meromorphic function), **Corollary 1.2** (dense forward-orbit evasion), **Theorem 1.4** (constructive determinacy-free simultaneous Wadge completeness for both transcendental meromorphic and entire functions), **Theorem 1.5 & Proposition 5.1** (complete 5-set Borel-hierarchy and Baire-category classification on `J(f)` for every transcendental entire function using maximum-modulus iterates), **Lemma 3.1** (Universal Meromorphic Dip Lemma), **Proposition A.2** (explicit global ultrahyperbolic metric on `ℂ \ {0, 1}` with constant `100`), and **Corollary A.3** (explicit quantitative Schottky–Ahlfors distance inequality), built across `92` modules under `lean/Escaping/` (`93` library modules including root `lean/Escaping.lean`, `94` zero-sorry proof modules with `lean/RegistrySolution.lean`):

- **Eight standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 250 lines, pure Mathlib, zero external hypotheses, 8 deliberate statement-side `sorry` placeholders):**
  1. **`Escaping.Orbit.meromorphic_classification`** (**Theorem 1.1 & Theorem 1.4 local coding**): for every transcendental meromorphic function `f : ℂ → ℂ̂`, `I(f) ∈ Π⁰₃ \ Σ⁰₃`, `BU(f) ∈ Σ⁰₃ \ Π⁰₃`, and every open Julia patch admits `LocalCoding` avoiding any divergent rate.
  2. **`Escaping.meromorphic_local_wadge_complete`** (**Theorem 1.4**): constructive determinacy-free local `Π⁰₃`-completeness of `U ∩ J(f) ∩ I(f)` and `Σ⁰₃`-completeness of `U ∩ J(f) ∩ BU(f)` across all second-countable zero-dimensional spaces.
  3. **`Escaping.Orbit.meromorphic_forward_orbit_evasion`** (**Corollary 1.2**): every open Julia patch contains an escaping Julia point whose entire forward orbit avoids any prescribed `Σ⁰₃` subset of `I(f)`.
  4. **`Escaping.entire_five_set_classification`** (**Theorem 1.5 & Proposition 5.1**): complete 5-set global/local Wadge classification, local closed Cantor Hurewicz embeddings, and Baire category on `J(f)` for every transcendental entire function `f` with actual maximum-modulus iterates `M^n(R, f)` (proving density of `K(f) ∩ J(f)` from scratch without Baker's 1968 theorem).
  5. **`Escaping.entire_wadge_embedding`** (**Theorem 1.4 entire refinement**): simultaneous Baire-space embedding into `(U ∩ J(f)) \ (K(f) ∪ A(f))` separating `I(f)`, `I(f) \ A(f)`, and `BU(f)` for any divergent rate.
  6. **`Escaping.Dip.meromorphic_three_target_dip`** (**Lemma 3.1**): Universal Meromorphic Dip Lemma (3 targets, prepole-guarded).
  7. **`Escaping.explicit_punctured_metric`** (**Proposition A.2**): explicit continuous global ultrahyperbolic metric `σ = max(σ_mid, σ_∞)` on `ℂ \ {0, 1}` with constant `100` and `C^∞` supporting submetrics.
  8. **`Escaping.schottky_distance`** (**Corollary A.3**): explicit quantitative Schottky–Ahlfors distance inequality `1 - |ζ| ≤ 2(log A + 100)/(log |g(0)| + 100)`.

- **Unconditional companion library (`lean/Escaping/`, 92 modules + root `Escaping.lean`):**
  - Also proves unconditionally **Lemma 2.1** (`Orbits.lean`), **Propositions 2.2–2.4 & Corollary 2.5** (`FatouTargets.lean`, `TargetsMero.lean`, `PoleChasing.lean`, `TargetsMeroThree.lean`, `MeroJuliaEssential.lean`), the 2-target entire dip lemma (`DipEntire.lean`), **Proposition A.1** (`Ahlfors.lean`), **Lemma A.5** (`GrowthCircles.lean`), and **Lemmas B.1–B.2** (`Complete.lean`, `HurewiczComplete.lean`).

All `92` modules under `lean/Escaping/`, root `lean/Escaping.lean`, and `lean/RegistrySolution.lean` (`94` zero-sorry proof modules total) build with **zero `sorry`, zero custom Lean axioms, zero external hypotheses, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing eight deliberate `sorry` placeholders.

**Not formalized in Lean:** **Corollary 1.3** (van Engelen 1986 universal homeomorphism of zero-dimensional `J(f) \ I(f)`), **Theorem 1.6** (transcendental holomorphic self-maps of `ℂ*`), and the classical Fatou-component sharpness examples column of Table 1 are NOT formalized in Lean.

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Escaping/`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, claim maps (`CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`), audit files (`AUDIT.md`, `AUDIT_NOTES.md`), proof guide (`WHAT_TO_READ.md`), and verification scripts (`scripts/`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
