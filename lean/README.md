# Lean 4 Formalization (`Escaping`)

Lean 4.35.0 (`Mathlib v4.35.0`) formalization for *"Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a Negative Answer"* (Dave Goel, v1.01, 26 pp.; Zenodo Concept DOI `10.5281/zenodo.24920877`, v1.01 DOI `10.5281/zenodo.24920878`, Hexagon `2612.00665`).

## Scope

- **Eight standalone unconditional Palomar Comparator targets** (`RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`, 250-line pure Mathlib challenge, zero external hypotheses, zero custom postulates):
  1. `Escaping.Orbit.meromorphic_classification` — **Theorem 1.1 & Theorem 1.4 local coding** (unconditional negative answer to Bergweiler–Rempe Question 7.1 for every transcendental meromorphic function).
  2. `Escaping.meromorphic_local_wadge_complete` — **Theorem 1.4** (constructive determinacy-free local `Π⁰₃`/`Σ⁰₃` Wadge completeness in every Julia patch).
  3. `Escaping.Orbit.meromorphic_forward_orbit_evasion` — **Corollary 1.2** (dense forward-orbit evasion of any `Σ⁰₃` subset of `I(f)`).
  4. `Escaping.entire_five_set_classification` — **Theorem 1.5 & Proposition 5.1** (complete 5-set Borel-hierarchy and Baire-category classification on `J(f)` for every transcendental entire function with actual maximum-modulus iterates).
  5. `Escaping.entire_wadge_embedding` — **Theorem 1.4 (entire refinement)** (simultaneous Baire-space embedding separating `I(f)`, `I(f) \ A(f)`, and `BU(f)` for any divergent rate).
  6. `Escaping.Dip.meromorphic_three_target_dip` — **Lemma 3.1** (Universal Meromorphic Dip Lemma, 3 targets, prepole-guarded).
  7. `Escaping.explicit_punctured_metric` — **Proposition A.2** (explicit global ultrahyperbolic metric `σ` on `ℂ \ {0, 1}` with constant `100`).
  8. `Escaping.schottky_distance` — **Corollary A.3** (explicit quantitative Schottky–Ahlfors distance inequality with constant `100`).
- **Companion proof library (`92` modules under `Escaping/`, `93` library modules including root `Escaping.lean`, `94` zero-sorry proof modules with `RegistrySolution.lean`, 100% unconditional on `[propext, Classical.choice, Quot.sound]`):**
  - Covers Lemma 2.1, Propositions 2.2–2.4, Corollary 2.5, Lemma 3.1 (3-target meromorphic + 2-target entire), Proposition A.1, Proposition A.2, Corollary A.3, Lemma A.5, and Lemmas B.1–B.2.
- **Not formalized in Lean:** Corollary 1.3 (van Engelen 1986 homeomorphism), Theorem 1.6 (punctured-plane `ℂ*` self-maps), and the Fatou-component sharpness examples column of Table 1.

## How to Verify

From `lean/`:

```bash
bash scripts/check.sh          # builds library + solution, runs hygiene & CLAIM_MAP axiom audit
lake env lean PrintAxioms.lean # prints types & standard-only axiom reports for all 8 targets
bash scripts/kernel_replay.sh  # replays all olean modules & export checkers
```

See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [PROOF_STEPS.tsv](PROOF_STEPS.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for full details.
