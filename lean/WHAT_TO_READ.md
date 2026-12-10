# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.01`
manuscript (*Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a
Negative Answer*, Dave Goel, December 7, 2026, 26 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All eight declarations in `comparator.json` are **100% unconditional** and depend strictly on
Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Escaping.Orbit.meromorphic_classification`** (**Theorem 1.1 & Theorem 1.4 local coding**,
   `thm:main-no-gds`, lines `367–374`, proved in `Escaping/Dynamics/MeromorphicClassification.lean`):
   - For every transcendental meromorphic function `g` (`MeromorphicOn g univ` with
     `EssentialAtInfinity (sphericalValue g)`), proves `Pi₃ (escaping f)`, `¬ Sigma₃ (escaping f)`,
     `Sigma₃ (bungee f)`, `¬ Pi₃ (bungee f)`, and for every open `U` meeting `julia f` and every
     divergent `rate : ℕ → ℝ`, constructs `LocalCoding f U rate` (topological embedding
     `Φ : BaireSeq → ℂ` into `(U ∩ julia f ∩ live f) \ bounded f` avoiding `rate`, with
     `Φ ⁻¹' escaping f = C₃`, `Φ ⁻¹' bungee f = C₃ᶜ`, `¬ Sigma₃ (U ∩ julia f ∩ escaping f)`, and
     `¬ Pi₃ (U ∩ julia f ∩ bungee f)`).

2. **`Escaping.meromorphic_local_wadge_complete`** (**Theorem 1.4 constructive local Wadge
   completeness**, `thm:wadge`, lines `394–411`, proved in `Escaping/Dynamics/LocalHierarchy.lean`):
   - Proves determinacy-free local `Π⁰₃`-completeness of `U ∩ julia f ∩ escaping f` and
     `Σ⁰₃`-completeness of `U ∩ julia f ∩ bungee f` via continuous reductions from every
     second-countable zero-dimensional space `X : Type u`.

3. **`Escaping.Orbit.meromorphic_forward_orbit_evasion`** (**Corollary 1.2 dense forward-orbit
   evasion**, `cor:evasion`, lines `378–381`, proved in
   `Escaping/Dynamics/MeromorphicClassification.lean`):
   - For every open `U` meeting `julia f` and every `Σ⁰₃` subset `B ⊆ escaping f`, produces
     `z ∈ U ∩ julia f ∩ escaping f` whose entire forward orbit avoids `B`.

4. **`Escaping.entire_five_set_classification`** (**Theorem 1.5 & Proposition 5.1 complete 5-set
   classification**, `thm:classification`, lines `417–442`, `prop:sigma02`, lines `975–983`, proved
   in `Escaping/Dynamics/EntireFiveSets.lean`):
   - For every transcendental entire function `f` and all sufficiently large `R` with
     `rate n = (circleMaximum f)^[n] R`, proves exact global/local Wadge classes, local closed
     Cantor Hurewicz embeddings, local non-completeness in every Julia patch `U`, and exact Baire
     category on `J(f)` for all five canonical orbit sets (`fast`, `bounded`, `escaping`, `slow`,
     `bungee`) — including a from-scratch proof of `dense_bounded_on_julia` avoiding Baker's 1968
     theorem.

5. **`Escaping.entire_wadge_embedding`** (**Theorem 1.4 entire refinement**, `thm:wadge`, lines
   `394–411`, proved in `Escaping/Dynamics/EntireWadge.lean`):
   - For every transcendental entire function `f`, any divergent `rate : ℕ → ℝ`, and any open `U`
     meeting `J(f)`, produces a single topological embedding `Φ : BaireSeq → ℂ` into
     `(U ∩ J(f)) \ (bounded f ∪ fast f rate)` simultaneously pulling back `escaping f` and
     `slow f rate` to `C₃` and `bungee f` to `C₃ᶜ`.

6. **`Escaping.Dip.meromorphic_three_target_dip`** (**Lemma 3.1 Universal Meromorphic Dip Lemma**,
   `lem:dip`, lines `630–642`, proved in `Escaping/Analysis/DipUniversal.lean`):
   - Proves the prepole-guarded 3-target dip lemma for any transcendental meromorphic function `g`
     and super-exponentially escaping Julia point `q`.

7. **`Escaping.explicit_punctured_metric`** (**Proposition A.2**, `prop:explicit-metric`, lines
   `1069–1095`, proved in `Escaping/Analysis/MetricStatement.lean`):
   - Verifies continuity, strict positivity, the lower bound `1 / (‖z‖ * (Real.log ‖z‖ + 100))`
     for `‖z‖ ≥ 2`, and `C^∞` supporting submetrics satisfying `τ w ^ 2 ≤ Δ (Real.log ∘ τ) w`
     everywhere on `ℂ \ {0, 1}`.

8. **`Escaping.schottky_distance`** (**Corollary A.3**, `cor:schottky-ahlfors`, lines `1183–1195`,
   proved in `Escaping/Analysis/Schottky.lean`):
   - Proves both explicit inequalities of the quantitative Schottky–Ahlfors distance estimate with
     constant `100` for holomorphic maps `g : D → ℂ \ {0, 1}`.

## 2. Companion Library Modules (`Escaping/`)

All `92` modules under `Escaping/` (`93` library modules including root `Escaping.lean`; `94`
zero-sorry proof modules with `RegistrySolution.lean`) are **100% unconditional** and compile with
zero `sorry` on `[propext, Classical.choice, Quot.sound]`:

- **`Escaping/Analysis/*` (30 modules):** Ahlfors Schwarz–Pick (`Ahlfors.lean`), explicit global
  ultrahyperbolic metric on `ℂ \ {0, 1}` (`Metric*.lean`), Schottky–Ahlfors distance inequality
  (`Schottky*.lean`), Montel normality and Great Picard (`Montel*.lean`, `DipPicard*.lean`),
  Hadamard three-circles and super-polynomial growth (`Growth*.lean`), and the Universal Meromorphic
  & 2-target Entire Dip Lemmas (`Dip*.lean`).
- **`Escaping/DST/*` (8 modules):** Constructive `Π⁰₃`-completeness of `C₃`, `Σ⁰₂`-completeness of
  `C₂`, and the local closed Cantor Hurewicz embedding (`Complete.lean`, `HurewiczComplete.lean`).
- **`Escaping/Dynamics/*` (53 modules) & `Escaping/Defs.lean`:** Prepole closedness and Borel upper
  bounds (`Orbits.lean`), finite-pole Poisson–Harnack targets (`Fatou*.lean`, `Targets*.lean`),
  infinite-pole pole-chasing targets (`PoleChasing*.lean`), unified target triples and skeleton
  density (`TargetsMeroThree.lean`, `MeroJulia*.lean`), meromorphic classification and evasion
  (`MeromorphicClassification.lean`, `LocalHierarchy.lean`), and the complete 5-set transcendental
  entire classification (`Entire*.lean`, `BoundedJulia*.lean`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- **Corollary 1.3** (van Engelen 1986 universal homeomorphism of zero-dimensional `J(f) \ I(f)`);
- **Theorem 1.6** (transcendental holomorphic self-maps of `ℂ*`);
- The classical Fatou-component sharpness examples column of Table 1.

## 4. Verification

The release was verified cold on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) at
commit `a39401165c501c0814e704c24eb04f085878e3dd` (tree `dc0b92e25370385bc9686b2e5c4ff3e54ed6a10e`;
all 96 `.lean` files, comparator inputs, claim maps, scripts, and build manifests carry over
byte-identically to the final commit):

1. `bash scripts/check.sh` — **PASS** (`FROZEN_STATEMENTS_SHA256SUMS` 3/3 OK; source hygiene scan
   clean; `3,710` build jobs, `0` errors and `0` warnings across all `92` modules under
   `Escaping/`, root `Escaping.lean`, and `RegistrySolution.lean` = `94` zero-sorry proof modules
   total; `29` distinct mapped declarations across `15` mapped rows, `2` unmapped; `AUDIT.md`
   matches; clean `git status`).
2. `lake env lean PrintAxioms.lean` & full-library axiom scan — **PASS**: all `8/8` unified
   Comparator targets and all `270/270` public theorems depend strictly on
   `[propext, Classical.choice, Quot.sound]`.
3. `bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32` — **PASS (7/7 kernels)**:
   - `leanchecker` olean replay: `92` modules under `Escaping/` + `1` declaration-free root parent
     (`Escaping.lean`) = `93` inventoried (`1,147 s`, peak RSS `3.2 GB`).
   - `leanexport`: `631/631` safe names covered (`missing=0`), `52,260` declaration records
     (`374,553,546` bytes, SHA-256 `eb9d19e39e8e4eb42996c989ad478dab3aecf0d5a36a03ec722fcf3c70ae9ad4`).
   - Accepted by all 6 export checkers (`leanchecker --from-export`,
     `leanchecker-paranoid --from-export`, `lean4lean --import` `52,257` decls, bundled `nanoda`
     `54,331` decls, `con-leche --verified` `52,260` decls, `con-ron --verified` `52,260` decls)
     plus standalone `nanoda 0.4.32` (`54,331` declarations, `0` errors).
4. Sandboxed `lake comparator --config=comparator.json` — **PASS (4/4 runs, all 8 targets)**:
   standard mode (`Lean default`), external `nanoda 0.4.32` mode, `--paranoid` mode (all 6 kernels:
   `Lean paranoid`, `lean4lean` `52,100` decls, `nanoda`, `con-leche --verified` `52,103` decls,
   `con-ron --verified` `52,103` decls, `Lean default`), plus a mutated-definition negative control
   (mutating `sigmaInfty` constant `+ 100` to `+ 99`) rejected cleanly (`exit 1`).
