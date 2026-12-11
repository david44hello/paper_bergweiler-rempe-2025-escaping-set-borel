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
     `rate : ℕ → ℝ` tending to +∞, constructs `LocalCoding f U rate` (topological embedding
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

4. **`Escaping.entire_five_set_classification`** (Theorem 1.5 and Proposition 5.1,
   [EntireFiveSets.lean](Escaping/Dynamics/EntireFiveSets.lean))

For a transcendental entire f, take any sufficiently large R and define A(f)
using successive iterates of the maximum modulus starting at R. In every open U
meeting the Julia set J(f), intersect each set with U ∩ J(f). Fast escaping
A(f) and bounded K(f) are Σ⁰₂-complete and neither is Gδ. Escaping I(f) and
slow escaping I(f) ∖ A(f) are Π⁰₃-complete and neither is Σ⁰₃. Bungee BU(f)
is Σ⁰₃-complete and is outside Π⁰₃. Completeness uses continuous reductions
from second-countable zero-dimensional spaces. The two Σ⁰₂ sets also have
closed Cantor embeddings.

On J(f) all five sets are dense. The bungee set is residual and the other
four are meagre. The closed embeddings for A(f) and K(f) pull back the
respective set to the eventually false binary sequences.

5. **`Escaping.entire_wadge_embedding`** (Theorem 1.4,
   [EntireWadge.lean](Escaping/Dynamics/EntireWadge.lean))

For a transcendental entire f and a real sequence rate tending to +∞, define
A_rate(f) by the condition that some integer L ≥ 0 satisfies
|f^(n+L)(z)| ≥ rate(n) for every integer n ≥ 0. For each open U meeting J(f),
one topological embedding of Baire space into U ∩ J(f) avoids both K(f) and
A_rate(f). The preimages of I(f) and I(f) ∖ A_rate(f) are both C₃, the set
of natural-number sequences tending to infinity. The preimage of BU(f) is
the complement of C₃. Taking rate(n) to be the nth iterate of the maximum
modulus at a sufficiently large R gives the classical set A(f).

For this same rate, the local escaping and rate-dependent slow sets are
outside Σ⁰₃. The local bungee set is outside Π⁰₃. The embedding may depend
on the chosen rate.

6. **`Escaping.Dip.meromorphic_three_target_dip`** (Lemma 3.1,
   [DipUniversal.lean](Escaping/Analysis/DipUniversal.lean))

For a transcendental meromorphic f, let R > 0. Take three pairwise distinct
finite targets a, b, c, each of modulus strictly greater than R + 1. Let q
belong to J(f) and W be a neighborhood of q. For every integer n ≥ 0, including
zero, f^n(q) must be finite and have modulus at least both exp(2^(n+1)) and
2 max(|a|, |b|, |c|) + 4. Then some z in W hits a target at a time N ≥ 0.
All iterates of z from time zero through N are finite with modulus strictly
greater than R + 1/2.

The printed lemma also restricts the subsequent target orbits. The compared
statement needs the target size test only at the targets themselves. The
two-target entire version is a separate library result.

7. **`Escaping.explicit_punctured_metric`** (**Proposition A.2**, `prop:explicit-metric`, lines
   `1069–1095`, proved in `Escaping/Analysis/MetricStatement.lean`):
   - On the plane punctured at 0 and 1, σ equals sigmaMid for |z| ≤ 2 and max(sigmaMid, sigmaInfty) for |z| > 2.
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

Run the [verification commands](README.md#how-to-verify) from the Lean directory.
The proof files, comparison inputs, scripts and dependencies are unchanged
from the clean build at `a3940116` on Lean 4.35.0. The claim map retains the
same 29 declarations in the same 15 mapped rows. The axiom audit permits only
`propext`, `Classical.choice` and `Quot.sound`. The eight targets passed the
standard, external NanoDa 0.4.32 and paranoid comparisons. Changing the constant
100 in `sigmaInfty` to 99 produced the expected rejection.

The library replay covered 92 modules plus an empty parent. It exported all
631 requested safe names with 52,260 records and SHA-256
`eb9d19e39e8e4eb42996c989ad478dab3aecf0d5a36a03ec722fcf3c70ae9ad4`.
All seven checker runs passed on that export. Lean ran in default and paranoid
modes (`leanchecker --from-export` and `leanchecker-paranoid --from-export`).
`lean4lean --import` counted 52,257 declarations, and `con-leche --verified`
and `con-ron --verified` each counted 52,260. Bundled NanoDa and standalone
NanoDa 0.4.32 each checked 54,331. They are two runs of one implementation.
