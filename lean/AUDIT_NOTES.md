# Audit Notes (Paper v1.01)

## Frozen Manuscript Reference

All theorem numbers, labels, and line ranges in `CLAIM_MAP.tsv` refer to the frozen `v1.01`
LaTeX source of *Bergweiler and Rempe's (2025) Borel Complexity Problem for Escaping Sets Has a
Negative Answer* (Dave Goel, December 7, 2026; Zenodo `10.5281/zenodo.24920878`, Concept DOI
`10.5281/zenodo.24920877`, Hexagon `2612.00665`):

| File | MD5 |
| --- | --- |
| `bergweiler_rempe_q71_v1.01.tex` | `59551a1f2370a4428d5dd00770099f0c` |
| `bergweiler_rempe_q71_v1.01_47d09217.pdf` | `47d09217c30229b63fa3a2b27e323fc0` |

## Distinctions used in the comparison

For a transcendental entire f, take any sufficiently large R and define A(f)
using successive iterates of the maximum modulus starting at R. In every open U
meeting the Julia set J(f), intersect each set with U ∩ J(f). Fast escaping
A(f) and bounded K(f) are Σ⁰₂-complete and neither is Gδ. Escaping I(f) and
slow escaping I(f) ∖ A(f) are Π⁰₃-complete and neither is Σ⁰₃. Bungee BU(f)
is Σ⁰₃-complete and is outside Π⁰₃. Completeness uses continuous reductions
from second-countable zero-dimensional spaces. The two Σ⁰₂ sets also have
closed Cantor embeddings.

For a transcendental entire f and a real sequence rate tending to +∞, define
A_rate(f) by the condition that some integer L ≥ 0 satisfies
|f^(n+L)(z)| ≥ rate(n) for every integer n ≥ 0. For each open U meeting J(f),
one topological embedding of Baire space into U ∩ J(f) avoids both K(f) and
A_rate(f). The preimages of I(f) and I(f) ∖ A_rate(f) are both C₃, the set
of natural-number sequences tending to infinity. The preimage of BU(f) is
the complement of C₃. Taking rate(n) to be the nth iterate of the maximum
modulus at a sufficiently large R gives the classical set A(f).

For a transcendental meromorphic f, let R > 0. Take three pairwise distinct
finite targets a, b, c, each of modulus strictly greater than R + 1. Let q
belong to J(f) and W be a neighborhood of q. For every integer n ≥ 0, including
zero, f^n(q) must be finite and have modulus at least both exp(2^(n+1)) and
2 max(|a|, |b|, |c|) + 4. Then some z in W hits a target at a time N ≥ 0.
All iterates of z from time zero through N are finite with modulus strictly
greater than R + 1/2.

On the plane punctured at 0 and 1, σ equals sigmaMid for |z| ≤ 2 and
max(sigmaMid, sigmaInfty) for |z| > 2.

## External Inputs & Scope Caveats

1. **100% Unconditional Formalization (ZERO external hypotheses, ZERO custom postulates):**
   All eight standalone Palomar Comparator targets in `lean/RegistryChallenge.lean` and all `92`
   companion library modules under `lean/Escaping/` (`93` library modules including root
   `lean/Escaping.lean`, `94` zero-sorry proof modules with `lean/RegistrySolution.lean`) are
   **100% unconditional**, depending strictly on Mathlib and Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`). In particular, `Escaping.Entire.dense_bounded_on_julia`
   (`Escaping/Dynamics/BoundedJuliaEntire.lean`) proves density of `K(f) ∩ J(f)` from scratch
   without invoking Baker's 1968 theorem as an external postulate.
2. **Concrete Representation in `RegistryChallenge.lean` (250 lines):**
   - A transcendental meromorphic function on `ℂ` is given by `g : ℂ → ℂ` with
     `MeromorphicOn g univ` whose canonical Riemann-sphere evaluation `sphericalValue g : ℂ → OnePoint ℂ`
     satisfies `EssentialAtInfinity (sphericalValue g)` (i.e., `z ↦ (f z⁻¹).elim 0 id` is not
     meromorphic at `0`). Orbits iterate `step f := OnePoint.rec ∞ f`, so prepoles are absorbed at
     `∞`, `live f := {z | ∀ n, atTime f n z ≠ ∞}`, and the Fatou set `fatou f` is the union of all
     open subsets of `live f` on which the iterates form a spherically normal family in
     `C(U, OnePoint ℂ)`.
   - A transcendental entire function is given by `f : ℂ → ℂ` with `Differentiable ℂ f` and
     `¬ ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z`, with maximum modulus `circleMaximum f r := sSup ((fun z ↦ ‖f z‖) '' sphere 0 r)`
     and classical fast escaping rate `fun n => (circleMaximum f)^[n] R` for all sufficiently large `R`.
   - Descriptive-set-theoretic classes `Sigma₂`, `Pi₃`, `Sigma₃` and continuous reducibility
     `Reduces` are stated directly over arbitrary `[TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]`
     in any universe `u` (strictly more general than zero-dimensional Polish spaces).
3. **Partial paper scope:**
   **Corollary 1.3** (van Engelen 1986 universal homeomorphism of zero-dimensional `J(f) \ I(f)`),
   **Theorem 1.6** (transcendental holomorphic self-maps of `ℂ*`), and the classical
   Fatou-component sharpness examples column of Table 1 are NOT formalized in Lean and are recorded
   honestly in `CLAIM_MAP.tsv`.
4. **Kernel & Comparator hygiene:**
   - Zero `sorry`, `admit`, `native_decide`, custom Lean postulates, or bare `import Mathlib` in
     `Escaping/` or `RegistrySolution.lean`.
   - `RegistryChallenge.lean` contains strictly the `8` deliberate statement-side `sorry`
     placeholders (`250` lines, lines `162, 170, 184, 205, 218, 226, 234, 249`).
   - `AUDIT.md` is generated directly by `python3 scripts/audit.py --markdown > AUDIT.md`.
