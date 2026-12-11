# The Borel complexity of escaping sets

For every transcendental meromorphic function, the escaping set is Π⁰₃
and lies outside Σ⁰₃. The bungee set is Σ⁰₃ and lies outside Π⁰₃. This
answers Bergweiler and Rempe's Question 7.1 in the negative.

## The five sets for entire functions

For a transcendental entire f, take any sufficiently large R and define A(f)
using successive iterates of the maximum modulus starting at R. In every open U
meeting the Julia set J(f), intersect each set with U ∩ J(f). Fast escaping
A(f) and bounded K(f) are Σ⁰₂-complete and neither is Gδ. Escaping I(f) and
slow escaping I(f) ∖ A(f) are Π⁰₃-complete and neither is Σ⁰₃. Bungee BU(f)
is Σ⁰₃-complete and is outside Π⁰₃. Completeness uses continuous reductions
from second-countable zero-dimensional spaces. The two Σ⁰₂ sets also have
closed Cantor embeddings.

## The simultaneous embedding

For a transcendental entire f and a real sequence rate tending to +∞, define
A_rate(f) by the condition that some integer L ≥ 0 satisfies
|f^(n+L)(z)| ≥ rate(n) for every integer n ≥ 0. For each open U meeting J(f),
one topological embedding of Baire space into U ∩ J(f) avoids both K(f) and
A_rate(f). The preimages of I(f) and I(f) ∖ A_rate(f) are both C₃, the set
of natural-number sequences tending to infinity. The preimage of BU(f) is
the complement of C₃. Taking rate(n) to be the nth iterate of the maximum
modulus at a sufficiently large R gives the classical set A(f).

## The meromorphic dip lemma

For a transcendental meromorphic f, let R > 0. Take three pairwise distinct
finite targets a, b, c, each of modulus strictly greater than R + 1. Let q
belong to J(f) and W be a neighborhood of q. For every integer n ≥ 0, including
zero, f^n(q) must be finite and have modulus at least both exp(2^(n+1)) and
2 max(|a|, |b|, |c|) + 4. Then some z in W hits a target at a time N ≥ 0.
All iterates of z from time zero through N are finite with modulus strictly
greater than R + 1/2.

## The metric in the proof

On the plane punctured at 0 and 1, σ equals sigmaMid for |z| ≤ 2 and
max(sigmaMid, sigmaInfty) for |z| > 2.
It is continuous and positive, with smooth supporting submetrics.

## How to verify

The [guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv) describe all eight
compared statements. The proof library relies on Mathlib and the three standard
Lean axioms. The eight deliberate placeholders belong to the statement file.

Install [Lean with elan](https://lean-lang.org/install/) and use the pinned
Lean and Mathlib 4.35.0 dependencies. In `lean/`, run

```sh
bash scripts/check.sh
lake comparator --config=comparator.json
```

The first command builds the library and checks [AUDIT.md](AUDIT.md).
It ends with `PASS Build, source scan and mapped declaration audit.`
The second compares the eight statements with their proofs and prints
`Your solution is okay!` on success.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
