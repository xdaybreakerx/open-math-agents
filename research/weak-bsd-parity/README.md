# Weak BSD parity checkpoint

This research snapshot contains the Lean work toward the R3.H2 parity input for weak BSD over the rationals. R3.H4, the finiteness of the 2-torsion in Tate–Shafarevich, was merged upstream in [PR #143124](https://github.com/lefttosolve2/open-math-agents/pull/143124).

`BSDPrimarySelmerExponent.lean` identifies the registered parity invariant with the classical 2-primary Selmer corank. `BSDTwistRootNumber.lean` proves the local norm-index sign identity at odd primes with good integral reduction and twists of odd valuation. Its corresponding root-number comparison takes the two local root numbers as hypotheses. The full parity step, the other R3 rank bounds, and weak BSD remain open.

## Squarefree twists

`BSDSquarefreeComparison.matching_progression` constructs a progression of squarefree twist parameters preserving the Fricke sign whenever both models exist. The proof compares Euler coefficients and Fourier expansions. `BSDGoodComparison.even_total_norm` gives even total local norm index for twists split outside odd primes of smooth reduction. The odd-prime calculation now includes small residue fields.

`BSDSquarefreeComparison.witness` reaches the H1 target in [the parity reduction](https://github.com/lefttosolve2/open-math-agents/pull/153447) **conditionally**. It needs five inputs.

* Fricke models for all the curves.
* A squarefree twist in each required progression with central order zero or one.
* Rank agreement and finite 2-primary Sha for curves of those orders.
* Local quadratic forms with nondegenerate polar pairings and the local and global Lagrangian properties in `BSDPrimeComparison.DualityData`.
* Even dimension of the reduced Sha two-torsion, for which the classical Cassels–Tate pairing would suffice.

`BSDParityTarget` reproduces the reduction by @max-otc in PR #153447. `BSDModelParent` and `BSDModelChange` reproduce the pinned Formal Conjectures reductions for weakBSD.R1.H3.R4 and its H2.R2 child with the local parent import renamed. These files retain the upstream source notices.

## Finite two-Selmer comparison

For squarefree positive d split outside good odd primes, `BSDRamifiedSupport` proves that local conditions agree away from d and intersect trivially at primes dividing d. The original local dimensions over those prime divisors sum to an even number. `BSDGlobalDimensions.dimension_formula` relates the finite Selmer dimensions to the kernel and image of localization and the quotient of the relaxed group by the sum of the two Selmer groups. `BSDCrossPairing.finite_parity` gives a sufficient reciprocity and rank criterion. Constructing those maps in general remains open.

When the reduced two-torsion cubic has no root at every prime dividing d, `BSDTwistHalving` proves surjectivity of doubling on the ramified twist and the original local curve. `BSDInertSelmer.comparison` proves that the finite two-Selmer groups are isomorphic without assuming global duality. `BSDInertCorank.corrected` shows equality of the sums of the classical corank and the reduced Sha correction. The two coranks agree modulo two exactly when the corrections do.

`BSDTwistExample.example_dimension` checks equality of the finite two-Selmer dimensions for y² = x³ + 2 and its twist by 73. It does not compute either dimension.

## Rebuilding

Use a Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the Mathlib cache and the imported Formal Conjectures modules built. From that checkout, run:

```sh
lake build FormalConjectures.Millennium.BSD
lake env python3 /path/to/research/weak-bsd-parity/build.py
```

The build script compiles the local import closures of `BSDInertCorank` and `BSDTwistExample` and prints the axiom audits in those sources. Pass module names as arguments to build other parts of the snapshot. The checked reduction dependencies are included under `OMAReductions`. Build outputs go into `.build/`.
