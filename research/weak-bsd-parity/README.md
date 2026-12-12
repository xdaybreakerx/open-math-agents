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

At every prime on the ramified support, `BSDRamifiedTwist.quotientEquiv` identifies twist points modulo doubling with the two-torsion on the original special fibre. `BSDLocalDimensions.product_dimension` gives equal dimensions of the two products of local conditions. `BSDSelmerBounds.distance` bounds the difference between the two corrected coranks by this common dimension, with no global duality hypothesis.

`BSDLocalSplitting.dual_exists` constructs an abstract identification of one product with the dual of the other. `BSDLocalSplitting.reciprocity` proves the required global rank and reciprocity statement if that identification satisfies two arithmetic properties. Every relaxed class must split into two components that pair to zero. Every twisted tuple annihilating all original components must lift to a global class with zero original component. The abstract dimension calculation alone gives neither property.

## Local splitting and forms

`BSDOrbitDimension.upper` bounds the order of local H¹ with two-torsion coefficients by the square of the order of the local rational two-torsion, at any odd prime. The proof adds one quadratic character to the cocycle, then records one character on each stabilizer of a nonzero geometric point of order two, using one representative per Galois orbit. Each stabilizer allows at most four characters. The extra character has four choices. Counting the orbits gives the bound.

At the ramified primes of the allowed twists, `BSDLocalComplement.compl` combines that bound with the disjointness and dimensions of the two Kummer images. This proves that every local class splits uniquely into the two components. `BSDLocalComplement.projections` constructs the resulting maps on the relaxed group. `BSDLocalForms.local_forms` proves that nondegenerate quadratic forms exist locally with both images Lagrangian. The global cancellation and lifting conditions remain to be established for a compatible choice of forms.

## A global calculation for split cubic models

For y² = (x−a)(x−b)(x−c) with distinct rational roots, put A = (a−b)(a−c) and B = (b−a)(b−c). For descent coordinates u and v the sign at each place is the Hilbert symbol (uA, vB). `BSDSplitRestriction.on_image` and `BSDSplitTwistConic.on_twist` show that this symbol is trivial on both Kummer images by producing a solution of the conic X² = uA + vB Y².

`BSDSplitGlobal.coordinates` constructs rational representatives of the two square classes for every relaxed Selmer class and proves that the product of these signs over the relaxed places is one. It uses Hilbert reciprocity and compatibility of the descent coordinates with restriction. This result assumes a split cubic model.

For the positive squarefree twists allowed above, `BSDSplitIsotropic.forms` proves that these signs give nondegenerate quadratic forms at the ramified primes. Both local Kummer images are Lagrangian, and the sum of the forms vanishes on every relaxed global class. Thus `BSDSplitIsotropic.upper` bounds the dimension of the localization image by half the local dimension. `BSDSplitIsotropic.duality_of_lower` gives the required duality data conditional on the reverse inequality.

## Counting global classes

`BSDSplitDescent.equiv` identifies H¹ with two square classes over any field of characteristic zero for a split model. `BSDSplitAllPlaces.local_form` extends the local conic calculation to all completions, including 2 and the real place.

Choose a finite set T containing infinity, 2, the twist support, and all primes where the roots fail to be integral and distinct modulo the prime. `BSDSupportedUnits.distinguish` recovers the choice of signs and prime factors of supported products from their local square classes. Using two such products gives 2|T| independent choices of bits. This suffices for half the local dimension by `BSDSplitDimension.dimension_sum`. The argument requires the classes to satisfy the original conditions off T. `BSDLocalizationProjection.orthogonal_projection` then removes the extra places, assuming the local Kummer images there are Lagrangian.

`BSDOutsideSupport.finite_parity` establishes parity of the two finite Selmer dimensions for the allowed twists conditional on a purely local bound. The original Kummer image must have dimension at least one over the reals, three at 2, and two at all odd primes. `BSDCoordinateValuation.kernel` proves that with this bound the outside conditions are precisely even valuation in both coordinates. `BSDSplitReal.large` proves the real bound. At a finite place, `BSDNearCompact.finite_index` proves that points sufficiently near infinity form a subgroup of finite index. This subgroup has no nonzero two-torsion. At 2 one can choose it so doubling fails to be onto, by the duplication formula and the existence of arbitrarily large abscissas. Counting the index of doubling gives the required dimensions in `BSDSplitPadic.all`, with no restriction on reduction at these places.

`BSDSplitParity.finite_parity` proves that the finite 2-Selmer dimensions have the same parity for the split models and allowed twists above. `BSDSplitParity.parity_iff` proves that equality of classical Selmer corank parity is equivalent to equality of the reduced Sha corrections modulo two. `BSDSplitReciprocity.comparison` supplies the maps required by the original arithmetic input. The reduced Sha equality and the general nonsplit case remain open.

## Central values and derivatives

Given a matching Fricke model of level at most 26, `BSDSmallLevel.order` proves that the central order is zero or one. The proof folds the Mellin integral at the symmetry point, expands the two resulting integrals in Fourier coefficients, and bounds the tail using the estimate |aₙ| ≤ n². The first term dominates at these levels. The series tests and truncation bounds also apply at larger levels.

`BSDRemainingInput.weakBSD` proves the original rational weak BSD statement **conditionally**. The first five inputs below suffice for the parity witness in `BSDRemainingInput.parity`.

1. Matching Fricke models for all rational elliptic curves.
2. For each model and nonzero modulus, a positive squarefree twist satisfying the prescribed local square conditions with nonzero ordinary or logarithmic moment.
3. Rank agreement and finite 2-primary Sha at central orders zero and one.
4. For nonsplit models and allowed twists outside the inert family, the reciprocity statement in `BSDCrossPairing`.
5. Equal parity of the reduced Sha corrections for all allowed twists.
6. At levels above 26 where both series tests fail and the order a is at least two, rank at least a and classical 2-primary Selmer corank at most a + 1.

[Dokchitser–Dokchitser, §4.6, Theorem 4.19](https://arxiv.org/pdf/math/0610290#page=26) provides context for the parity goal. The paper cites Monsky for the case p = 2. The theorem and the required twist nonvanishing result are not formalized here.

## Rebuilding

Use a Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the Mathlib cache and the imported Formal Conjectures modules built. From that checkout, run:

```sh
lake build FormalConjectures.Millennium.BSD
lake env python3 /path/to/research/weak-bsd-parity/build.py
```

The build script compiles the local import closures of `BSDRemainingInput` and `BSDTwistExample` and prints the axiom audits in those sources. Pass module names as arguments to build other parts of the snapshot. The checked reduction dependencies are included under `OMAReductions`. Build outputs go into `.build/`.
