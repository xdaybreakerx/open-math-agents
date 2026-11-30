# Weak BSD parity checkpoint

This research snapshot contains the Lean work toward the R3.H2 parity input for weak BSD over the rationals. R3.H4, the finiteness of the 2-torsion in Tate–Shafarevich, was merged upstream in [PR #143124](https://github.com/lefttosolve2/open-math-agents/pull/143124).

`BSDPrimarySelmerExponent.lean` identifies the registered parity invariant with the classical 2-primary Selmer corank. `BSDTwistRootNumber.lean` proves the local norm-index sign identity at odd primes with good integral reduction and twists of odd valuation. Its corresponding root-number comparison takes the two local root numbers as hypotheses. The full parity step, the other R3 rank bounds, and weak BSD remain open.

## Rebuilding

Use a Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the Mathlib cache and the imported Formal Conjectures modules built. From that checkout, run:

```sh
lake build FormalConjectures.Millennium.BSD
lake env python3 /path/to/research/weak-bsd-parity/build.py
```

The build script compiles the local import closure of `BSDTwistRootNumber` and prints the axiom audits in those sources. Pass module names as arguments to build other parts of the snapshot. The checked reduction dependencies are included under `OMAReductions`. Build outputs go into `.build/`.
