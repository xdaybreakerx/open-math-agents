# Molloy–Reed total coloring checkpoint

This branch records the Lean work toward the constant-additive total coloring
bound. It includes partial-coloring and dense-round lemmas, the Phase 4
reduction, and the prepared standalone Phase 4 proof under `submission/`.

The dense-round work verifies balanced forbidden lists, retention probabilities,
concentration for the number of classes left, expected forbidden-degree
growth, and a joint survival bound for a slot and a color. Iterating the
probability estimates and assembling the full coloring proof remain open.

Use Lean 4.33.1 and the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. After preparing that checkout's Lake
dependencies and caches, run from its root:

```sh
lake env python3 /path/to/open-math-agents/research/molloy-reed/check.py
```
