# Molloy–Reed handoff for R2.H2.R1.H1

## Phase 1

For sufficiently large regular degree `d` and admissible palette parameters, `exists_uniform_repeatedColors` supplies a proper partial coloring with bounded incoming rejects and at least `⌊d/K⌋` distinct repeated true colors in every eligible neighborhood, for a fixed positive `K`. Those witnesses preserve an unused-color reserve under every extension. The same sample supplies the dense-group potential-reject cap used to start Phase 2. [InitialRepeatedColorThreshold.lean](InitialRepeatedColorThreshold.lean)

## Phase 2

For one dense group with the external coloring and degree cutoff `a` fixed, `exists_denseState_from_initial_with_external_budget` reaches a logarithmic unused-pool cutoff, preserves the original paint and the internal reject bound, and creates at most `8a` newly temporary vertices of external degree at most `a`. [PhaseTwoExternalIteration.lean](PhaseTwoExternalIteration.lean)

The assembly theorem gives a proper partial coloring with bounded incoming rejects after filtering unsafe new colors. [DenseGroupAssembly.lean](DenseGroupAssembly.lean)

## Phase 3 reserve handoff

`phase123_of_phase3_recoloring` reduces the remaining work to a proper recoloring with bounded incoming rejects. Every remaining uncolored vertex must have been eligible in Phase 1, and at most `⌊d/(2K)⌋` Phase 1 assignments may change in each of their neighborhoods. Each changed vertex can destroy at most one repeated-color witness. The remaining reserve of `⌊d/(2K)⌋` unused colors persists through every extension. The generalized Phase 4 theorem accepts this denominator and yields the registered H1. [Phase3ReserveHandoff.lean](Phase3ReserveHandoff.lean)

## Open gaps

1. Choose Phase 2 outcomes simultaneously across external-degree cutoffs and interacting groups. Prove the simultaneous P2.1 bound and the cross-group color counts needed for P2.2.
2. Construct the Phase 3 recoloring with the required eligibility, witness preservation, properness, and bounded rejects.

The earlier-phase research stays on this branch until it proves the registered H1. The Phase 4 proof is tracked in [PR #181642](https://github.com/lefttosolve2/open-math-agents/pull/181642).
