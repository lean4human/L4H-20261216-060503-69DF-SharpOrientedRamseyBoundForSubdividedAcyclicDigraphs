# Oriented Ramsey bounds for subdivided out-stars

Let an out-star have \(b\) leaves and allow parallel arcs from the centre to a leaf. Replace each arc by a directed path with its own positive number of internal vertices. Write \(K_i\) for the total number of internal vertices on the paths to leaf \(i\). Every tournament on \(4\sum_i K_i+2b+1\) vertices contains the subdivision as a subgraph. Reversing all arcs gives the same bound for an in-star.

Averaging the outdegrees gives a centre with enough out-neighbours to reserve disjoint blocks of sizes \(2K_i+1\). Within block \(i\), averaging the indegrees gives a leaf with at least \(K_i\) in-neighbours in that block. Divide the latter vertices into disjoint sets of the prescribed path sizes. Each set has a directed Hamiltonian path, so prepend the centre and append the leaf. In Lean, the embedding sends the centre to the outer Option vertex. The outer sigma index selects the leaf, and the inner indexed type selects a distinct internal vertex for each path.

The bound is at most four times the size of the subdivision. The general conjecture covers every acyclic core. [Ai, Shi and Yuster, Conjecture 6.1](https://arxiv.org/pdf/2612.22807v1) · [Frozen target](https://github.com/lean4human/L4H-20261216-060503-69DF-SharpOrientedRamseyBoundForSubdividedAcyclicDigraphs/blob/93f19283a159b21f2723bfaeb59dc3e066204eb6/lean/targets/proposition/Target.lean)

## Verification

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Add a scratch directory and the pinned Mathlib build paths to LEAN_PATH. Copy the frozen Target.lean and the three Lean files in this directory to the scratch directory. Compile Target, ComponentPacking, FiniteTournamentPath and StarSubdivision in that order using, for each module, lean -t 0 -DwarningAsError=true -o NAME.olean NAME.lean. The embedding and path-packing declarations use propext, Classical.choice and Quot.sound.

Codex with GPT-6 developed and verified the auxiliary construction. The surrounding conjecture is due to Ai, Shi and Yuster.
