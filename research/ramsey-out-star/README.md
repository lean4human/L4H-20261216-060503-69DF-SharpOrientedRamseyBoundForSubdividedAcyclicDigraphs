# Oriented Ramsey bounds for subdivided stars

Let an oriented star have \(b\) leaves, with parallel arcs between the centre and a leaf all pointing in the direction assigned to that leaf. Replace each arc by a directed path with its own positive number of internal vertices. Write \(K_i\) for the total number of internal vertices on the paths at leaf \(i\), and put \(K=\sum_i K_i\). Every tournament on at least \(4K+2b+1\) vertices contains the subdivision as a subgraph.

Reserve a block of \(2K_i+1\) vertices for each leaf. Write \(L_{+}\) and \(L_{-}\) for the sums of the block sizes for leaves reached from and directed into the centre. A tournament on \(2(L_{+}+L_{-})+1\) vertices has a centre with at least \(L_{+}\) out-neighbours and \(L_{-}\) in-neighbours. Indeed, at most \(2L_{+}\) vertices can have fewer than \(L_{+}\) out-neighbours. A larger set of such vertices would contain a vertex with at least \(L_{+}\) out-neighbours in the induced tournament by averaging. The same count for indegrees leaves a vertex outside both sets.

Pack the outward leaf blocks into the out-neighbours and the inward leaf blocks into the in-neighbours. In each outward block, take a leaf with at least \(K_i\) in-neighbours by averaging. Partition those vertices into sets of the prescribed path lengths and find a directed Hamiltonian path in each set. Prepend the centre and append the leaf. Reverse the tournament relation inside the inward construction. The two groups use disjoint vertices because the in- and out-neighbourhoods are disjoint.

Lean represents each branch by its leaf and a family of distinct internal vertices, indexed by the parallel arcs. In the mixed orientation embedding, the outer Option vertex is the centre and the sum index records the direction of each branch.

The bound is at most four times the subdivision order \(K+b+1\). Ai, Shi and Yuster state the arbitrarily oriented star case of the four-times bound after Conjecture 6.1. Their general conjecture covers all acyclic cores. [Fixed edition, page 11](https://arxiv.org/pdf/2612.22807v1#page=11) · [Frozen target](https://github.com/lean4human/L4H-20261216-060503-69DF-SharpOrientedRamseyBoundForSubdividedAcyclicDigraphs/blob/93f19283a159b21f2723bfaeb59dc3e066204eb6/lean/targets/proposition/Target.lean)

## Verification

Use Lean 4.35.0 and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. Add a scratch directory and the pinned Mathlib build paths to LEAN_PATH. Copy the frozen Target.lean and the three Lean files in this directory to the scratch directory. Compile Target, ComponentPacking, FiniteTournamentPath and StarSubdivision in that order using, for each module, lean -t 0 -DwarningAsError=true -o NAME.olean NAME.lean. The embedding and path-packing declarations use propext, Classical.choice and Quot.sound.

Codex with GPT-6 developed and verified the auxiliary construction. The surrounding conjecture is due to Ai, Shi and Yuster.
