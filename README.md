# The asymptotically sharp oriented Ramsey bound for subdivided acyclic digraphs

## Original statement

For every real $\varepsilon>0$, does there exist a size threshold such that every subdivision $H$ of an acyclic digraph at or above that threshold satisfies $\vec r(H)\le (4+\varepsilon)|V(H)|$? Each arc is replaced by a directed path with at least one new internal vertex, and parallel arcs are allowed.

## Source or original work

Jiangdong Ai, Yongtang Shi and Raphael Yuster formulated the asymptotic bound in their study of subdivisions in tournaments.

## Definitions and assumptions

The original digraph is finite and acyclic. Internal vertices are distinct across arcs. The tournament copy preserves each oriented edge along each replacement path.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 6, Conjecture 6.1

For every $\varepsilon>0$ there exists $n_{0}$ such that if $H$ is a $(\geq 1)$-subdivision of an acyclic digraph, possibly with parallel arcs, and $|V(H)|\geq n_{0}$, then $\vec{r}(H)\leq(4+\varepsilon)|V(H)|.$
