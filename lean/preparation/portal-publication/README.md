# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bui’s longest-chain upper-bound conjecture for bilinear growth

## Original statement

    Bui conjectures that for every system described below there is a constant $C>0$, depending on the system and independent of $n$, such that
    $$g(n)\le C\,n^{2^R}\lambda^n\qquad(n\ge 1).$$
    Here $R$ is the length of a longest chain in the reachability order on the strongly connected components of the dependency graph.

## Source or original work

    Vuong Bui, Growth of bilinear maps II: Bounds and orders, arXiv:2110.15060v4. The unnumbered upper-bound conjecture is in the introduction on printed page four. Section Two defines the growth rate and the component order.

## Definitions and assumptions

    Let $d\ge 1$ be an integer, let $s\in\mathbb R^d$ have strictly positive entries, and let $*\colon\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ be bilinear with nonnegative coefficients $c^{(k)}_{i,j}$, so that
    $$(x*y)_k=\sum_{i,j=1}^d c^{(k)}_{i,j}x_i y_j.$$
    Evaluate each full ordered binary tree with $n$ leaves by placing $s$ at each leaf and applying $*$ to the left and right values at each internal vertex. Let $g(n)$ be the largest coordinate among all resulting root values. The system's growth rate is
    $$\lambda=\lim_{n\to\infty}g(n)^{1/n}.$$
    
    The dependency graph has vertices $1,\ldots,d$. It has a directed edge $k\to i$ exactly when some $j$ satisfies $c^{(k)}_{i,j}\ne 0$ or $c^{(k)}_{j,i}\ne 0$. For distinct strongly connected components $A$ and $B$, write $A<B$ if there is a directed path from a vertex of $B$ to a vertex of $A$. Let $R$ be the greatest integer $r\ge 0$ for which there is a strictly increasing chain $A_0<\cdots<A_r$ of components. A chain consisting of one component has length zero.
