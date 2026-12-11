# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Haagerup–Musat–Ruskai conjecture on cyclic reflection products at the critical parameter

## Original statement

    For every integer $d\ge 3$, does there exist a real unit vector $x\in\mathbb R^{d-1}$ such that the family of all $d^2$ ordered products $(A_mA_n)_{1\le m,n\le d}$ defined below is linearly independent over $\mathbb C$ in $M_d(\mathbb C)$?

## Source or original work

    Uffe Haagerup, Magdalena Musat, and Mary Beth Ruskai. Extreme Points and Factorizability for New Classes of Unital Quantum Channels. Annales Henri Poincaré, volume 22, pages 3455–3496, 2021. Conjecture Three dot Thirteen in Section Three, subsection Three, part Two, on page seventeen of the fourth arXiv version.

## Definitions and assumptions

    Fix $t=-1/(d-1)$. Let $e_1,\ldots,e_d$ be the standard basis of $\mathbb C^d$, with $e_{d+1}=e_1$, and let $S=\sum_{k=1}^d e_k e_{k+1}^{*}$ be the cyclic shift. For a real vector $x=(x_1,\ldots,x_{d-1})^{\mathsf T}$ satisfying $\sum_{j=1}^{d-1}x_j^2=1$, set $V=2xx^{\mathsf T}-I_{d-1}$. Use the same reflection $V$ for every index in the definition
    $$
    A_m=S^{-(m-1)}\begin{pmatrix}t&0\\0&V\end{pmatrix}S^{m-1},\qquad m=1,\ldots,d.
    $$
