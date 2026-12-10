# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caldwell et al.’s Conjecture 5.6 on super Catalan action graph n-tables

## Original statement

    Let $G_n$ be the graph of Definition 5.2. Let $K_{\ell,v,n}$ count all directed paths in $G_n$ of length $\ell$ whose initial vertex has label $v$ and whose final vertex has label $n$. Let $S$ be the super Catalan numbers of Definition 5.1.
    
    Prove that for every integer $n\ge 0$,
    
    $$
    S(0,n+1)=\sum_{\ell=0}^{n}\frac{2}{2^\ell}\sum_{v=0}^{n}K_{\ell,v,n}.
    $$

## Source or original work

    Drew Caldwell et al., Catalan Number Sequences and Generalized Action Graphs, arXiv:2507.22719v1 (30 July 2025), DOI 10.48550/arXiv.2507.22719. See Conjecture 5.6 on p. 17, Definitions 5.1–5.2 on p. 15 and Definition 5.4 on p. 16.

## Definitions and assumptions

    Start with $G_0$ consisting of one vertex labelled $0$. For each vertex $x$ of $G_n$ and each $0\le\ell\le n$, let $p_n(x,\ell)$ count the directed paths of length $\ell$ from $x$ to vertices labelled $n$ in $G_n$. The length-zero path at $x$ is counted when its label is $n$. To obtain $G_{n+1}$, retain the old vertices and edges. For each pair $(x,\ell)$, attach $(2/2^\ell)p_n(x,\ell)$ distinct new vertices labelled $n+1$ to $x$ by outgoing edges. All path counts used in this step are taken in $G_n$.
    
    The Lean tree stores distinct children as separate list entries, including those whose subtrees are equal. The growth counts use exact natural-number division on the trees in the sequence. The identity uses rational arithmetic. For nonnegative $m,n$, define
    
    $$
    S(m,n)=\frac{(2m)!(2n)!}{m!\,n!\,(m+n)!}.
    $$
