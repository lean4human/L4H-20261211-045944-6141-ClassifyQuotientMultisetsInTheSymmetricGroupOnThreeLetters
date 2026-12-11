# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classifying quotient-realizable multisets in the symmetric group on three letters

## Original statement

    Classify all quotient-realizable multisets of cardinality $6$ in $S_3$.
    
    For every multiset $A$ of cardinality $6$ in $S_3$, let $m_A(g)$ denote the multiplicity of $g$ in $A$. Set $r=(123)$. Form the triples of multiplicities of the even and odd permutations, respectively,
    $$
    \bigl(m_A(1),m_A(r),m_A(r^{-1})\bigr),
    \qquad
    \bigl(m_A((12)),m_A((13)),m_A((23))\bigr).
    $$
    The classification to prove is that $A$ is quotient-realizable if and only if these two triples match a row below. The entries within each triple may be permuted independently, and the two triples in a row may be exchanged.
    
    $$
    \begin{array}{cc}
    (6,0,0) & (0,0,0)\\
    (4,1,1) & (0,0,0)\\
    (3,3,0) & (0,0,0)\\
    (2,2,2) & (0,0,0)\\
    (4,0,0) & (2,0,0)\\
    (3,1,0) & (1,1,0)\\
    (2,2,0) & (2,0,0)\\
    (2,2,0) & (1,1,0)\\
    (2,1,1) & (2,0,0)\\
    (2,1,1) & (1,1,0)
    \end{array}
    $$

## Source or original work

    Mohsen Aliabadi, A Nonabelian Twist on Differences of Bijections, second arXiv version dated June 26, 2026. Section Seven, Problem Seven dot One, page seventeen.

## Definitions and assumptions

    Let $S_3=\operatorname{Sym}(\{1,2,3\})$, with permutations composed from right to left. Let $A$ be any multiset of elements of $S_3$ of cardinality $6$, counted with multiplicity. Repeated elements are allowed, including the identity.
    
    By Aliabadi’s definition, $A$ is quotient-realizable if there are bijections $b,c\colon\{1,\ldots,6\}\to S_3$ such that
    $$
    A=\{\!\{\,b(i)c(i)^{-1}\mid 1\le i\le 6\,\}\!\}
    $$
    as multisets.
