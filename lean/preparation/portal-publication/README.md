# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The integer-occurrence conjecture for the factorial Heraclitus transform (OEIS A393434)

## Original statement

    Let $a\colon\mathbb{N}\to\mathbb{Z}$ be the factorial Heraclitus transform, with $a(0)=0$. For each $n\ge 1$, consider the integers absent from $a(0),\ldots,a(n-1)$ whose distance from $a(n-1)$ is $k!$ for some integer $k\ge 1$. Define $a(n)$ to be the eligible integer of smallest absolute value, preferring the positive integer in a tie.
    
    The conjecture is that every integer appears in the sequence, that is, $\forall z\in\mathbb{Z}\ \exists n\in\mathbb{N}\quad a(n)=z$.

## Source or original work

    N. J. A. Sloane, The On-Line Encyclopedia of Integer Sequences, A393434 (entry dated 17 February 2026). A393434, sequence definition and OFFSET, and COMMENTS, second paragraph opening “It is conjectured that every integer appears in this sequence.”

## Definitions and assumptions

    $\mathbb{N}$ includes $0$. Eligibility uses the ordinary absolute distance $|z-a(n-1)|$ and the full history up to index $n-1$.
