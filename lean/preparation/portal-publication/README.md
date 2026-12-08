# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao's Foatic Homomesy, Table 4 caption, alternate telescoping function for inversion–rotated inverse

## Original statement

    Write $A(\pi)=[\pi(1)=1]$ and $B(\pi)=[\pi(N)=N]$, with integer-valued indicators. The Foata bijection $F$ starts each cycle at its maximum, orders the cycles by increasing maxima, and erases the parentheses, including those of singleton cycles. Its inverse starts a new cycle at each left-to-right maximum.
    
    Let $I$ invert a permutation, $R$ reverse positions in one-line notation, and $C$ complement values by $a\mapsto N+1-a$. Put $Q^2=C\circ R$ and $D=Q^2\circ I$. The action in row 6 is $\tau_6=D\circ F^{-1}\circ I\circ F$.
    
    For the caption's alternate function $f=-B$ with $c=0$, prove that for every such $N$ and $\pi$,
    $$
    A(\pi)-B(\pi)=f(\pi)-f(\tau_6(\pi))
                 =-B(\pi)-\bigl(-B(\tau_6(\pi))\bigr).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). §7, p. 36, Table 4 row 6 gives the I–D action. The caption proposes the alternate function −fix_N for rows 5–7. Row 7 gives the D–I action and its caption identity is pointwise equivalent to the row 6 caption identity.

## Definitions and assumptions

    Let $N\ge 1$ be an integer and let $\pi$ be any permutation in $S_N$ of $\{1,\ldots,N\}$.
