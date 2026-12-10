# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Van Herstraeten–Cerf–Guha–Gagatsos conjecture on majorization after equal photon addition to both modes

## Original statement

    Let $\hat\sigma^{k,k}_\lambda$ be the reduced single-mode state obtained by adding $k$ photons to each mode of a two-mode squeezed vacuum, normalizing the resulting pure state and tracing out one mode. Its eigenvalue probabilities, indexed by Schmidt index $n$, are given in Appendix D by
    
    $$
    q_n^{(kk)}(\lambda)=\frac{\lambda^n\binom{n+k}{k}^2}{N_{kk}(\lambda)},\qquad
    N_{kk}(\lambda)=\sum_{n=0}^{\infty}\lambda^n\binom{n+k}{k}^2.
    $$
    
    Prove the conjectured majorization relation
    
    $$
    \hat\sigma^{k,k}_\lambda\prec\hat\sigma^{1,1}_\lambda
    \qquad\text{for every integer } k\ge9\text{ and every }0\le\lambda<1.
    $$
    
    Equivalently, prove that for each such $k$ and $\lambda$ there exists a column-stochastic matrix $D$ on the nonnegative integers satisfying
    
    $$
    q_i^{(kk)}(\lambda)=\sum_{j=0}^{\infty}D_{ij}q_j^{(11)}(\lambda)
    \qquad(i\in\mathbb N).
    $$

## Source or original work

    Zacharie Van Herstraeten, Nicolas J. Cerf, Saikat Guha, and Christos N. Gagatsos, Majorization theoretical approach to entanglement enhancement via local filtration, arXiv:2312.02066v2 (21 January 2026). Section V, p. 11, right column, paragraph beginning “In the same spirit”, and abstract, p. 1. Appendix D, pp. 14–15, Eqs. (D1)–(D11) and final paragraph.

## Definitions and assumptions

    Here $\mathbb N=\{0,1,2,\ldots\}$ and $\lambda=\tanh^2 r$ for the squeezing parameter $r\in[0,\infty)$. All spectra and matrix sums are on the full countable index set. The probability vectors have nonnegative entries and sum to one. In the convention of Section I, a column-stochastic matrix has $D_{ij}\ge0$, $\sum_{i=0}^{\infty}D_{ij}=1$ for each $j$, and $\sum_{j=0}^{\infty}D_{ij}\le1$ for each $i$. The matrix may depend on $k$ and $\lambda$. At $\lambda=0$ both spectra are the point mass at index zero, using $\lambda^0=1$.
