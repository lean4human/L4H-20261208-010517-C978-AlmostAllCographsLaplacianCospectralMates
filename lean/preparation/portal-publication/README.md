# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Laplacian-cospectral mates for almost all cographs (Manna–Mandal–Tura, Problem 14.7)

## Original statement

    Do almost all connected cographs have a Laplacian-cospectral cograph mate? At each order \(n\), count isomorphism classes of connected \(n\)-vertex cographs uniformly. The mate must be a different class of the same order in that population.
    
    Write \(C_n\) for all \(n\)-vertex cograph classes and \(K_n\) for the connected classes. In a population with a specified matrix, call a class exceptional if its characteristic polynomial is shared by no other class in that population. Let \(B_n\) be the exceptional classes in \(C_n\) for the ordinary Laplacian \(L\). Let \(S_n\) and \(T_n\) be the exceptional classes in \(K_n\) for \(L\) and the distance Laplacian \(D^L\), respectively. The target includes the all-cograph ordinary Laplacian assertion and both connected assertions. For every real \(\varepsilon>0\), is there an integer \(N\ge2\) such that, for every \(n\ge N\),
    \[
    |B_n|<\varepsilon |C_n|,\qquad
    |S_n|<\varepsilon |K_n|,\qquad
    |T_n|<\varepsilon |K_n|?
    \]
    Equivalently, each proportion of classes with a mate tends to \(1\) as \(n\to\infty\). Corollary 9.2(c) identifies the two connected cospectrality relations at the same order.

## Source or original work

    Pallabi Manna, Santanu Mandal, and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (2026). Open Problem 14.7, first sentence. The end of §9 repeats the question in the context of connected cographs. The survey uses connected graphs by default in §2, and the all-cograph ordinary Laplacian clause records the extension to the full population.

## Definitions and assumptions

    A cograph is a finite simple undirected graph with no induced four-vertex path \(P_4\). Each count assigns one unit to each graph isomorphism class. For the ordinary Laplacian use \(L(G)=\operatorname{diag}(\deg G)-A(G)\). For connected graphs use shortest-path distances \(D(G)=(d_G(u,v))\) and \(D^L(G)=\operatorname{diag}(D(G)\mathbf 1)-D(G)\). Cospectrality means equality of characteristic polynomials over \(\mathbb Z\), which retains eigenvalue multiplicities. In the connected population both graphs must be connected.
