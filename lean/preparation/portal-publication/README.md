# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is RiskCA noninjective on complete boards at the highest active attack threshold?

## Original statement

    Write $\Phi_{\pi,b,\rho}$ for the synchronous deterministic local RiskCA step of §3.2, with growth $g=0$, attack threshold $\theta=N_{\max}-1$, fixed priority permutation $\pi$, and fortification flag $b$. For every choice of the board and parameters below, do there exist two distinct configurations $X,Y$ such that
    $$\Phi_{\pi,b,\rho}(X)=\Phi_{\pi,b,\rho}(Y)?$$
    
    In this rule a cell requests an attack on its weakest hostile neighbour if it has at least two units and meets the attack margin. Each target accepts one request of largest committed force. Both selections use $\pi$ to break ties. An accepted attacker commits all but one of its units. Against the defender's strength $d$ after commitments, a force $a$ wins strictly when $\rho a>d$. In that case the target receives the attacker's original owner and $\max(1,a-\lceil d/\rho\rceil)$ units. Otherwise the defender keeps its owner and $\max(1,d-\lfloor\rho a\rfloor)$ units. When enabled, fortification then sends half the surplus rounded down from interior cells to their highest-threat friendly neighbour of positive threat, using the same priority and capping the resulting counts at $N_{\max}$.

## Source or original work

    María Teresa Arias Noguerales, Territorial Conflict as a Cellular Automaton: Frozen Domains and Active Fronts in a Risk-Derived Local Rule, arXiv:2611.34784v1 (25 November 2026), DOI 10.48550/arXiv.2611.34784. §3.3, Proposition 2 (p. 6), the residual case θ = Nmax − 1, restricted to complete boards. The configuration space is defined in §3.1 and the synchronous rule is given in §3.2 and Appendix B, Algorithm 1.

## Definitions and assumptions

    The board is a finite complete simple graph on $V$ with $|V|\ge 2$. The troop cap $N_{\max}\ge 3$ and number of available faction labels $P\ge 2$ are integers. Each configuration belongs to the full product $(\{1,\ldots,P\}\times\{1,\ldots,N_{\max}\})^V$, so common ownership and unused faction labels are allowed. The priority $\pi$ ranges over all permutations of $V$, the flag $b$ ranges over both fortification settings, and the real exchange ratio satisfies $1<\rho<2$.
