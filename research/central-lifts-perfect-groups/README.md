# Lifts through central kernels

Lean verifies two steps in the central-extension reduction for Gupta’s prime-exponent question. Two homomorphisms with the same composite to a central quotient agree on the commutator subgroup of their domain. In particular their equality holds on a perfect domain. Also, for surjections $E\to H\to G$ with central kernels and $H$ perfect, the restriction $[E,E]\to G$ is surjective and has central kernel. [Kourovka Problem 14.35](https://arxiv.org/html/1401.0300v52#p601.1) · [Prior central-extension reduction](https://github.com/lean4human/L4H-20261217-164549-40A9-PrimeExponentFinitePresentation/issues/2#issuecomment-7875476289)

For the first claim, the pointwise difference $f(x)g(x)^{-1}$ takes values in the center and is a homomorphism. Every homomorphism into an abelian group kills the commutator subgroup. For the second claim, an element of the composite kernel maps to a central element of $H$, so its conjugation map on $E$ agrees with the identity after projection to $H$. By the first claim, it centralizes $[E,E]$. Since $E\to H$ is onto, $[E,E]$ maps onto $[H,H]=H$.

For a boundary check on uniqueness, let $p\colon C_2\times C_2\to C_2$ be first-coordinate projection. From $C_2$, the maps $f(t)=(t,0)$ and $g(t)=(t,t)$ both project to $t$. At $t=1$ they give $(1,0)$ and $(1,1)$. They agree on the trivial commutator subgroup, and $C_2$ is abelian and nontrivial.

## Verification

Run `lean --trust=0 -DwarningAsError=true CentralLifts.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The four audits list `propext`, `Classical.choice` and `Quot.sound`. The finite-presentation and cohomological parts of the written reduction remain pending in Lean. Original files in this directory are available under CC BY 4.0. [Frozen target](../../lean/targets/proposition/Target.lean) · [License](https://creativecommons.org/licenses/by/4.0/)
