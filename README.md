# For k >= 1, a colouring of the gcd-Omega graph that is optimal on every initial segment exists exactly for N < 35 * 2^k

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/gcd-omega-graph-nested-colourings-threshold
- **Repository:** https://github.com/mathdiscoveries/gcd-omega-graph-nested-colourings-threshold
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **F. Bonomo, Y. Faenza, G. Oriolo**, *"On coloring problems with local constraints"* ([doi:10.1016/j.disc.2012.03.019](https://doi.org/10.1016/j.disc.2012.03.019)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). defines mu-colouring (f(v) <= mu(v)) and (gamma,mu)-colouring, situating list-nested colourings as mu-colourings with mu(x) = lim_k(x)+1; proves polynomial-time solvability on height-<= 2.
- **D. Cook II**, *"Nested colourings of graphs"* ([arXiv:1306.0140](https://arxiv.org/abs/1306.0140)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Terminology disambiguation: Definition 2.1 defines an unrelated graph-theoretic notion of "nested colouring" where each colour class is linearly ordered by open-neighbourhood inclusion.
- **Z. Du, W. Xi, Z. Deng, L. Ma**, *"Prime Certificates for Exact Vertex-Coprime Ramsey Numbers"* ([arXiv:2605.26815](https://arxiv.org/abs/2605.26815)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Establishes exact coprime Ramsey numbers on the k=0 coprime graph via prime cliques (Lemma 3.1) and prime-bin colourings (Theorem 3.2), and notes chi(G_n) = pi(n)+1 as the base case.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
