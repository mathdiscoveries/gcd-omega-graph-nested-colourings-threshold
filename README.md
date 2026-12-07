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

- **F. Bonomo, Y. Faenza, and G. Oriolo**, *"On coloring problems with local constraints"* (`https://doi.org/10.1016/j.disc.2012.03.019`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). defines mu-colouring (f(v) <= mu(v)) and (gamma,mu)-colouring, situating list-nested colourings as...
- **D. Cook II**, *"Nested colourings of graphs"* (`https://arxiv.org/abs/1306.0140`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Terminology disambiguation: Definition 2.1 defines an unrelated graph-theoretic notion of "nested...
- **Z. Du, W. Xi, Z. Deng, and L. Ma**, *"Prime Certificates for Exact Vertex-Coprime Ramsey Numbers"* (`https://arxiv.org/abs/2605.26815`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Establishes exact coprime Ramsey numbers on the k=0 coprime graph via prime cliques (Lemma 3.1) and...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
