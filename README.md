# For k >= 1, a deadline-bounded prefix-nested colouring of the gcd-Omega graph exists exactly for N < 35 * 2^k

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

- **F. Bonomo, Y. Faenza, G. Oriolo**, *"On coloring problems with local constraints"* ([doi:10.1016/j.disc.2012.03.019](https://doi.org/10.1016/j.disc.2012.03.019), Discrete Math. 312 (2012), 2027–2039) — Defines mu-colouring (`f(v) <= mu(v)`) and `(gamma,mu)`-colouring, situating list-nested colourings as mu-colourings with `mu(x) = lim_k(x)+1`; proves polynomial-time solvability on height-<= 2 clique-trees.
- **D. Cook II**, *"Nested colourings of graphs"* ([arXiv:1306.0140](https://arxiv.org/abs/1306.0140), 2013) — Terminology disambiguation: Definition 2.1 defines an unrelated graph-theoretic notion of "nested colouring" where each colour class is linearly ordered by open-neighbourhood inclusion.
- **Z. Du, W. Xi, Z. Deng, L. Ma**, *"Prime Certificates for Exact Vertex-Coprime Ramsey Numbers"* ([arXiv:2605.26815](https://arxiv.org/abs/2605.26815), 2026) — Establishes exact coprime Ramsey numbers on the `k=0` coprime graph via prime cliques (Lemma 3.1) and prime-bin colourings (Theorem 3.2), and notes `chi(G_n) = pi(n)+1` as the base case.
- **S. Mutharasu, N. Mohamed Rilwan, M. K. Angel Jebitha, T. Tamizh Chelvam**, *"On Generalized Coprime Graphs"* ([doi:10.7508/ijmsi.2014.02.001](https://doi.org/10.7508/ijmsi.2014.02.001), Iranian J. Math. Sci. Inform. 9(2) (2014), 1–6) — Theorems 3.1–3.2 prove `omega = chi = pi(n)+1` for the fixed-`n` `k=0` coprime graph via least-prime-divisor colouring; does not address `k >= 1` or prefix-nested colourability.
- **S. Gama, R. de Freitas, M. Salvatierra**, *"Choosability in bounded sequential list coloring"* ([arXiv:1812.11685](https://arxiv.org/abs/1812.11685), 2018) — Surveys mu-colouring and `(gamma,mu)`-colouring complexity on general finite graph classes and studies `k-(gamma,mu)`-choosability; no arithmetic or gcd-Omega graphs.
- **F. Bonomo, G. Durán, J. Marenco**, *"Exploring the complexity boundary between coloring and list-coloring"* ([doi:10.1007/s10479-008-0391-5](https://doi.org/10.1007/s10479-008-0391-5), Ann. Oper. Res. 169 (2009), 3–16; secondary metadata/abstract only, journal text not read) — Background complexity framework for mu-colouring on subclasses of perfect graphs; no arithmetic or gcd-Omega graphs.
- **S. Kalita**, *"On the graphical representation of an integer"* ([doi:10.1142/S2811007226500185](https://doi.org/10.1142/S2811007226500185), Mathematics Open (2026); Crossref abstract and snippet only, full text unavailable behind publisher HTTP 403) — Neighbouring prime-gcd graph on divisors `> 1` of a single integer `n`; distinct vertex set and no prefix-deadline colouring.
- **L. Wang, R. Wang**, *"Obstructions to coloring arithmetic graphs"* ([arXiv:2609.15081](https://arxiv.org/abs/2609.15081), 2026; abstract inspected) — Neighbouring study of colouring obstructions on arithmetic graphs joining `a, b` with `max(a,b)/gcd(a,b) <= n`; distinct adjacency rule from `Omega(gcd(x,y)) = k`.
- Ravi Ranjan, Shubh N. Singh, "On prime coprime graphs of certain finite groups" ([arXiv:2507.15993](https://arxiv.org/abs/2507.15993)).
- G. Thamizhendhi, V. Abirami, "List Coloring of the Unitary Divisor Graphs" ([doi:10.9734/arjom/2026/v22i111186](https://doi.org/10.9734/arjom/2026/v22i111186)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
