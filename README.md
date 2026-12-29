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

- **F. Bonomo, Y. Faenza, G. Oriolo**, *"On coloring problems with local constraints"* ([doi:10.1016/j.disc.2012.03.019](https://doi.org/10.1016/j.disc.2012.03.019), Discrete Math. 312 (2012), 2027–2039) — Defines mu-colouring (`f(v) <= mu(v)`) and `(gamma,mu)`-colouring, so a proper colouring `c` is list-nested exactly when `c+1` is a mu-colouring with `mu(x) = lim_k(x)+1`. The authors give a polynomial-time algorithm for mu-colouring on clique-trees of height at most 2.
- **D. Cook II**, *"Nested colourings of graphs"* ([arXiv:1306.0140](https://arxiv.org/abs/1306.0140), 2013) — Terminology disambiguation: Definition 2.2 defines an unrelated graph-theoretic notion of "nested colouring" where each colour class is linearly ordered by open-neighbourhood inclusion.
- **Z. Du, W. Xi, Z. Deng, L. Ma**, *"Prime Certificates for Exact Vertex-Coprime Ramsey Numbers"* ([arXiv:2605.26815](https://arxiv.org/abs/2605.26815), 2026) — Establishes exact coprime Ramsey numbers on the `k=0` coprime graph via prime cliques (Lemma 3.1) and prime-bin colourings (Theorem 3.2), and notes `chi(G_n) = pi(n)+1` as the base case.
- **S. Mutharasu, N. Mohamed Rilwan, M. K. Angel Jebitha, T. Tamizh Chelvam**, *"On Generalized Coprime Graphs"* ([doi:10.7508/ijmsi.2014.02.001](https://doi.org/10.7508/ijmsi.2014.02.001), Iranian J. Math. Sci. Inform. 9(2) (2014), 1–6) — Theorems 3.1–3.2 prove `omega = chi = pi(n)+1` for the fixed-`n` `k=0` coprime graph via least-prime-divisor colouring; does not address `k >= 1` or prefix-nested colourability.
- **S. Gama, R. de Freitas, M. Salvatierra**, *"Choosability in bounded sequential list coloring"* ([arXiv:1812.11685](https://arxiv.org/abs/1812.11685), 2018) — Surveys mu-colouring and `(gamma,mu)`-colouring complexity on general finite graph classes and studies `k-(gamma,mu)`-choosability; no arithmetic or gcd-Omega graphs.
- **F. Bonomo, G. Durán, J. Marenco**, *"Exploring the complexity boundary between coloring and list-coloring"* ([doi:10.1007/s10479-008-0391-5](https://doi.org/10.1007/s10479-008-0391-5), Ann. Oper. Res. 169 (2009), 3–16; secondary metadata/abstract only, journal text not read) — Background complexity framework for mu-colouring on subclasses of perfect graphs. The abstract reviewed here gives no indication of an arithmetic or gcd-Omega application.
- **S. Kalita**, *"On the graphical representation of an integer"* ([doi:10.1142/S2811007226500185](https://doi.org/10.1142/S2811007226500185), Mathematics Open (2026); Crossref abstract and snippet only, full text unavailable behind publisher HTTP 403) — Neighbouring prime-gcd graph on divisors `> 1` of a single integer `n`; distinct vertex set. The abstract does not mention prefix-deadline colouring.
- **L. Wang, R. Wang**, *"Obstructions to coloring arithmetic graphs"* ([arXiv:2609.15081](https://arxiv.org/abs/2609.15081), 2026; abstract inspected) — Neighbouring study of colouring obstructions on arithmetic graphs joining `a, b` with `max(a,b)/gcd(a,b) <= n`; distinct adjacency rule from `Omega(gcd(x,y)) = k`.
- Ravi Ranjan, Shubh N. Singh, "On prime coprime graphs of certain finite groups" ([arXiv:2507.15993](https://arxiv.org/abs/2507.15993)).
- G. Thamizhendhi, V. Abirami, "List Coloring of the Unitary Divisor Graphs" ([doi:10.9734/arjom/2026/v22i111186](https://doi.org/10.9734/arjom/2026/v22i111186)).

## Reading the archived search log

The following notes qualify the original novelty search log for this result. Line numbers refer to the archived search record.

- **Field A, line 10.** For $k\ge 0$ and $n\ge 2^k$, the scaled clique gives the lower bounds $\pi(\lfloor n/2^k\rfloor)+1\le\omega(G_n^{(k)})\le\chi(G_n^{(k)})$. A colouring supplies the reverse bound on $\chi$. At $k=0$ the least-prime-factor colouring works for every $n\ge 1$. For $k\ge 1$ the paper gives nested colourings for $1\le n<35\cdot 2^k$ and an ordinary 12-colouring at $n=35\cdot 2^k$, where $\pi(35)+1=12$. This argument makes no assertion about the upper bound beyond that endpoint.
- **Field A, line 16.** The searches did not locate an earlier application of $\mu$-colouring to the positive-level prefix problem. The coverage limits on lines 70–74 leave open the possibility of earlier work.
- **C6, line 59.** For the unitary divisor graph, the [abstract of Thamizhendhi and Abirami](https://doi.org/10.9734/arjom/2026/v22i111186) gives $r+1\le\chi_\ell\le 2^r$, where $r$ counts the distinct prime divisors of $n$. The log lost the exponent in the upper bound.
- **C11, line 64.** [Rich](https://doi.org/10.5281/zenodo.20933665) studies the multiplicity of the eigenvalue $-1$ of the adjacency matrix of the coprime graph. This is precisely $G_N^{(0)}$, since for positive integers $\Omega(\gcd(x,y))=0$ exactly when $\gcd(x,y)=1$. The spectral question differs from the prefix-colouring question at $k\ge 1$.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
