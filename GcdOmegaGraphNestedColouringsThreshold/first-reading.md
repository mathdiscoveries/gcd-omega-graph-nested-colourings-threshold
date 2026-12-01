# First reading: `GcdOmegaGraphNestedColouringsThreshold` (blind back-translation)

Reader: `claude-opus-5-5` (family `anthropic`). This reading uses only
`inputs/fidelity-packet.json` and `inputs/packet_sha256.txt`.

**Packet integrity.** `packet_sha256.txt` holds
`86cf27f2f698323275c8192a966badb0f5e1e53e1778d3e84487009e6023390e`. That is the
SHA-256 of the packet re-serialized as canonical JSON (sorted keys, separators
`,` and `:`, UTF-8, non-ASCII characters kept). The raw file bytes hash
differently (`229f93b0…`) because of the file's indentation. The packet has
9 definitions, 21 theorems and 10 footgun entries, and `spec_module` is
`Challenge`.

**Conventions used below.**
- `Ω(n)` = `ArithmeticFunction.cardFactors n` = `n.primeFactorsList.length`,
  the number of prime factors of `n` counted with multiplicity. In Mathlib
  `Ω(0) = Ω(1) = 0`.
- `π(n)` = `Nat.primeCounting n` = `#{p prime : p ≤ n}` (Mathlib defines it as
  `primeCounting' (n+1)`, so it counts primes `≤ n`). `π(0) = π(1) = 0`,
  `π(2) = 1`, and `π(35) = 11` (checked numerically).
- `/` on `ℕ` is floor division and `a - b` on `ℕ` is truncated subtraction.
- `[a, b]` denotes the integer interval `{a, …, b}`.
- `(G).Colorable m` is Mathlib's `Nonempty (G.Coloring (Fin m))`: the graph
  has a proper colouring with at most `m` colours.

---

## 1. Definitions (all 9)

### 1.1 `Vertices : ℕ → Type`
`Vertices n := ↥(Set.Icc 1 n)`, the subtype `{x : ℕ // 1 ≤ x ∧ x ≤ n}`, which
is the integers `1, …, n`.
- `n = 0`: the type is empty, so every statement quantified over
  `Vertices 0` holds vacuously.
- `0` is never a vertex, so every gcd of two vertices is `≥ 1`, and the
  convention `Ω(0) = 0` never comes into play inside the graph.

### 1.2 `G : (n : ℕ) → ℕ → SimpleGraph (Vertices n)`
`(G n k).Adj x y ⟺ x ≠ y ∧ Ω(gcd(x, y)) = k`. This is the "gcd-Ω graph" on
`[1, n]`: two distinct integers are joined exactly when their gcd has exactly
`k` prime factors counted with multiplicity. The `symm` and `loopless` fields
are proof terms elided as `⋯`. Symmetry holds because gcd is symmetric, and
looplessness holds because of the `x ≠ y` conjunct.
- `k = 0`: `x ~ y` iff `x ≠ y` and `gcd(x, y) = 1` (the coprimality graph). The
  vertex `1` is adjacent to every other vertex.
- `k ≥ 1`: an edge needs `gcd(x, y) ≥ 2^k`. Odd vertices can be adjacent only
  through an odd gcd, which must then be `≥ 3^k`.
- `n = 0`: the graph on the empty type.
- The equation lemma `G.eq_1` repeats the definition and adds nothing.

### 1.3 `IsProperColouring : ℕ → ℕ → (ℕ → ℕ) → Prop`
`IsProperColouring N k c :⟺ ∀ x y ∈ [1, N], (G N k).Adj x y → c x ≠ c y`.
- `c` is a total function `ℕ → ℕ`. Only its values on `[1, N]` matter, and its
  values at `0` or above `N` are unconstrained.
- No bound on the number of colours is built in. The colours are arbitrary
  naturals, and `0` is a legitimate colour.
- `N = 0`: trivially true for every `c`.

### 1.4 `deadline : ℕ → ℕ → ℕ`
`deadline k x := π(⌊x / 2^k⌋)`.
- Because `p ≤ ⌊x / 2^k⌋ ⟺ 2^k·p ≤ x`, this is exactly
  `#{p prime : 2^k·p ≤ x}`. The floor is the intended semantics, not an
  approximation. The divisor `2^k ≥ 1` is never `0`.
- `k = 0`: `deadline 0 x = π(x)`.
- `deadline k x = 0` whenever `x < 2·2^k`, because then `⌊x / 2^k⌋ ≤ 1`. In
  particular `deadline k 0 = 0` and `deadline k 1 = 0`.
- The function is monotone non-decreasing in `x`.

### 1.5 `IsNested : ℕ → ℕ → (ℕ → ℕ) → Prop`
`IsNested N k c :⟺ IsProperColouring N k c ∧ ∀ x ∈ [1, N], c x ≤ deadline k x`.
So `c` properly colours `G N k`, and each vertex `x` gets a colour in
`{0, 1, …, π(⌊x/2^k⌋)}`. Equivalently, for every prefix `[1, n]` with `n ≤ N`,
the colours used lie in the fixed initial palette `{0, …, π(⌊n/2^k⌋)}`. That
palette has `π(⌊n/2^k⌋) + 1` colours, which is the size of `scaledClique n k`.
- Colours are 0-indexed, so deadline `d` allows `d + 1` colours.
- For `k ≥ 1`, every `x < 2^(k+1)` is forced to colour `0`. This is consistent
  with those vertices being isolated (see `G_eq_bot`).
- `N = 0`: trivially true.

### 1.6 `IsNestedPrefix : ℕ → ℕ → (ℕ → ℕ) → Prop`
`IsNestedPrefix N k c :⟺ IsProperColouring N k c ∧ ∀ n, 1 ≤ n → n ≤ N →
|c([1, n])| ≤ deadline k n + 1`, where `|c([1, n])|` =
`(Finset.image c (Finset.Icc 1 n)).card`, the number of distinct colour
values on the prefix.
- This is a weaker, label-free condition: each prefix `[1, n]` uses at most
  `π(⌊n/2^k⌋) + 1` distinct colours, and those colours need not be the
  initial segment `{0, …}`.
- `N = 0`: trivially true.

### 1.7 `colourZero : ℕ → ℕ`
`colourZero x := if x = 1 then 0 else π(minFac x)`.
- `x = 1` gets `0`. For `x ≥ 2`, the colour is the 1-based index of the least
  prime factor of `x` (`π(2) = 1`, `π(3) = 2`, …).
- `x = 0` (not a vertex): Mathlib has `minFac 0 = 2`, so `colourZero 0 = 1`.
  This is irrelevant because `0` is never a vertex.
- Without the `if`, `minFac 1 = 1` and `π(1) = 0` would also give `0`, so the
  `if` is harmless.

### 1.8 `halfLift : (ℕ → ℕ) → ℕ → ℕ`
`halfLift c' x := if 2 ∣ x then c'(x / 2) else 0`.
- Even `x` gets the colour `c'` assigns to `x/2`, and the division is exact
  because it is guarded by `2 ∣ x`. Odd `x` gets `0`.
- `x = 0`: `2 ∣ 0`, giving `c'(0)`. This is irrelevant because `0` is not a
  vertex.

### 1.9 `scaledClique : ℕ → ℕ → Finset ℕ`
`scaledClique n k := {2^k} ∪ {2^k·p : p prime, 1 ≤ p ≤ ⌊n / 2^k⌋}`, written in
Lean as `insert (2^k) (image (2^k * ·) (filter Prime (Icc 1 (n / 2^k))))`.
- `2^k` is never of the form `2^k·p` with `p` prime, so the cardinality is
  `π(⌊n/2^k⌋) + 1`.
- Pairwise gcds: `gcd(2^k, 2^k p) = 2^k` and `gcd(2^k p, 2^k q) = 2^k` for
  distinct primes `p ≠ q`, including `p = 2`. Every pairwise gcd therefore has
  `Ω = k`, so the set is a clique in `G n k` provided it sits inside `[1, n]`.
- Edge case `n < 2^k`: the set is `{2^k}`, which lies outside `[1, n]`. The
  spec theorem excludes this case with the hypothesis `2^k ≤ n`.

---

## 2. Theorems (all 21)

### 2.1 `G_eq_bot`
`∀ n k, n < 2·2^k → G n k = ⊥`. If `n < 2^(k+1)`, the graph has no edges.
- **Reading:** two distinct multiples of a common divisor `g ≥ 2^k` force the
  larger one to be `≥ 2g ≥ 2^(k+1) > n`.
- **Edge cases:** at `k = 0` the hypothesis is `n < 2`, so there is at most one
  vertex. The bound is tight: `2^k ~ 2^(k+1)` is an edge at `n = 2^(k+1)`
  (checked numerically for `k ≤ 5`).
- **Traps:** none.

### 2.2 `cardFactors_gcd_two_pow_mul`
`∀ j x y, 1 ≤ x → 1 ≤ y → gcd(2^j x, 2^j y) = 2^j·gcd(x, y) ∧
Ω(gcd(2^j x, 2^j y)) = j + Ω(gcd(x, y))`.
- **Reading:** scaling both arguments by `2^j` scales the gcd by `2^j` and adds
  exactly `j` to its Ω.
- **Hypotheses:** the `1 ≤ x, 1 ≤ y` conditions are slightly stronger than
  needed. Only `x = y = 0` with `j ≥ 1` would break the second conjunct, since
  `Ω(0) = 0`. They are harmless.

### 2.3 `colorable_8960`
`(G 8960 8).Colorable 12`. The gcd-Ω graph on `[1, 8960]` with `k = 8` has a
proper colouring with at most 12 colours. `8960 = 35·2^8` is exactly the
threshold value at `k = 8`, and `12 = π(35) + 1 = π(⌊8960/2^8⌋) + 1` is the size
of `scaledClique 8960 8`. The statement gives only the upper bound
`χ ≤ 12`. It says nothing about nestedness, and it does not state the lower
bound `χ ≥ 12`, which follows separately from `scaledClique_spec`. Its role in
the packet: at `N = 35·2^k` an ordinary (offline) colouring with the clique
number of colours still exists, even though no nested colouring does.

### 2.4 `colourZero_isNested`
`∀ N, IsNested N 0 colourZero`. For `k = 0` and every `N`, including `N = 0`
vacuously, the least-prime-factor-index colouring is a proper colouring of the
coprimality graph on `[1, N]` with `colourZero x ≤ π(x)`.
- **Properness:** coprime numbers `≥ 2` have different least prime factors,
  and `1` alone has colour `0`.
- **Deadline:** `minFac x ≤ x` and `π` is monotone. For `x = 1`, the bound is
  `0 ≤ π(1) = 0`.

### 2.5 `colourZero_online_optimal`
`∀ n ≥ 1, IsProperColouring n 0 colourZero ∧ ∀ m, (G n 0).Colorable m →
|colourZero([1, n])| ≤ m`.
- **Reading:** for `k = 0`, the single fixed colouring `colourZero` is proper
  on every prefix graph `G n 0`. On each prefix it uses no more colours than
  any proper colouring of that prefix graph, so it uses exactly `χ(G n 0)`
  colours (properness gives `≥ χ`). This is "online optimality" for `k = 0`.
- **Edge cases:** `n = 0` is excluded but would be trivial anyway.

### 2.6 `deadline_add_two_pow_mul`
`∀ k j x, deadline (k + j) (2^j·x) = deadline k x`. The identity
`⌊2^j x / 2^(k+j)⌋ = ⌊x / 2^k⌋` holds for all naturals, including `x = 0`. It
holds unconditionally, with no hypotheses.

### 2.7 `exists_isNestedPrefix_iff`
`∀ k N, 1 ≤ k → 1 ≤ N → ((∃ c, IsNestedPrefix N k c) ↔ N < 35·2^k)`.
- **Reading:** for `k ≥ 1`, a proper colouring of `G N k` in which every prefix
  `[1, n]` uses at most `π(⌊n/2^k⌋) + 1` distinct colours exists iff
  `N < 35·2^k`.
- **Hypotheses:** `N = 0` is excluded, though `0 < 35·2^k` would make the iff
  hold there too. `k = 0` is excluded, and there `colourZero` works for every
  `N` (2.4 plus 2.13).

### 2.8 `exists_isNested_8959`
`∃ c, IsNested 8959 8 c`. A nested colouring of `G 8959 8` exists. Here
`8959 = 35·2^8 − 1`, the largest admissible `N` at `k = 8`. This is the
concrete existence base case at the threshold.

### 2.9 `exists_isNested_iff` (headline)
`∀ k N, 1 ≤ k → 1 ≤ N → ((∃ c, IsNested N k c) ↔ N < 35·2^k)`.
- **Reading:** for every `k ≥ 1` and `N ≥ 1`, the gcd-Ω graph `G N k` admits a
  proper colouring with `c(x) ≤ π(⌊x/2^k⌋)` for every vertex `x` (a "nested"
  colouring) iff `N < 35·2^k`.
- **Strength:** the threshold is exact and holds for every `k ≥ 1`. It is not
  restricted to a finite range.
- **Hypotheses:** `1 ≤ N` is cosmetic. `1 ≤ k` is essential: for `k = 0` nested
  colourings exist for all `N` (2.4).
- **Traps:** none visible. The quantification ranges over all `c : ℕ → ℕ`, and
  colours are bounded only through the deadline.

### 2.10 `exists_isNested_iff_exists_isNestedPrefix`
`∀ N k, (∃ c, IsNested N k c) ↔ (∃ c, IsNestedPrefix N k c)`. There are no
hypotheses (any `N`, `k`). The equivalence is at the level of existence only:
a given `c` satisfying `IsNestedPrefix` need not itself be `IsNested`. The
natural proof relabels colours in order of first appearance.

### 2.11 `forced_clique`
`∀ (c : ℕ → ℕ) (v : List ℕ), (∀ i ≠ j < |v|, c v[i] ≠ c v[j]) →
(∀ i < |v|, c v[i] ≤ i) → ∀ i < |v|, c v[i] = i`.
- **Reading:** a pure combinatorial lemma with no graph in it. If the colours
  along a list are pairwise distinct and the `i`-th entry's colour is at most
  its index `i`, then every entry's colour equals its index. The proof is
  pigeonhole: the first `i+1` colours are distinct values in `{0..i}`.
- **Edge cases:** the distinctness hypothesis implicitly forces `v` to be
  duplicate-free. The empty list is vacuous.

### 2.12 `half_threshold`
`∀ k, 1 ≤ k → (35·2^k − 1) / 2 = 35·2^(k−1) − 1`. For `k ≥ 1`, `35·2^k − 1` is
odd, and its floor half is `35·2^(k−1) − 1`. All subtractions and the division
are exact under `1 ≤ k` (see footguns). At `k = 0` the statement would be false
(`17 ≠ 34`), and the hypothesis excludes that case. Checked numerically for
`k = 1..60`.

### 2.13 `isNestedPrefix_of_isNested`
`∀ N k c, IsNested N k c → IsNestedPrefix N k c`. This is the pointwise
implication, for the same `c`. It holds because colours on `[1, n]` lie in
`{0..π(⌊n/2^k⌋)}` by deadline monotonicity.

### 2.14 `isNested_dilate`
`∀ N M k j c, 2^j·N ≤ M → (A) ∧ (B)` where:
- **(A)** `IsNested M (k+j) c → IsNested N k (x ↦ c(2^j x))`.
- **(B)** `∀ m, IsProperColouring M (k+j) c → (∀ x ∈ [1, M], c x < m) →
  IsProperColouring N k (x ↦ c(2^j x)) ∧ ∀ x ∈ [1, N], c(2^j x) < m`.

**Reading:** the map `x ↦ 2^j x` embeds `G N k` into `G M (k+j)` as a
subgraph, using 2.2: edges map to edges, since Ω of the gcd goes up by
exactly `j`. Pulling back along it therefore preserves:
- nestedness, via `deadline (k+j) (2^j x) = deadline k x`;
- properness with fewer than `m` colours, so `χ(G N k) ≤ χ(G M (k+j))`.

`j = 0` and `N = 0` are trivial cases.

**Traps:** the theorem uses only the forward direction of adjacency (edges map
to edges), which is all that pulling back a proper colouring needs. The two
conjuncts are independent.

### 2.15 `isNested_halfLift`
`∀ N k c', 1 ≤ k → 2 ≤ N → N < 3^k → IsNested ⌊N/2⌋ (k−1) c' →
IsNested N k (halfLift c')`.
- **Reading:** for `N < 3^k`, odd vertices of `G N k` are isolated, because an
  odd gcd with `Ω = k` is `≥ 3^k > N`. Even vertices `2a, 2b` are adjacent in
  `G N k` iff `a, b` are adjacent in `G ⌊N/2⌋ (k−1)`. Lifting a nested
  colouring of the half-size graph to the evens, and giving colour `0` to the
  odds, yields a nested colouring of `G N k`. The deadline transfers via
  `deadline (k−1) a = π(⌊2a/2^k⌋)`.
- **Hypotheses:** `1 ≤ k` makes `k − 1` exact. `2 ≤ N` makes `⌊N/2⌋ ≥ 1`.
  `N < 3^k` is the essential condition.

### 2.16 `isNested_mono`
`∀ N N' k c, N' ≤ N → IsNested N k c → IsNested N' k c`. Nestedness restricts
to shorter prefixes, because `G N' k` is the induced subgraph on `[1, N']`. So
the set of `N` admitting a nested colouring is downward closed, which is what
makes a threshold characterization meaningful.

### 2.17 `isProperColouring_halfLift`
`∀ N k m c', 1 ≤ k → 2 ≤ N → N < 3^k → 1 ≤ m →
IsProperColouring ⌊N/2⌋ (k−1) c' → (∀ x ∈ [1, ⌊N/2⌋], c' x < m) →
IsProperColouring N k (halfLift c') ∧ ∀ x ∈ [1, N], halfLift c' x < m`.
This is the colour-count analogue of 2.15. For `N < 3^k`, a proper colouring
of `G ⌊N/2⌋ (k−1)` with colours `< m` lifts to one of `G N k` with colours
`< m`. The hypothesis `1 ≤ m` is needed because the odd vertices use colour
`0`. Consequence: `χ(G N k) ≤ max(1, χ(G ⌊N/2⌋ (k−1)))`.

### 2.18 `no_online_optimal_colouring`
`∀ k ≥ 1, ¬∃ c : ℕ → ℕ, ∀ n ≥ 1, IsProperColouring n k c ∧
∀ m, (G n k).Colorable m → |c([1, n])| ≤ m`.
- **Reading:** for every `k ≥ 1`, no single colouring of the positive integers
  is, simultaneously for every `n`, a proper colouring of `G n k` whose
  restriction to `[1, n]` uses at most `χ(G n k)` colours, and hence exactly
  `χ(G n k)` colours. This contrasts directly with 2.5, which says `k = 0`
  does have such a colouring.
- **Content:** the statement uses the real chromatic number through
  `Colorable`, not the deadline proxy, so it is a genuine statement about
  online-optimal colourings.

### 2.19 `not_exists_isNested_70`
`¬∃ c, IsNested 70 1 c`. There is no nested colouring of `G 70 1`
(`70 = 35·2^1`). This is the concrete non-existence base case at `k = 1`.

### 2.20 `scaledClique_spec`
`∀ n k, 2^k ≤ n →` the following three facts hold for `S = scaledClique n k`:
1. `S ⊆ [1, n]`.
2. Any two distinct members of `S` have a gcd with `Ω = k`, so `S` is a clique
   in `G n k`.
3. `|S| = π(⌊n/2^k⌋) + 1`.

Hence `ω(G n k) ≥ π(⌊n/2^k⌋) + 1`, and so `χ(G n k) ≥ π(⌊n/2^k⌋) + 1`.
- **What it does not say:** it does not claim `S` is a maximum clique, and it
  does not state `χ` directly.
- **Hypotheses:** `2^k ≤ n` is needed so that `2^k ∈ [1, n]`.

### 2.21 `threshold_cmp_three_pow`
`∀ k, (9 ≤ k → 35·2^k < 3^k) ∧ (k ≤ 8 → 3^k < 35·2^k)`. The two ranges cover
every `k`. The comparison crosses between `k = 8` (`6561 < 8960`) and `k = 9`
(`17920 < 19683`). Checked numerically for `k = 0..300`.

### How the pieces fit (read from the statements only)
These statements are consistent with the following proof skeleton for 2.9:
1. **Necessity:** apply 2.19 at `k = 1`, carry it to every `k ≥ 1` with
   2.14(A), and extend to all `N ≥ 35·2^k` with 2.16.
2. **Sufficiency for `k ≤ 8`:** dilate the witness 2.8 down from `k = 8`, using
   2.14(A) with `2^j(35·2^k − 1) ≤ 8959` for `j ≥ 1`.
3. **Sufficiency for `k ≥ 9`:** induct with 2.15 at `N = 35·2^k − 1`. This uses
   2.12 for the halving and 2.21 for the condition `N < 3^k`.

Likewise, 2.18 follows from 2.3 together with 2.14(B) and 2.17, which give
`χ(G (35·2^k) k) ≤ 12`, combined with 2.7 and 2.10. I report this skeleton
only as a consistency check of the statements against each other. I do not
see the proofs.

---

## 3. Footguns (all 10)

| # | Declaration | Kind | Assessment |
|---|---|---|---|
| 1 | `deadline` | `division_operator` (Nat) | `x / 2^k` with `2^k ≥ 1` never divides by `0`. The floor is exactly right, because `π(⌊x/2^k⌋) = #{p : 2^k p ≤ x}`. No distortion. |
| 2 | `halfLift` | `division_operator` (Nat) | `x / 2` is evaluated only under `2 ∣ x`, so it is exact. No distortion. |
| 3 | `half_threshold` | `division_operator` (Nat) | The numerator `35·2^k − 1` is odd for `k ≥ 1`. The floor half equals the stated RHS exactly, and the statement is a deliberate floor identity. No distortion. |
| 4 | `half_threshold` | `nat_truncating_sub` | The three subtractions are `35·2^k − 1` (`≥ 69` under `k ≥ 1`), `k − 1` (exact under `1 ≤ k`) and `35·2^(k−1) − 1` (`≥ 34`). None truncates. At `k = 0` truncation would bite, but `1 ≤ k` excludes it. No distortion. |
| 5 | `isNested_halfLift` | `division_operator` (Nat) | `Vertices (N / 2) = [1, ⌊N/2⌋]`, which is exactly the set of halves of the even numbers in `[1, N]`, since `2a ≤ N ⟺ a ≤ ⌊N/2⌋`. This is the correct index set, plus the guarded `x/2` inside `halfLift`. No distortion. |
| 6 | `isNested_halfLift` | `nat_truncating_sub` | `k − 1` under the hypothesis `1 ≤ k` is exact. No distortion. |
| 7 | `isProperColouring_halfLift` | `division_operator` (Nat) | Same as 5: `N / 2` is the correct floor, and `halfLift`'s division is guarded. No distortion. |
| 8 | `isProperColouring_halfLift` | `nat_truncating_sub` | Same as 6: `k − 1` under `1 ≤ k`. No distortion. |
| 9 | `scaledClique` | `division_operator` (Nat) | `Icc 1 (n / 2^k)` filtered by `Prime` gives exactly the primes `p` with `2^k p ≤ n`. When `n < 2^k` the range is empty and the set is `{2^k}`, but the spec theorem then requires `2^k ≤ n`. No distortion. |
| 10 | `scaledClique_spec` | `division_operator` (Nat) | `π(n / 2^k)` in the cardinality uses the same floor as the construction and as `deadline`, so it is consistent. No distortion. |

**Verdict on the footguns:** none of the 10 silently weakens or distorts its
statement. Every Nat division either has a nonzero power-of-two divisor where
the floor is the intended meaning, or is guarded by divisibility. Every Nat
subtraction is protected by an explicit `1 ≤ k` hypothesis or by a minuend
`≥ 35`.

## 4. Other observations (not footguns)
- Colours are 0-indexed throughout. "Deadline `d`" means `d + 1` admissible
  colours, and that matches `|scaledClique| = π(⌊n/2^k⌋) + 1`.
- The colourings are total functions `ℕ → ℕ` and are constrained only on
  `[1, N]`. This is the standard encoding, and it does not weaken any of the
  existence or non-existence statements.
- `exists_isNested_iff` and `exists_isNestedPrefix_iff` exclude `k = 0`, where
  the answer is "for all `N`" (via `colourZero`). That exclusion is the honest
  scope of the threshold `35·2^k`.
- `colorable_8960` gives only an upper bound on `χ`. The matching lower bound
  is the separate theorem `scaledClique_spec`.
- Numeric sanity checks, all of which pass: `π(35) = 11`; `half_threshold` for
  `k = 1..60`; `threshold_cmp_three_pow` for `k = 0..300`;
  `deadline_add_two_pow_mul` for small `k, j, x`; `G_eq_bot` for `k ≤ 3`, with
  tightness for `k ≤ 5`. The script is `checks/sanity.py`. I did not attempt
  the finite search claims (`colorable_8960`, `exists_isNested_8959`,
  `not_exists_isNested_70`). A naive backtracking check at `N = 69/70, k = 1`
  exceeded a 60 s bound and was dropped. These are fidelity readings, not
  re-verifications.
