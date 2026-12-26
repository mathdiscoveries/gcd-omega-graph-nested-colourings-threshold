/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Finset.Interval

/-!
# Nested colourings of gcd-Omega graphs: the threshold `35 * 2^k` (frozen Challenge)

Statements only; every proof here is `sorry`. The proof library does not import
this file: it imports `Defs.lean`, a verbatim copy of the definitions below, and
proves theorems of the same names and statements, which the gate compares with
these.

For `k ≥ 0` and `N ≥ 1`, `G_N^(k)` is the simple graph on `{1, …, N}` in which
distinct `x, y` are adjacent iff `Ω(gcd(x, y)) = k`, with `Ω` the number of
prime factors counted with multiplicity (`ArithmeticFunction.cardFactors`).
`lim_k(x) = π(⌊x / 2^k⌋)`.
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold

open ArithmeticFunction

/-- The vertex set `{1, …, n}`, as a subtype of `ℕ`. -/
abbrev Vertices (n : ℕ) : Type := Set.Icc 1 n

/-- `G_n^(k)`: "the simple graph on `{1,…,n}` in which distinct `x,y` are
adjacent exactly when `Ω(gcd(x,y)) = k`." `Ω` is `cardFactors` (with
multiplicity). -/
def G (n k : ℕ) : SimpleGraph (Vertices n) where
  Adj x y := x ≠ y ∧ cardFactors (Nat.gcd x.1 y.1) = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, Nat.gcd_comm x.1 y.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The deadline "`lim_k(x) = π(⌊x/2^k⌋)`", with `π` = `Nat.primeCounting` and
the floor as natural-number division. -/
def deadline (k x : ℕ) : ℕ := Nat.primeCounting (x / 2 ^ k)

/-- `c : ℕ → ℕ` is a proper colouring of `G_N^(k)`: adjacent vertices get
different colours. Only the values of `c` on `{1, …, N}` matter. -/
def IsProperColouring (N k : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ x y : Vertices N, (G N k).Adj x y → c x.1 ≠ c y.1

/-- Nested colouring, list form: "proper and `c(x) ≤ lim_k(x)` for all
`x ≤ N`". -/
def IsNested (N k : ℕ) (c : ℕ → ℕ) : Prop :=
  IsProperColouring N k c ∧ ∀ x : Vertices N, c x.1 ≤ deadline k x.1

/-- Nested colouring, prefix form: "proper and for every `n ≤ N` the colours on
`{1..n}` number at most `lim_k(n) + 1`". -/
def IsNestedPrefix (N k : ℕ) (c : ℕ → ℕ) : Prop :=
  IsProperColouring N k c ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ((Finset.Icc 1 n).image c).card ≤ deadline k n + 1

/-- The `k = 0` colouring: "`c(1) = 0`, `c(x) = π(minFac x)` for `x ≥ 2`". -/
def colourZero (x : ℕ) : ℕ := if x = 1 then 0 else Nat.primeCounting x.minFac

/-- The scaled clique "`{2^k} ∪ {2^k p : p prime, 2^k p ≤ n}`". -/
def scaledClique (n k : ℕ) : Finset ℕ :=
  insert (2 ^ k) (((Finset.Icc 1 (n / 2 ^ k)).filter Nat.Prime).image (2 ^ k * ·))

/-- The halving lift of Lemma 4: "`c(x) = c'(x/2)` for even `x ≤ N`,
`c(x) = 0` for odd `x ≤ N`". There is no activity guard: every even `x` takes
`c'(x/2)`. -/
def halfLift (c' : ℕ → ℕ) (x : ℕ) : ℕ :=
  if 2 ∣ x then c' (x / 2) else 0

/-! ## Main results -/

/-- "These are equivalent (relabel by first appearance; `lim_k`
nondecreasing)": the list form implies the prefix form for the same colouring. -/
theorem isNestedPrefix_of_isNested (N k : ℕ) (c : ℕ → ℕ) (h : IsNested N k c) :
    IsNestedPrefix N k c := by
  sorry

/-- "These are equivalent (relabel by first appearance; `lim_k` nondecreasing)":
a list-form nested colouring exists iff a prefix-form one does. -/
theorem exists_isNested_iff_exists_isNestedPrefix (N k : ℕ) :
    (∃ c, IsNested N k c) ↔ ∃ c, IsNestedPrefix N k c := by
  sorry

/-- Theorem (i): "`k = 0`: `c(1) = 0`, `c(x) = π(minFac x)` for `x ≥ 2` is nested
for every `N`". -/
theorem colourZero_isNested (N : ℕ) : IsNested N 0 colourZero := by
  sorry

/-- Theorem (ii): "for `k ≥ 1`, nested colouring of `G_N^(k)` exists iff
`N < 35 * 2^k`" (list form, `N ≥ 1`). -/
theorem exists_isNested_iff (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (∃ c, IsNested N k c) ↔ N < 35 * 2 ^ k := by
  sorry

/-- Theorem (ii) in prefix form. -/
theorem exists_isNestedPrefix_iff (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (∃ c, IsNestedPrefix N k c) ↔ N < 35 * 2 ^ k := by
  sorry

/-- Corollary (`k ≥ 1`): "for `k ≥ 1` no `c : ℕ → ℕ` is, for every `n ≥ 1`, a
proper colouring of `G_n^(k)` using at most `m` colours on `{1..n}` whenever
`G_n^(k)` is `m`-colourable." -/
theorem no_online_optimal_colouring (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n →
      IsProperColouring n k c ∧
        ∀ m : ℕ, (G n k).Colorable m → ((Finset.Icc 1 n).image c).card ≤ m := by
  sorry

/-- Corollary (`k = 0`): the `k = 0` colouring `colourZero` is, for every
`n ≥ 1`, a proper colouring of `G_n^(0)` using at most `m` colours on `{1..n}`
whenever `G_n^(0)` is `m`-colourable. -/
theorem colourZero_online_optimal (n : ℕ) (hn : 1 ≤ n) :
    IsProperColouring n 0 colourZero ∧
      ∀ m : ℕ, (G n 0).Colorable m → ((Finset.Icc 1 n).image colourZero).card ≤ m := by
  sorry

/-! ## Proof pieces -/

/-- Piece 1 (clique bound): "for `n ≥ 2^k`,
`{2^k} ∪ {2^k p : p prime, 2^k p ≤ n}` is a clique (gcd = `2^k`) of size
`π(n/2^k) + 1`". -/
theorem scaledClique_spec (n k : ℕ) (h : 2 ^ k ≤ n) :
    (∀ x ∈ scaledClique n k, 1 ≤ x ∧ x ≤ n) ∧
    (∀ x ∈ scaledClique n k, ∀ y ∈ scaledClique n k, x ≠ y →
      cardFactors (Nat.gcd x y) = k) ∧
    (scaledClique n k).card = Nat.primeCounting (n / 2 ^ k) + 1 := by
  sorry

/-- Piece 1: "For `n < 2^k` the graph is edgeless" (here for `n < 2 * 2^k`,
which contains it). -/
theorem G_eq_bot (n k : ℕ) (h : n < 2 * 2 ^ k) : G n k = ⊥ := by
  sorry

/-- Piece 2 (Lemma 1, forced clique): "clique `v_0..v_m` with `c(v_i) ≤ i`
forces `c(v_i) = i`". Stated for any list whose entries have pairwise distinct
colours. -/
theorem forced_clique (c : ℕ → ℕ) (v : List ℕ)
    (hdist : ∀ i j (hi : i < v.length) (hj : j < v.length), i ≠ j → c v[i] ≠ c v[j])
    (hle : ∀ i (hi : i < v.length), c v[i] ≤ i) :
    ∀ i (hi : i < v.length), c v[i] = i := by
  sorry

/-- Piece 3 (Lemma 2, obstruction at `k = 1`, `N = 70`). -/
theorem not_exists_isNested_70 : ¬ ∃ c, IsNested 70 1 c := by
  sorry

/-- Piece 4 (Lemma 3, dilation): "Let `j ≥ 0`. For `x, y ≥ 1`,
`gcd(2^j x, 2^j y) = 2^j gcd(x, y)`, so
`Ω(gcd(2^j x, 2^j y)) = j + Ω(gcd(x, y))`". -/
theorem cardFactors_gcd_two_pow_mul (j x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Nat.gcd (2 ^ j * x) (2 ^ j * y) = 2 ^ j * Nat.gcd x y ∧
      cardFactors (Nat.gcd (2 ^ j * x) (2 ^ j * y)) = j + cardFactors (Nat.gcd x y) := by
  sorry

/-- Piece 4 (Lemma 3, deadline scaling): "`lim_(k+j)(2^j x) = lim_k(x)`" for
every `j ≥ 0`. -/
theorem deadline_add_two_pow_mul (k j x : ℕ) :
    deadline (k + j) (2 ^ j * x) = deadline k x := by
  sorry

/-- Piece 4 (Lemma 3(a), restriction): "If `c` is a nested colouring of
`G_M^(k+j)` and `2^j N ≤ M`, then `x ↦ c(2^j x)` is a nested colouring of
`G_N^(k)`. The same holds with 'proper colouring with colours in
`{0, …, m - 1}`' in place of 'nested'." -/
theorem isNested_dilate (N M k j : ℕ) (c : ℕ → ℕ) (hM : 2 ^ j * N ≤ M) :
    (IsNested M (k + j) c → IsNested N k (fun x => c (2 ^ j * x))) ∧
      ∀ m : ℕ, IsProperColouring M (k + j) c → (∀ x : Vertices M, c x.1 < m) →
        IsProperColouring N k (fun x => c (2 ^ j * x)) ∧
          ∀ x : Vertices N, c (2 ^ j * x.1) < m := by
  sorry

/-- Piece 5 (prefix monotonicity): "nested on `{1..N}` restricts to `{1..N'}`
for `N' ≤ N`". -/
theorem isNested_mono (N N' k : ℕ) (c : ℕ → ℕ) (hN : N' ≤ N) (h : IsNested N k c) :
    IsNested N' k c := by
  sorry

/-- Piece 6 (Lemma 4, halving): "Let `k ≥ 1` and `2 ≤ N < 3^k`. If
`G_(⌊N/2⌋)^(k-1)` has a nested colouring `c'`, then `c(x) = c'(x/2)` for even
`x ≤ N`, `c(x) = 0` for odd `x ≤ N` is a nested colouring of `G_N^(k)`." -/
theorem isNested_halfLift (N k : ℕ) (c' : ℕ → ℕ) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hN : N < 3 ^ k) (h : IsNested (N / 2) (k - 1) c') :
    IsNested N k (halfLift c') := by
  sorry

/-- Piece 6 (Lemma 4, proper `m`-colouring form): "The same holds with 'proper
colouring with colours in `{0, …, m - 1}`' (`m ≥ 1`) in place of 'nested'." -/
theorem isProperColouring_halfLift (N k m : ℕ) (c' : ℕ → ℕ) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hN : N < 3 ^ k) (hm : 1 ≤ m) (h : IsProperColouring (N / 2) (k - 1) c')
    (hlt : ∀ x : Vertices (N / 2), c' x.1 < m) :
    IsProperColouring N k (halfLift c') ∧ ∀ x : Vertices N, halfLift c' x.1 < m := by
  sorry

/-- Piece 7 (Lemma 5): "`35 * 2^k < 3^k` for every `k ≥ 9`, and
`35 * 2^k > 3^k` for `0 ≤ k ≤ 8`". -/
theorem threshold_cmp_three_pow (k : ℕ) :
    (9 ≤ k → 35 * 2 ^ k < 3 ^ k) ∧ (k ≤ 8 → 3 ^ k < 35 * 2 ^ k) := by
  sorry

/-- Piece 7: "`floor((35*2^k - 1)/2) = 35*2^(k-1) - 1`" (for `k ≥ 1`). -/
theorem half_threshold (k : ℕ) (hk : 1 ≤ k) :
    (35 * 2 ^ k - 1) / 2 = 35 * 2 ^ (k - 1) - 1 := by
  sorry

/-- Piece 8 (certificate): a nested colouring of `G_8959^(8)` exists. -/
theorem exists_isNested_8959 : ∃ c, IsNested 8959 8 c := by
  sorry

/-- Certificate for the corollary: `G_8960^(8)` has a proper 12-colouring. -/
theorem colorable_8960 : (G 8960 8).Colorable 12 := by
  sorry

end GcdOmegaGraphNestedColouringsThreshold

end
