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
# Nested colourings of gcd-Omega graphs: core definitions

Verbatim copy of the definitions from `Challenge.lean`, imported by the proof
modules so the proof library never imports `Challenge.lean` (which contains
`sorry`).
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

end GcdOmegaGraphNestedColouringsThreshold

end
