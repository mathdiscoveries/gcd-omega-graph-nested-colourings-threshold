/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold

/-!
# Sanity checks on `GcdOmegaGraphNestedColouringsThreshold`

Affirmative + negative tests for every non-`Sort` definition in `Challenge.lean`
(`G`, `deadline`, `IsProperColouring`, `IsNested`, `IsNestedPrefix`, `colourZero`,
`scaledClique`, `halfLift`) and exact kernel-bound hypothesis-satisfiability witnesses (`∃ ..., True`)
for every hypothesis-bearing theorem in `Challenge.lean`, plus witnesses for the
antecedents that sit inside the conclusions of `isNested_dilate` and
`threshold_cmp_three_pow`, strictly using `{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold.Sanity

open ArithmeticFunction

/-! ### `G`: affirmative and negative edge tests -/

/-- `4 ~ 8` in `G_8^(2)` because `gcd(4, 8) = 4 = 2^2` has `Ω = 2`. -/
theorem repeated_factor_edge :
    (G 8 2).Adj ⟨4, by decide⟩ ⟨8, by decide⟩ := by
  have h4 : cardFactors 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, cardFactors_apply_prime_pow Nat.prime_two]
  exact ⟨by decide, h4⟩

/-- `4 ≁ 8` in `G_8^(1)`: `Ω` counts with multiplicity, not distinct primes. -/
theorem repeated_factor_not_one :
    ¬ (G 8 1).Adj ⟨4, by decide⟩ ⟨8, by decide⟩ := by
  have h4 : cardFactors 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, cardFactors_apply_prime_pow Nat.prime_two]
  exact fun h => (by decide : (2 : ℕ) ≠ 1) (h4.symm.trans h.2)

/-- `2 ~ 3` in `G_3^(0)` (coprime graph). -/
theorem coprime_edge :
    (G 3 0).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ :=
  ⟨by decide, cardFactors_one⟩

/-- Looplessness. -/
theorem no_loop : ¬ (G 1 0).Adj ⟨1, by decide⟩ ⟨1, by decide⟩ :=
  fun h => h.1 rfl

/-- Non-edge `70 ≁ 10` in `G_70^(1)` (`gcd(70, 10) = 10`, `Ω(10) = 2`). -/
theorem nonedge_70_10 :
    ¬ (G 70 1).Adj ⟨70, by decide⟩ ⟨10, by decide⟩ := by
  have h10 : cardFactors 10 = 2 := by
    rw [show (10 : ℕ) = 2 * 5 by decide,
      cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime Nat.prime_two,
      cardFactors_apply_prime (by decide : Nat.Prime 5)]
  exact fun h => (by decide : (2 : ℕ) ≠ 1) (h10.symm.trans h.2)

/-- Non-edge `70 ≁ 14` in `G_70^(1)` (`gcd(70, 14) = 14`, `Ω(14) = 2`). -/
theorem nonedge_70_14 :
    ¬ (G 70 1).Adj ⟨70, by decide⟩ ⟨14, by decide⟩ := by
  have h14 : cardFactors 14 = 2 := by
    rw [show (14 : ℕ) = 2 * 7 by decide,
      cardFactors_mul (by decide) (by decide),
      cardFactors_apply_prime Nat.prime_two,
      cardFactors_apply_prime (by decide : Nat.Prime 7)]
  exact fun h => (by decide : (2 : ℕ) ≠ 1) (h14.symm.trans h.2)

/-- Edge `70 ~ 15` in `G_70^(1)` (`gcd(70, 15) = 5`). -/
theorem edge_70_15 :
    (G 70 1).Adj ⟨70, by decide⟩ ⟨15, by decide⟩ :=
  ⟨by decide, cardFactors_apply_prime (by decide : Nat.Prime 5)⟩

/-- Edge `70 ~ 21` in `G_70^(1)` (`gcd(70, 21) = 7`). -/
theorem edge_70_21 :
    (G 70 1).Adj ⟨70, by decide⟩ ⟨21, by decide⟩ :=
  ⟨by decide, cardFactors_apply_prime (by decide : Nat.Prime 7)⟩

/-! ### `deadline`: affirmative and negative tests -/

/-- Deadline check: `lim_1(70) = π(35) = 11`. -/
theorem deadline_1_70 : deadline 1 70 = 11 := by decide

/-- Negative deadline check: `lim_1(70) ≠ 10`. -/
theorem deadline_1_70_ne : deadline 1 70 ≠ 10 := by decide

/-- Deadline scaling instance (`k = 1`, `j = 1`, `x = 6`), checked by evaluation:
`lim_2(12) = π(3) = lim_1(6)`. -/
theorem deadline_scaling_ex : deadline (1 + 1) (2 ^ 1 * 6) = deadline 1 6 := by decide

/-- Refutes the variant without the `+ j` shift: `lim_1(12) = π(6) = 3` but
`lim_1(6) = π(3) = 2`. -/
theorem deadline_scaling_needs_shift : deadline 1 (2 ^ 1 * 6) ≠ deadline 1 6 := by decide

/-! ### `IsProperColouring`: affirmative and negative tests -/

/-- `x ↦ x - 1` is a proper colouring of `G_2^(0)`. -/
theorem isProperColouring_ex : IsProperColouring 2 0 (fun x => x - 1) := by
  intro x y ⟨hne, _⟩ heq
  dsimp only at heq
  exact hne (Subtype.ext (by have := x.2.1; have := y.2.1; omega))

/-- Constant `0` is not a proper colouring of `G_3^(0)` (`2 ~ 3`). -/
theorem not_isProperColouring_const : ¬ IsProperColouring 3 0 (fun _ => 0) :=
  fun h => h ⟨2, by decide⟩ ⟨3, by decide⟩ coprime_edge rfl

/-! ### `IsNested`: affirmative and negative tests -/

/-- `x ↦ x - 1` is nested on `G_2^(0)`. -/
theorem isNested_ex : IsNested 2 0 (fun x => x - 1) := by
  refine ⟨isProperColouring_ex, fun x => ?_⟩
  have hx : x.1 = 1 ∨ x.1 = 2 := by have := x.2.1; have := x.2.2; omega
  rcases hx with h | h
  · rw [h]; decide
  · rw [h]; decide

/-- Constant `2` violates the deadline at `x = 1` (`lim_0(1) = 0`). -/
theorem not_isNested_exceeds : ¬ IsNested 2 0 (fun _ => 2) := by
  intro h
  have h1 := h.2 ⟨1, by decide⟩
  dsimp only at h1
  have hd : deadline 0 1 = 0 := by decide
  rw [hd] at h1
  omega

/-! ### `IsNestedPrefix`: affirmative and negative tests -/

/-- `x ↦ x - 1` is prefix-nested on `G_2^(0)`. -/
theorem isNestedPrefix_ex : IsNestedPrefix 2 0 (fun x => x - 1) := by
  refine ⟨isProperColouring_ex, fun n hn1 hn2 => ?_⟩
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl <;> decide

/-- Constant `0` is not prefix-nested on `G_3^(0)`. -/
theorem not_isNestedPrefix_const : ¬ IsNestedPrefix 3 0 (fun _ => 0) :=
  fun h => not_isProperColouring_const h.1

/-! ### `colourZero`: affirmative and negative tests -/

/-- `colourZero 1 = 0` and `colourZero 6 = π(2) = 1`. -/
theorem colourZero_values : colourZero 1 = 0 ∧ colourZero 6 = 1 := by decide

/-- Negative test: `colourZero 6 ≠ 0`. -/
theorem colourZero_six_ne : colourZero 6 ≠ 0 := by decide

/-! ### `scaledClique`: affirmative and negative tests -/

/-- Clique size at `(n = 6, k = 1)`: `{2, 4, 6}` has card `3 = π(3) + 1`. -/
theorem scaledClique_6_1 : (scaledClique 6 1).card = 3 := by decide

/-- Negative test: `1 ∉ scaledClique 6 1`. -/
theorem not_mem_scaledClique_6_1 : 1 ∉ scaledClique 6 1 := by decide

/-! ### `halfLift`: affirmative and negative tests -/

/-- Even vertex `2` lifts `c'(1) = 1`. -/
theorem halfLift_even : halfLift (fun x => x) 2 = 1 := by decide

/-- Odd vertex `3` is mapped to `0 ≠ 5`. -/
theorem halfLift_odd_ne : halfLift (fun _ => 5) 3 ≠ 5 := by decide

/-- No activity guard: the even vertex `22` (`Ω(22) = 2`, inactive at `k = 3`)
still takes `c'(11)`, as in Lemma 4. -/
theorem halfLift_even_inactive : halfLift (fun _ => 1) 22 = 1 := by decide

/-- Refutes the guarded lift on the same vertex: the value is not `0`. -/
theorem halfLift_even_inactive_ne_zero : halfLift (fun _ => 1) 22 ≠ 0 := by decide

/-! ### Exact kernel hypothesis-satisfiability witnesses (`∃ ..., True`) for `Challenge.lean` theorems -/

theorem isNestedPrefix_of_isNested_nonvacuous :
    ∃ (N : ℕ) (k : ℕ) (c : ℕ → ℕ) (_ : IsNested N k c), True :=
  ⟨2, 0, fun x => x - 1, isNested_ex, trivial⟩

theorem exists_isNested_iff_exists_isNestedPrefix_nonvacuous :
    ∃ (_N : ℕ) (_k : ℕ), True :=
  ⟨2, 0, trivial⟩

theorem colourZero_isNested_nonvacuous :
    ∃ (_N : ℕ), True :=
  ⟨2, trivial⟩

theorem exists_isNested_iff_nonvacuous :
    ∃ (k : ℕ) (N : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ N), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem exists_isNestedPrefix_iff_nonvacuous :
    ∃ (k : ℕ) (N : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ N), True :=
  ⟨1, 1, le_rfl, le_rfl, trivial⟩

theorem no_online_optimal_colouring_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem colourZero_online_optimal_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

theorem scaledClique_spec_nonvacuous :
    ∃ (n : ℕ) (k : ℕ) (_ : 2 ^ k ≤ n), True :=
  ⟨6, 1, by decide, trivial⟩

theorem G_eq_bot_nonvacuous :
    ∃ (n : ℕ) (k : ℕ) (_ : n < 2 * 2 ^ k), True :=
  ⟨3, 1, by decide, trivial⟩

theorem forced_clique_nonvacuous :
    ∃ (c : ℕ → ℕ) (v : List ℕ)
      (_ : ∀ (i j : ℕ) (hi : i < v.length) (hj : j < v.length), i ≠ j → c v[i] ≠ c v[j])
      (_ : ∀ (i : ℕ) (hi : i < v.length), c v[i] ≤ i)
      (i : ℕ) (_ : i < v.length), True := by
  refine ⟨fun x => if x = 2 then 0 else 1, [2, 4], ?_, ?_, 0, by decide, trivial⟩
  · intro i j hi hj hij
    have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
    have hj' : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> simp_all
  · intro i hi
    have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi' with rfl | rfl <;> simp

theorem cardFactors_gcd_two_pow_mul_nonvacuous :
    ∃ (_j : ℕ) (x : ℕ) (y : ℕ) (_ : 1 ≤ x) (_ : 1 ≤ y), True :=
  ⟨2, 1, 1, le_rfl, le_rfl, trivial⟩

theorem deadline_add_two_pow_mul_nonvacuous :
    ∃ (_k : ℕ) (_j : ℕ) (_x : ℕ), True :=
  ⟨1, 2, 1, trivial⟩

/-- Below `2 * 2^k` the graph is edgeless, so every map is a proper colouring. -/
theorem isProperColouring_of_lt (N k : ℕ) (c : ℕ → ℕ) (h : N < 2 * 2 ^ k) :
    IsProperColouring N k c := by
  intro x y hadj
  rw [G_eq_bot N k h] at hadj
  simp at hadj

theorem isNested_dilate_nonvacuous :
    ∃ (N : ℕ) (M : ℕ) (_k : ℕ) (j : ℕ) (_c : ℕ → ℕ) (_ : 2 ^ j * N ≤ M), True :=
  ⟨1, 4, 0, 2, fun _ => 0, by decide, trivial⟩

/-- The nested-clause hypothesis of `isNested_dilate` is satisfiable with
`j = 2`: `0` is nested on `G_4^(2)`. -/
theorem isNested_dilate_nested_hyp_nonvacuous :
    ∃ (N : ℕ) (M : ℕ) (k : ℕ) (j : ℕ) (c : ℕ → ℕ) (_ : 2 ^ j * N ≤ M)
      (_ : IsNested M (k + j) c), True :=
  ⟨1, 4, 0, 2, fun _ => 0, by decide,
    ⟨isProperColouring_of_lt 4 (0 + 2) _ (by decide), fun _ => Nat.zero_le _⟩, trivial⟩

/-- The proper-clause hypotheses of `isNested_dilate` are satisfiable with
`j = 2`, `m = 1`. -/
theorem isNested_dilate_proper_hyp_nonvacuous :
    ∃ (N : ℕ) (M : ℕ) (k : ℕ) (j : ℕ) (c : ℕ → ℕ) (m : ℕ) (_ : 2 ^ j * N ≤ M)
      (_ : IsProperColouring M (k + j) c) (_ : ∀ x : Vertices M, c x.1 < m), True :=
  ⟨1, 4, 0, 2, fun _ => 0, 1, by decide, isProperColouring_of_lt 4 (0 + 2) _ (by decide),
    fun _ => Nat.zero_lt_one, trivial⟩

theorem isNested_mono_nonvacuous :
    ∃ (N : ℕ) (N' : ℕ) (k : ℕ) (c : ℕ → ℕ) (_ : N' ≤ N) (_ : IsNested N k c), True :=
  ⟨2, 1, 0, fun x => x - 1, by decide, isNested_ex, trivial⟩

/-- Witness at `N = 2`, `k = 1` (`2 ≤ 2 < 3`): `0` is nested on the edgeless
`G_1^(0)`. -/
theorem isNested_halfLift_nonvacuous :
    ∃ (N : ℕ) (k : ℕ) (c' : ℕ → ℕ) (_ : 1 ≤ k) (_ : 2 ≤ N) (_ : N < 3 ^ k)
      (_ : IsNested (N / 2) (k - 1) c'), True :=
  ⟨2, 1, fun _ => 0, le_rfl, le_rfl, by decide,
    ⟨isProperColouring_of_lt (2 / 2) (1 - 1) _ (by decide), fun _ => Nat.zero_le _⟩, trivial⟩

theorem isProperColouring_halfLift_nonvacuous :
    ∃ (N : ℕ) (k : ℕ) (m : ℕ) (c' : ℕ → ℕ) (_ : 1 ≤ k) (_ : 2 ≤ N) (_ : N < 3 ^ k) (_ : 1 ≤ m)
      (_ : IsProperColouring (N / 2) (k - 1) c')
      (_ : ∀ (x : Vertices (N / 2)), c' x.1 < m), True :=
  ⟨2, 1, 1, fun _ => 0, le_rfl, le_rfl, by decide, le_rfl,
    isProperColouring_of_lt (2 / 2) (1 - 1) _ (by decide), fun _ => Nat.zero_lt_one, trivial⟩

theorem threshold_cmp_three_pow_nonvacuous :
    ∃ (_k : ℕ), True :=
  ⟨9, trivial⟩

/-- Both antecedents of `threshold_cmp_three_pow` are satisfiable: `k = 9`
meets `9 ≤ k`. -/
theorem threshold_cmp_three_pow_upper_nonvacuous :
    ∃ (k : ℕ) (_ : 9 ≤ k), True :=
  ⟨9, le_rfl, trivial⟩

/-- `k = 8` meets `k ≤ 8`. -/
theorem threshold_cmp_three_pow_lower_nonvacuous :
    ∃ (k : ℕ) (_ : k ≤ 8), True :=
  ⟨8, le_rfl, trivial⟩

theorem half_threshold_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

end GcdOmegaGraphNestedColouringsThreshold.Sanity

end
