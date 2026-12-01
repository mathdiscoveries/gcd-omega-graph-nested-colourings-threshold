/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold.Basic

/-!
# Piece 3 (Lemma 2): The 17-vertex obstruction at `k = 1, N = 70`

Pure-kernel proof of `not_exists_isNested_70 : ¬ ∃ c, IsNested 70 1 c` via the
12-vertex forced clique `[2, 4, 6, 10, 14, 22, 26, 34, 38, 46, 58, 62]` and the
forcing chain `c(3) = 0`, `c(9) = 1`, `c(15) = 4`, `c(21) = 3`, leaving no
colour in `{0, …, 11}` for `70`.
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold

open ArithmeticFunction

private theorem adj_70_of_prime {x y p : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 70) (hy1 : 1 ≤ y) (hy2 : y ≤ 70)
    (hne : x ≠ y) (hg : Nat.gcd x y = p) (hp : p.Prime) :
    (G 70 1).Adj ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ :=
  ⟨fun h => hne (congrArg Subtype.val h), by rw [hg, cardFactors_apply_prime hp]⟩

private theorem col_ne {c : ℕ → ℕ} (h : IsNested 70 1 c) {x y p : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 70) (hy1 : 1 ≤ y) (hy2 : y ≤ 70)
    (hne : x ≠ y) (hg : Nat.gcd x y = p) (hp : p.Prime) :
    c x ≠ c y :=
  h.1 ⟨x, hx1, hx2⟩ ⟨y, hy1, hy2⟩ (adj_70_of_prime hx1 hx2 hy1 hy2 hne hg hp)

private theorem col_le {c : ℕ → ℕ} (h : IsNested 70 1 c) {x b : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 70) (hb : deadline 1 x = b) :
    c x ≤ b :=
  hb ▸ h.2 ⟨x, hx1, hx2⟩

private def clique12 : List ℕ := [2, 4, 6, 10, 14, 22, 26, 34, 38, 46, 58, 62]

private theorem clique12_bounds :
    ∀ i (hi : i < clique12.length), 1 ≤ clique12[i] ∧ clique12[i] ≤ 70 := by
  decide

private theorem clique12_gcd :
    ∀ i (hi : i < clique12.length) j (hj : j < clique12.length),
      i ≠ j → clique12[i] ≠ clique12[j] ∧ Nat.gcd clique12[i] clique12[j] = 2 := by
  decide

private theorem clique12_deadline :
    ∀ i (hi : i < clique12.length), deadline 1 clique12[i] = i := by
  decide

/-- Piece 3 (Lemma 2, obstruction at `k = 1`, `N = 70`). -/
theorem not_exists_isNested_70 : ¬ ∃ c, IsNested 70 1 c := by
  rintro ⟨c, hc⟩
  have hcl : ∀ i (hi : i < clique12.length), c clique12[i] = i := by
    refine forced_clique c clique12 ?_ ?_
    · intro i j hi hj hij
      have hbi := clique12_bounds i hi
      have hbj := clique12_bounds j hj
      have hg := clique12_gcd i hi j hj hij
      exact col_ne hc hbi.1 hbi.2 hbj.1 hbj.2 hg.1 hg.2 Nat.prime_two
    · intro i hi
      have hbi := clique12_bounds i hi
      exact col_le hc hbi.1 hbi.2 (clique12_deadline i hi)
  have hc2  : c 2  = 0  := hcl 0  (by decide)
  have hc4  : c 4  = 1  := hcl 1  (by decide)
  have hc6  : c 6  = 2  := hcl 2  (by decide)
  have hc10 : c 10 = 3  := hcl 3  (by decide)
  have hc14 : c 14 = 4  := hcl 4  (by decide)
  have hc22 : c 22 = 5  := hcl 5  (by decide)
  have hc26 : c 26 = 6  := hcl 6  (by decide)
  have hc34 : c 34 = 7  := hcl 7  (by decide)
  have hc38 : c 38 = 8  := hcl 8  (by decide)
  have hc46 : c 46 = 9  := hcl 9  (by decide)
  have hc58 : c 58 = 10 := hcl 10 (by decide)
  have hc62 : c 62 = 11 := hcl 11 (by decide)
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  -- c(3) = 0
  have h3le : c 3 ≤ 0 := col_le hc (by decide) (by decide) (by decide)
  have hc3 : c 3 = 0 := by omega
  -- c(9) = 1
  have h9le : c 9 ≤ 2 := col_le hc (by decide) (by decide) (by decide)
  have h9_3 : c 9 ≠ c 3 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h9_6 : c 9 ≠ c 6 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have hc9 : c 9 = 1 := by omega
  -- c(15) = 4
  have h15le : c 15 ≤ 4 := col_le hc (by decide) (by decide) (by decide)
  have h15_3  : c 15 ≠ c 3  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h15_9  : c 15 ≠ c 9  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h15_6  : c 15 ≠ c 6  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h15_10 : c 15 ≠ c 10 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp5
  have hc15 : c 15 = 4 := by omega
  -- c(21) = 3
  have h21le : c 21 ≤ 4 := col_le hc (by decide) (by decide) (by decide)
  have h21_3  : c 21 ≠ c 3  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h21_9  : c 21 ≠ c 9  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h21_6  : c 21 ≠ c 6  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3
  have h21_14 : c 21 ≠ c 14 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp7
  have hc21 : c 21 = 3 := by omega
  -- c(70) <= 11 sees all 12 colours 0..11
  have h70le : c 70 ≤ 11 := col_le hc (by decide) (by decide) (by decide)
  have h70_2  : c 70 ≠ c 2  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_4  : c 70 ≠ c 4  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_6  : c 70 ≠ c 6  := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_21 : c 70 ≠ c 21 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp7
  have h70_15 : c 70 ≠ c 15 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp5
  have h70_22 : c 70 ≠ c 22 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_26 : c 70 ≠ c 26 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_34 : c 70 ≠ c 34 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_38 : c 70 ≠ c 38 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_46 : c 70 ≠ c 46 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_58 : c 70 ≠ c 58 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  have h70_62 : c 70 ≠ c 62 := col_ne hc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp2
  omega

end GcdOmegaGraphNestedColouringsThreshold

end
