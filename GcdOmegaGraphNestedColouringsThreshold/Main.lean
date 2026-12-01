/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold.Basic
public import GcdOmegaGraphNestedColouringsThreshold.Obstruction
public import GcdOmegaGraphNestedColouringsThreshold.Certificates

/-!
# Main theorems: threshold `35 * 2^k` and online-colouring corollary

Assembles:
- `exists_isNested_iff` (Theorem (ii), list form);
- `exists_isNestedPrefix_iff` (Theorem (ii), prefix form);
- `no_online_optimal_colouring` (Corollary for `k ≥ 1`, self-contained via `colorable_8960`);
- `colourZero_online_optimal` (Corollary for `k = 0`).
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold

/-! ### Non-existence at `N = 35 * 2^k` for `k ≥ 1` (Lemma 3(b), `j = k - 1`) -/

private theorem not_exists_isNested_threshold (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ c, IsNested (35 * 2 ^ k) k c := by
  rintro ⟨c, hc⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
  have hM : 2 ^ j * 70 ≤ 35 * 2 ^ (1 + j) := by
    rw [pow_add, pow_one]
    omega
  exact not_exists_isNested_70
    ⟨fun x => c (2 ^ j * x), (isNested_dilate 70 (35 * 2 ^ (1 + j)) 1 j c hM).1 hc⟩

/-! ### Existence at `N = 35 * 2^k - 1` for all `k ≥ 1` -/

/-- `E(k)` for `1 ≤ k ≤ 8`: Lemma 3(a) with `j = 8 - k`, `M = 8959`. -/
private theorem exists_isNested_le_eight (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :
    ∃ c, IsNested (35 * 2 ^ k - 1) k c := by
  obtain ⟨c, hc⟩ := exists_isNested_8959
  have h8 : k + (8 - k) = 8 := by omega
  have hM : 2 ^ (8 - k) * (35 * 2 ^ k - 1) ≤ 8959 := by
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hc' : IsNested 8959 (k + (8 - k)) c := by
    rw [h8]
    exact hc
  exact ⟨fun x => c (2 ^ (8 - k) * x), (isNested_dilate _ 8959 k (8 - k) c hM).1 hc'⟩

private theorem exists_isNested_ge_eight :
    ∀ k : ℕ, 8 ≤ k → ∃ c, IsNested (35 * 2 ^ k - 1) k c := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact exists_isNested_8959
  | succ m hm ih =>
    obtain ⟨c', hc'⟩ := ih
    have hlt : 35 * 2 ^ (m + 1) - 1 < 3 ^ (m + 1) := by
      have h := threshold_lt_three_pow (m + 1) (by omega)
      omega
    have hhalf : (35 * 2 ^ (m + 1) - 1) / 2 = 35 * 2 ^ m - 1 := half_threshold (m + 1) (by omega)
    have h2 : 2 ≤ 35 * 2 ^ (m + 1) - 1 := by
      have := pow_pos (by decide : 0 < 2) (m + 1)
      omega
    refine ⟨halfLift c', isNested_halfLift _ (m + 1) c' (by omega) h2 hlt ?_⟩
    simpa only [hhalf, Nat.add_sub_cancel] using hc'

private theorem exists_isNested_sub_one (k : ℕ) (hk : 1 ≤ k) :
    ∃ c, IsNested (35 * 2 ^ k - 1) k c := by
  by_cases hle : k ≤ 8
  · exact exists_isNested_le_eight k hk hle
  · exact exists_isNested_ge_eight k (by omega)

/-! ### Theorem (ii), list form and prefix form -/

theorem exists_isNested_iff (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (∃ c, IsNested N k c) ↔ N < 35 * 2 ^ k := by
  have _ := hN
  constructor
  · rintro ⟨c, hc⟩
    by_contra hge
    exact not_exists_isNested_threshold k hk ⟨c, isNested_mono N (35 * 2 ^ k) k c (by omega) hc⟩
  · intro hlt
    obtain ⟨c, hc⟩ := exists_isNested_sub_one k hk
    exact ⟨c, isNested_mono (35 * 2 ^ k - 1) N k c (by omega) hc⟩

theorem exists_isNestedPrefix_iff (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    (∃ c, IsNestedPrefix N k c) ↔ N < 35 * 2 ^ k :=
  (exists_isNested_iff_exists_isNestedPrefix N k).symm.trans (exists_isNested_iff k N hk hN)

/-! ### Corollary: proper 12-colouring at `35 * 2^k` and online optimality -/

private theorem proper12_of_colorable (N k : ℕ) (h : (G N k).Colorable 12) :
    ∃ c : ℕ → ℕ, IsProperColouring N k c ∧ ∀ x : Vertices N, c x.1 < 12 := by
  classical
  obtain ⟨C⟩ := h
  let c : ℕ → ℕ := fun x => if hx : 1 ≤ x ∧ x ≤ N then (C ⟨x, hx⟩).1 else 0
  have hval : ∀ z : Vertices N, c z.1 = (C z).1 := by
    intro z
    have hz : 1 ≤ z.1 ∧ z.1 ≤ N := z.2
    simp [c, hz]
  refine ⟨c, ?_, ?_⟩
  · intro x y hadj heq
    rw [hval x, hval y] at heq
    exact C.valid hadj (Fin.ext heq)
  · intro x
    rw [hval x]
    exact (C x).2

private theorem colorable_of_proper (N k m : ℕ) (c : ℕ → ℕ)
    (hp : IsProperColouring N k c) (hlt : ∀ x : Vertices N, c x.1 < m) :
    (G N k).Colorable m :=
  ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x.1, hlt x⟩) fun {x y} hadj heq =>
    hp x y hadj (congrArg Fin.val heq)⟩

/-- `C(k)` for `1 ≤ k ≤ 8`: Lemma 3(a), proper version, with `j = 8 - k`. -/
private theorem proper12_le_eight (k : ℕ) (hk : 1 ≤ k) (hk8 : k ≤ 8) :
    ∃ c : ℕ → ℕ, IsProperColouring (35 * 2 ^ k) k c ∧
      ∀ x : Vertices (35 * 2 ^ k), c x.1 < 12 := by
  obtain ⟨c, hp, hlt⟩ := proper12_of_colorable 8960 8 colorable_8960
  have h8 : k + (8 - k) = 8 := by omega
  have hM : 2 ^ (8 - k) * (35 * 2 ^ k) ≤ 8960 := by
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hp' : IsProperColouring 8960 (k + (8 - k)) c := by
    rw [h8]
    exact hp
  exact ⟨fun x => c (2 ^ (8 - k) * x), (isNested_dilate _ 8960 k (8 - k) c hM).2 12 hp' hlt⟩

private theorem proper12_ge_eight :
    ∀ k : ℕ, 8 ≤ k →
      ∃ c : ℕ → ℕ, IsProperColouring (35 * 2 ^ k) k c ∧
        ∀ x : Vertices (35 * 2 ^ k), c x.1 < 12 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact proper12_of_colorable 8960 8 colorable_8960
  | succ m hm ih =>
    obtain ⟨c', hpc', hltc'⟩ := ih
    have hlt : 35 * 2 ^ (m + 1) < 3 ^ (m + 1) := threshold_lt_three_pow (m + 1) (by omega)
    have hhalf : (35 * 2 ^ (m + 1)) / 2 = 35 * 2 ^ m := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have h2 : 2 ≤ 35 * 2 ^ (m + 1) := by
      have := pow_pos (by decide : 0 < 2) (m + 1)
      omega
    have hstep := isProperColouring_halfLift (35 * 2 ^ (m + 1)) (m + 1) 12 c'
      (by omega) h2 hlt (by decide)
      (by simpa only [hhalf, Nat.add_sub_cancel] using hpc')
      (fun x => hltc' ⟨x.1, x.2.1, hhalf ▸ x.2.2⟩)
    exact ⟨halfLift c', hstep.1, hstep.2⟩

private theorem colorable_threshold (k : ℕ) (hk : 1 ≤ k) :
    (G (35 * 2 ^ k) k).Colorable 12 := by
  by_cases hle : k ≤ 8
  · obtain ⟨c, hp, hlt⟩ := proper12_le_eight k hk hle
    exact colorable_of_proper _ _ 12 c hp hlt
  · obtain ⟨c, hp, hlt⟩ := proper12_ge_eight k (by omega)
    exact colorable_of_proper _ _ 12 c hp hlt

private theorem colorable_deadline_succ (k n : ℕ) (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hnle : n ≤ 35 * 2 ^ k) :
    (G n k).Colorable (deadline k n + 1) := by
  by_cases hlt : n < 35 * 2 ^ k
  · obtain ⟨c, hc⟩ := (exists_isNested_iff k n hk hn1).mpr hlt
    refine colorable_of_proper n k (deadline k n + 1) c hc.1 fun x => ?_
    have h1 := hc.2 x
    have h2 := deadline_mono k x.2.2
    omega
  · have hEq : n = 35 * 2 ^ k := by omega
    subst hEq
    have hdl : deadline k (35 * 2 ^ k) = 11 := by
      simp only [deadline, Nat.mul_div_cancel _ (pow_pos (by decide : 0 < 2) k)]
      decide
    rw [hdl]
    exact colorable_threshold k hk

theorem no_online_optimal_colouring (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∃ c : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n →
      IsProperColouring n k c ∧
        ∀ m : ℕ, (G n k).Colorable m → ((Finset.Icc 1 n).image c).card ≤ m := by
  rintro ⟨c, hc⟩
  set N := 35 * 2 ^ k
  have hN1 : 1 ≤ N := Nat.mul_pos (by decide) (pow_pos (by decide) k)
  have hpref : IsNestedPrefix N k c := by
    refine ⟨(hc N hN1).1, fun n hn1 hnN => ?_⟩
    exact (hc n hn1).2 (deadline k n + 1) (colorable_deadline_succ k n hk hn1 hnN)
  have hlt : N < 35 * 2 ^ k := (exists_isNestedPrefix_iff k N hk hN1).mp ⟨c, hpref⟩
  exact lt_irrefl _ hlt

theorem colourZero_online_optimal (n : ℕ) (hn : 1 ≤ n) :
    IsProperColouring n 0 colourZero ∧
      ∀ m : ℕ, (G n 0).Colorable m → ((Finset.Icc 1 n).image colourZero).card ≤ m := by
  refine ⟨(colourZero_isNested n).1, fun m hm => ?_⟩
  obtain ⟨C⟩ := hm
  have hpref := (isNestedPrefix_of_isNested n 0 colourZero (colourZero_isNested n)).2 n hn le_rfl
  obtain ⟨hbnd, hadj, hcard⟩ := scaledClique_spec n 0 (by simpa using hn)
  have hdl : deadline 0 n + 1 = (scaledClique n 0).card := by
    rw [hcard]
    simp [deadline]
  rw [hdl] at hpref
  let f : ℕ → Fin m := fun x => if hx : 1 ≤ x ∧ x ≤ n then C ⟨x, hx⟩ else C ⟨1, le_rfl, hn⟩
  have hinj : Set.InjOn f (scaledClique n 0 : Set ℕ) := by
    intro x hx y hy heq
    have hx' := hbnd x hx
    have hy' := hbnd y hy
    simp only [f, dif_pos hx', dif_pos hy'] at heq
    by_contra hne
    have hneV : (⟨x, hx'⟩ : Vertices n) ≠ ⟨y, hy'⟩ := fun h => hne (congrArg Subtype.val h)
    exact C.valid ⟨hneV, hadj x hx y hy hne⟩ heq
  have hle : (scaledClique n 0).card ≤ m := by
    have hcard_img := Finset.card_image_of_injOn hinj
    have hsub : ((scaledClique n 0).image f).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa [hcard_img] using hsub
  exact hpref.trans hle

end GcdOmegaGraphNestedColouringsThreshold

end
