/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold.Defs

/-!
# General structural lemmas for `GcdOmegaGraphNestedColouringsThreshold`

Proves all general pieces from `Challenge.lean` in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, standard three axioms):
- list form implies prefix form for the same colouring (`isNestedPrefix_of_isNested`),
  and a list-form nested colouring exists iff a prefix-form one does
  (`exists_isNested_iff_exists_isNestedPrefix`);
- `k = 0` rule (`colourZero_isNested`);
- clique bound (`scaledClique_spec`) and edgeless range (`G_eq_bot`);
- forced clique (`forced_clique`);
- dilation for every `j ≥ 0` (`cardFactors_gcd_two_pow_mul`,
  `deadline_add_two_pow_mul`, `isNested_dilate`, with its proper
  `m`-colouring clause) and prefix monotonicity (`isNested_mono`);
- halving on the unguarded lift (`isNested_halfLift`,
  `isProperColouring_halfLift`);
- threshold arithmetic in both directions (`threshold_cmp_three_pow`,
  `half_threshold`).
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold

open ArithmeticFunction

/-! ### Arithmetic helpers -/

theorem pow_cardFactors_le {n m : ℕ} (hn : 1 ≤ n)
    (hm : ∀ q : ℕ, q.Prime → q ∣ n → m ≤ q) :
    m ^ cardFactors n ≤ n := by
  have hlist : ∀ l : List ℕ, (∀ q ∈ l, m ≤ q) → m ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons q qs ih =>
      intro hq
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hq q (by simp))
        (ih (fun r hr => hq r (List.mem_cons_of_mem _ hr)))
  rw [cardFactors_apply]
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList (by omega)
  calc
    m ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
      hlist n.primeFactorsList fun q hq =>
        hm q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)
    _ = n := hprod

theorem two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ cardFactors n ≤ n :=
  pow_cardFactors_le hn fun _ hq _ => hq.two_le

theorem three_pow_cardFactors_le_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n) :
    3 ^ cardFactors n ≤ n := by
  refine pow_cardFactors_le hn fun q hq hdvd => ?_
  have h2 : 2 ≤ q := hq.two_le
  have hne : q ≠ 2 := fun h => hodd (h ▸ hdvd)
  omega

theorem cardFactors_le_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    cardFactors d ≤ cardFactors n := by
  obtain ⟨m, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
  rw [cardFactors_mul hd0 hm0]
  omega

theorem gcd_le_half_of_ne {x y N : ℕ} (hx1 : 1 ≤ x) (hxN : x ≤ N)
    (hy1 : 1 ≤ y) (hyN : y ≤ N) (hne : x ≠ y) :
    Nat.gcd x y ≤ N / 2 := by
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left x y
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right x y
  have ha1 : 1 ≤ a := by
    by_contra h
    have : a = 0 := by omega
    rw [this, Nat.mul_zero] at ha
    omega
  have hb1 : 1 ≤ b := by
    by_contra h
    have : b = 0 := by omega
    rw [this, Nat.mul_zero] at hb
    omega
  have hab : a ≠ b := fun h => hne (ha.trans (by rw [h, ← hb]))
  have h2g : 2 * Nat.gcd x y ≤ N := by
    by_cases h : a < b
    · have hmul : Nat.gcd x y * 2 ≤ Nat.gcd x y * b := Nat.mul_le_mul_left _ (by omega)
      rw [← hb] at hmul
      omega
    · have hmul : Nat.gcd x y * 2 ≤ Nat.gcd x y * a := Nat.mul_le_mul_left _ (by omega)
      rw [← ha] at hmul
      omega
  omega

theorem deadline_mono (k : ℕ) : Monotone (deadline k) := by
  intro a b hab
  exact Nat.monotone_primeCounting (Nat.div_le_div_right hab)

theorem primeCounting_lt_of_prime {p q : ℕ} (hpq : p < q) (hq : q.Prime) :
    Nat.primeCounting p < Nat.primeCounting q := by
  change Nat.count Nat.Prime (p + 1) < Nat.count Nat.Prime (q + 1)
  have h1 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime q :=
    Nat.count_monotone Nat.Prime (by omega)
  have h2 : Nat.count Nat.Prime (q + 1) = Nat.count Nat.Prime q + 1 := by
    simp [Nat.count_succ, hq]
  omega

theorem primeCounting_inj_on_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : Nat.primeCounting p = Nat.primeCounting q) : p = q := by
  rcases lt_trichotomy p q with h | h | h
  · exact absurd heq (ne_of_lt (primeCounting_lt_of_prime h hq))
  · exact h
  · exact absurd heq (ne_of_gt (primeCounting_lt_of_prime h hp))

/-! ### List form implies prefix form, and existence is equivalent in the two forms -/

theorem isNestedPrefix_of_isNested (N k : ℕ) (c : ℕ → ℕ) (h : IsNested N k c) :
    IsNestedPrefix N k c := by
  refine ⟨h.1, fun n hn1 hnN => ?_⟩
  have hsub : (Finset.Icc 1 n).image c ⊆ Finset.range (deadline k n + 1) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    have hcx : c x ≤ deadline k x := h.2 ⟨x, hx.1, hx.2.trans hnN⟩
    have hdm : deadline k x ≤ deadline k n := deadline_mono k hx.2
    omega
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

theorem exists_isNested_iff_exists_isNestedPrefix (N k : ℕ) :
    (∃ c, IsNested N k c) ↔ ∃ c, IsNestedPrefix N k c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, isNestedPrefix_of_isNested N k c hc⟩
  · rintro ⟨c, hprop, hpref⟩
    classical
    -- First appearance of colour `c x` in `{1, ..., N}` (defaults to `0` if none).
    let firstPos : ℕ → ℕ := fun x =>
      if hne : ((Finset.Icc 1 N).filter (fun y => c y = c x)).Nonempty then
        ((Finset.Icc 1 N).filter (fun y => c y = c x)).min' hne
      else 0
    let c' : ℕ → ℕ := fun x => ((Finset.Icc 1 (firstPos x)).image c).card - 1
    have hfp_mem : ∀ {x : ℕ}, 1 ≤ x → x ≤ N →
        firstPos x ∈ (Finset.Icc 1 N).filter (fun y => c y = c x) := by
      intro x hx1 hxN
      have hne : ((Finset.Icc 1 N).filter (fun y => c y = c x)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, rfl⟩⟩
      simpa only [firstPos, hne, ↓reduceDIte] using Finset.min'_mem _ hne
    have hfp_le : ∀ {x y : ℕ}, 1 ≤ x → x ≤ N → 1 ≤ y → y ≤ N → c y = c x →
        firstPos x ≤ y := by
      intro x y hx1 hxN hy1 hyN hcy
      have hne : ((Finset.Icc 1 N).filter (fun z => c z = c x)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, rfl⟩⟩
      simpa only [firstPos, hne, ↓reduceDIte] using
        Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyN⟩, hcy⟩)
    have hfp_bounds : ∀ {x : ℕ}, 1 ≤ x → x ≤ N → 1 ≤ firstPos x ∧ firstPos x ≤ x := by
      intro x hx1 hxN
      have hm := Finset.mem_filter.mp (hfp_mem hx1 hxN)
      exact ⟨(Finset.mem_Icc.mp hm.1).1, hfp_le hx1 hxN hx1 hxN rfl⟩
    have hfp_strict : ∀ {x y : ℕ}, 1 ≤ x → x ≤ N → 1 ≤ y → y ≤ N →
        firstPos x < firstPos y → c' x < c' y := by
      intro x y hx1 hxN hy1 hyN hlt
      have hxb := hfp_bounds hx1 hxN
      have hyb := hfp_bounds hy1 hyN
      have hsub : (Finset.Icc 1 (firstPos x)).image c ⊆ (Finset.Icc 1 (firstPos y)).image c := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
        rw [Finset.mem_Icc] at hz
        exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz.1, by omega⟩, rfl⟩
      have hcy_mem : c y ∈ (Finset.Icc 1 (firstPos y)).image c := by
        have hm := Finset.mem_filter.mp (hfp_mem hy1 hyN)
        exact Finset.mem_image.mpr ⟨firstPos y, Finset.mem_Icc.mpr ⟨hyb.1, le_rfl⟩, hm.2⟩
      have hcy_not_mem : c y ∉ (Finset.Icc 1 (firstPos x)).image c := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hz, hcz⟩
        rw [Finset.mem_Icc] at hz
        have hle := hfp_le hy1 hyN hz.1 (by omega) hcz
        omega
      have hssub : (Finset.Icc 1 (firstPos x)).image c ⊂ (Finset.Icc 1 (firstPos y)).image c :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hcy_not_mem (heq ▸ hcy_mem)⟩
      have hcard_lt : ((Finset.Icc 1 (firstPos x)).image c).card <
          ((Finset.Icc 1 (firstPos y)).image c).card := Finset.card_lt_card hssub
      have hpos : 1 ≤ ((Finset.Icc 1 (firstPos x)).image c).card := by
        refine Finset.card_pos.mpr ⟨c 1, Finset.mem_image.mpr ⟨1, ?_, rfl⟩⟩
        exact Finset.mem_Icc.mpr ⟨le_rfl, hxb.1⟩
      dsimp only [c']
      omega
    refine ⟨c', ?_, ?_⟩
    · intro x y hadj
      have hne_c : c x.1 ≠ c y.1 := hprop x y hadj
      have hne_fp : firstPos x.1 ≠ firstPos y.1 := by
        intro heq
        have hx := (Finset.mem_filter.mp (hfp_mem x.2.1 x.2.2)).2
        have hy := (Finset.mem_filter.mp (hfp_mem y.2.1 y.2.2)).2
        exact hne_c (by rw [← hx, heq, hy])
      rcases lt_or_gt_of_ne hne_fp with h | h
      · exact ne_of_lt (hfp_strict x.2.1 x.2.2 y.2.1 y.2.2 h)
      · exact ne_of_gt (hfp_strict y.2.1 y.2.2 x.2.1 x.2.2 h)
    · intro x
      have hxb := hfp_bounds x.2.1 x.2.2
      have hcard_le : ((Finset.Icc 1 (firstPos x.1)).image c).card ≤
          ((Finset.Icc 1 x.1).image c).card := by
        refine Finset.card_le_card ?_
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
        rw [Finset.mem_Icc] at hz
        exact Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz.1, hz.2.trans hxb.2⟩, rfl⟩
      have hbx := hpref x.1 x.2.1 x.2.2
      dsimp only [c']
      omega

/-! ### Theorem (i): the `k = 0` rule -/

theorem colourZero_isNested (N : ℕ) : IsNested N 0 colourZero := by
  refine ⟨?_, ?_⟩
  · intro x y ⟨hne, hgcd⟩
    have hgpos : 1 ≤ Nat.gcd x.1 y.1 := Nat.gcd_pos_of_pos_left y.1 (by have := x.2.1; omega)
    have hcop : Nat.gcd x.1 y.1 = 1 := by
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp hgcd with h0 | h1
      · omega
      · exact h1
    intro heq
    by_cases hx1 : x.1 = 1 <;> by_cases hy1 : y.1 = 1
    · exact hne (Subtype.ext (hx1.trans hy1.symm))
    · simp only [colourZero, hx1, hy1, ite_true, ite_false] at heq
      have hpy : y.1.minFac.Prime := Nat.minFac_prime hy1
      have hge : 1 ≤ Nat.primeCounting y.1.minFac := by
        have h1 : Nat.primeCounting 2 ≤ Nat.primeCounting y.1.minFac :=
          Nat.monotone_primeCounting hpy.two_le
        have h2 : Nat.primeCounting 2 = 1 := by decide
        omega
      omega
    · simp only [colourZero, hx1, hy1, ite_true, ite_false] at heq
      have hpx : x.1.minFac.Prime := Nat.minFac_prime hx1
      have hge : 1 ≤ Nat.primeCounting x.1.minFac := by
        have h1 : Nat.primeCounting 2 ≤ Nat.primeCounting x.1.minFac :=
          Nat.monotone_primeCounting hpx.two_le
        have h2 : Nat.primeCounting 2 = 1 := by decide
        omega
      omega
    · simp only [colourZero, hx1, hy1, ite_false] at heq
      have hpx : x.1.minFac.Prime := Nat.minFac_prime hx1
      have hpy : y.1.minFac.Prime := Nat.minFac_prime hy1
      have hminEq : x.1.minFac = y.1.minFac := primeCounting_inj_on_primes hpx hpy heq
      have hdvd : x.1.minFac ∣ Nat.gcd x.1 y.1 :=
        Nat.dvd_gcd (Nat.minFac_dvd x.1) (hminEq ▸ Nat.minFac_dvd y.1)
      rw [hcop] at hdvd
      exact hpx.not_dvd_one hdvd
  · intro x
    simp only [colourZero, deadline, pow_zero, Nat.div_one]
    split_ifs with hx1
    · exact Nat.zero_le _
    · exact Nat.monotone_primeCounting (Nat.minFac_le (by have := x.2.1; omega))

/-! ### Piece 1: clique bound and edgeless range -/

private theorem card_filter_prime_Icc (m : ℕ) :
    ((Finset.Icc 1 m).filter Nat.Prime).card = Nat.primeCounting m := by
  have heq : (Finset.Icc 1 m).filter Nat.Prime = (Finset.range (m + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  rw [heq, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

theorem scaledClique_spec (n k : ℕ) (h : 2 ^ k ≤ n) :
    (∀ x ∈ scaledClique n k, 1 ≤ x ∧ x ≤ n) ∧
    (∀ x ∈ scaledClique n k, ∀ y ∈ scaledClique n k, x ≠ y →
      cardFactors (Nat.gcd x y) = k) ∧
    (scaledClique n k).card = Nat.primeCounting (n / 2 ^ k) + 1 := by
  have h2k_pos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  set S := ((Finset.Icc 1 (n / 2 ^ k)).filter Nat.Prime).image (2 ^ k * ·)
  have hnotmem : 2 ^ k ∉ S := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, hpeq⟩
    have hp1 : p = 1 := by
      have : 2 ^ k * p = 2 ^ k * 1 := by simpa using hpeq
      exact Nat.eq_of_mul_eq_mul_left h2k_pos this
    exact Nat.not_prime_one (hp1 ▸ (Finset.mem_filter.mp hp).2)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact ⟨h2k_pos, h⟩
    · rcases Finset.mem_image.mp hxS with ⟨p, hp, rfl⟩
      have hpIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hle : 2 ^ k * p ≤ n := by
        calc
          2 ^ k * p ≤ 2 ^ k * (n / 2 ^ k) := Nat.mul_le_mul_left _ hpIcc.2
          _ ≤ n := Nat.mul_div_le n (2 ^ k)
      exact ⟨Nat.mul_pos h2k_pos (by omega), hle⟩
  · intro x hx y hy hne
    have hg : Nat.gcd x y = 2 ^ k := by
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hne
      · rcases Finset.mem_image.mp hyS with ⟨q, _, rfl⟩
        exact Nat.gcd_eq_left (dvd_mul_right (2 ^ k) q)
      · rcases Finset.mem_image.mp hxS with ⟨p, _, rfl⟩
        rw [Nat.gcd_comm]
        exact Nat.gcd_eq_left (dvd_mul_right (2 ^ k) p)
      · rcases Finset.mem_image.mp hxS with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hyS with ⟨q, hq, rfl⟩
        have hp' : p.Prime := (Finset.mem_filter.mp hp).2
        have hq' : q.Prime := (Finset.mem_filter.mp hq).2
        have hpq : p ≠ q := fun heq => hne (by rw [heq])
        rw [Nat.gcd_mul_left, (Nat.coprime_primes hp' hq').mpr hpq, Nat.mul_one]
    rw [hg, cardFactors_apply_prime_pow Nat.prime_two]
  · simp only [scaledClique]
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (fun _ _ heq => Nat.eq_of_mul_eq_mul_left h2k_pos heq),
      card_filter_prime_Icc]

theorem G_eq_bot (n k : ℕ) (h : n < 2 * 2 ^ k) : G n k = ⊥ := by
  ext x y
  change (x ≠ y ∧ cardFactors (Nat.gcd x.1 y.1) = k) ↔ False
  refine iff_false_intro ?_
  rintro ⟨hne, hcf⟩
  have hg_pos : 1 ≤ Nat.gcd x.1 y.1 := Nat.gcd_pos_of_pos_left y.1 (by have := x.2.1; omega)
  have hlow : 2 ^ k ≤ Nat.gcd x.1 y.1 := hcf ▸ two_pow_cardFactors_le hg_pos
  have hhigh : Nat.gcd x.1 y.1 ≤ n / 2 :=
    gcd_le_half_of_ne x.2.1 x.2.2 y.2.1 y.2.2 (fun heq => hne (Subtype.ext heq))
  omega

/-! ### Piece 2: Lemma 1 (forced clique) -/

theorem forced_clique (c : ℕ → ℕ) (v : List ℕ)
    (hdist : ∀ i j (hi : i < v.length) (hj : j < v.length), i ≠ j → c v[i] ≠ c v[j])
    (hle : ∀ i (hi : i < v.length), c v[i] ≤ i) :
    ∀ i (hi : i < v.length), c v[i] = i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hci : c v[i] ≤ i := hle i hi
    by_contra hne
    have hlt : c v[i] < i := by omega
    have hj : c v[i] < v.length := lt_trans hlt hi
    have hcj : c v[c v[i]] = c v[i] := ih (c v[i]) hlt hj
    exact hdist (c v[i]) i hj hi (ne_of_lt hlt) hcj

/-! ### Piece 4: Lemma 3 (dilation) -/

/-- The `Ω` identity of `cardFactors_gcd_two_pow_mul` at `j = 1`, used by the halving
lemma. -/
theorem cardFactors_gcd_two_mul (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    cardFactors (Nat.gcd (2 * x) (2 * y)) = cardFactors (Nat.gcd x y) + 1 := by
  have _ := hy
  have hg : Nat.gcd x y ≠ 0 := (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx)).ne'
  rw [Nat.gcd_mul_left, cardFactors_mul (by decide) hg, cardFactors_apply_prime Nat.prime_two]
  omega

theorem cardFactors_gcd_two_pow_mul (j x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Nat.gcd (2 ^ j * x) (2 ^ j * y) = 2 ^ j * Nat.gcd x y ∧
      cardFactors (Nat.gcd (2 ^ j * x) (2 ^ j * y)) = j + cardFactors (Nat.gcd x y) := by
  have _ := hy
  have hg : Nat.gcd x y ≠ 0 := (Nat.gcd_pos_of_pos_left y hx).ne'
  have h2j : (2 : ℕ) ^ j ≠ 0 := pow_ne_zero j (by decide)
  refine ⟨Nat.gcd_mul_left (2 ^ j) x y, ?_⟩
  rw [Nat.gcd_mul_left, cardFactors_mul h2j hg, cardFactors_apply_prime_pow Nat.prime_two]

/-- The `j = 1` case of `deadline_add_two_pow_mul`, used by the halving
lemma. -/
theorem deadline_succ_two_mul (k x : ℕ) : deadline (k + 1) (2 * x) = deadline k x := by
  simp only [deadline, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]

theorem deadline_add_two_pow_mul (k j x : ℕ) :
    deadline (k + j) (2 ^ j * x) = deadline k x := by
  unfold deadline
  rw [pow_add, Nat.mul_comm (2 ^ k) (2 ^ j),
    Nat.mul_div_mul_left _ _ (pow_pos (by decide : 0 < 2) j)]

/-- `x ↦ 2^j x` maps `{1, …, N}` into `{1, …, M}` when `2^j N ≤ M`. -/
private theorem dilate_mem {N M j : ℕ} (hM : 2 ^ j * N ≤ M) (x : Vertices N) :
    1 ≤ 2 ^ j * x.1 ∧ 2 ^ j * x.1 ≤ M :=
  ⟨Nat.mul_pos (pow_pos (by decide) j) x.2.1, (Nat.mul_le_mul_left _ x.2.2).trans hM⟩

private theorem isProperColouring_dilate_pow (N M k j : ℕ) (c : ℕ → ℕ)
    (hM : 2 ^ j * N ≤ M) (h : IsProperColouring M (k + j) c) :
    IsProperColouring N k (fun x => c (2 ^ j * x)) := by
  intro x y ⟨hne, hcf⟩
  have hx := dilate_mem hM x
  have hy := dilate_mem hM y
  have h2j : 0 < 2 ^ j := pow_pos (by decide) j
  have hne' : (⟨2 ^ j * x.1, hx.1, hx.2⟩ : Vertices M) ≠ ⟨2 ^ j * y.1, hy.1, hy.2⟩ := by
    intro heq
    apply hne
    apply Subtype.ext
    have hval : 2 ^ j * x.1 = 2 ^ j * y.1 := congrArg Subtype.val heq
    exact Nat.eq_of_mul_eq_mul_left h2j hval
  have hcf' : cardFactors (Nat.gcd (2 ^ j * x.1) (2 ^ j * y.1)) = k + j := by
    rw [(cardFactors_gcd_two_pow_mul j x.1 y.1 x.2.1 y.2.1).2, hcf]
    omega
  exact h ⟨2 ^ j * x.1, hx.1, hx.2⟩ ⟨2 ^ j * y.1, hy.1, hy.2⟩ ⟨hne', hcf'⟩

theorem isNested_dilate (N M k j : ℕ) (c : ℕ → ℕ) (hM : 2 ^ j * N ≤ M) :
    (IsNested M (k + j) c → IsNested N k (fun x => c (2 ^ j * x))) ∧
      ∀ m : ℕ, IsProperColouring M (k + j) c → (∀ x : Vertices M, c x.1 < m) →
        IsProperColouring N k (fun x => c (2 ^ j * x)) ∧
          ∀ x : Vertices N, c (2 ^ j * x.1) < m := by
  refine ⟨fun h => ⟨isProperColouring_dilate_pow N M k j c hM h.1, fun x => ?_⟩,
    fun m hp hlt => ⟨isProperColouring_dilate_pow N M k j c hM hp, fun x => ?_⟩⟩
  · have hx := dilate_mem hM x
    have hle : c (2 ^ j * x.1) ≤ deadline (k + j) (2 ^ j * x.1) := h.2 ⟨2 ^ j * x.1, hx.1, hx.2⟩
    rw [deadline_add_two_pow_mul] at hle
    exact hle
  · have hx := dilate_mem hM x
    exact hlt ⟨2 ^ j * x.1, hx.1, hx.2⟩

/-! ### Piece 5: prefix monotonicity -/

theorem isNested_mono (N N' k : ℕ) (c : ℕ → ℕ) (hN : N' ≤ N) (h : IsNested N k c) :
    IsNested N' k c := by
  refine ⟨fun x y ⟨hne, hcf⟩ => ?_, fun x => h.2 ⟨x.1, x.2.1, x.2.2.trans hN⟩⟩
  let x' : Vertices N := ⟨x.1, x.2.1, x.2.2.trans hN⟩
  let y' : Vertices N := ⟨y.1, y.2.1, y.2.2.trans hN⟩
  refine h.1 x' y' ⟨fun heq => ?_, hcf⟩
  have hval : x'.1 = y'.1 := congrArg Subtype.val heq
  exact hne (Subtype.ext hval)

/-! ### Piece 6: Lemma 4 (halving) -/

private theorem even_and_active_of_adj {N k : ℕ} (hN : N < 3 ^ k)
    {x y : Vertices N} (hadj : (G N k).Adj x y) :
    (2 ∣ x.1 ∧ k ≤ cardFactors x.1) ∧ (2 ∣ y.1 ∧ k ≤ cardFactors y.1) := by
  have hxact : k ≤ cardFactors x.1 :=
    hadj.2 ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_left x.1 y.1) (by have := x.2.1; omega)
  have hyact : k ≤ cardFactors y.1 :=
    hadj.2 ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_right x.1 y.1) (by have := y.2.1; omega)
  have hxeven : 2 ∣ x.1 := by
    by_contra hodd
    have h3 := three_pow_cardFactors_le_of_odd x.2.1 hodd
    have h3k : 3 ^ k ≤ 3 ^ cardFactors x.1 := Nat.pow_le_pow_right (by decide) hxact
    have := x.2.2
    omega
  have hyeven : 2 ∣ y.1 := by
    by_contra hodd
    have h3 := three_pow_cardFactors_le_of_odd y.2.1 hodd
    have h3k : 3 ^ k ≤ 3 ^ cardFactors y.1 := Nat.pow_le_pow_right (by decide) hyact
    have := y.2.2
    omega
  exact ⟨⟨hxeven, hxact⟩, ⟨hyeven, hyact⟩⟩

private theorem isProperColouring_halfLift_core (N k : ℕ) (c' : ℕ → ℕ)
    (hk : 1 ≤ k) (hN : N < 3 ^ k) (h : IsProperColouring (N / 2) (k - 1) c') :
    IsProperColouring N k (halfLift c') := by
  intro x y hadj
  obtain ⟨hx, hy⟩ := even_and_active_of_adj hN hadj
  unfold halfLift
  rw [if_pos hx.1, if_pos hy.1]
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.1
  have ha1 : 1 ≤ a := by have := x.2.1; omega
  have hb1 : 1 ≤ b := by have := y.2.1; omega
  have haN : a ≤ N / 2 := by have := x.2.2; omega
  have hbN : b ≤ N / 2 := by have := y.2.2; omega
  have hax : x.1 / 2 = a := by omega
  have hby : y.1 / 2 = b := by omega
  rw [hax, hby]
  let xa : Vertices (N / 2) := ⟨a, ha1, haN⟩
  let yb : Vertices (N / 2) := ⟨b, hb1, hbN⟩
  have hne : xa ≠ yb := fun heq => hadj.1 (Subtype.ext (by
    have := congrArg Subtype.val heq
    dsimp [xa, yb] at this
    omega))
  have hcf : cardFactors (Nat.gcd xa.1 yb.1) = k - 1 := by
    have h2 := cardFactors_gcd_two_mul a b (by omega) (by omega)
    have hgcd : cardFactors (Nat.gcd (2 * a) (2 * b)) = k := by
      simpa [← ha, ← hb] using hadj.2
    dsimp [xa, yb]
    omega
  exact h xa yb ⟨hne, hcf⟩

theorem isNested_halfLift (N k : ℕ) (c' : ℕ → ℕ) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hN : N < 3 ^ k) (h : IsNested (N / 2) (k - 1) c') :
    IsNested N k (halfLift c') := by
  have _ := hN2
  refine ⟨isProperColouring_halfLift_core N k c' hk hN h.1, fun x => ?_⟩
  unfold halfLift
  split_ifs with hx
  · obtain ⟨a, ha⟩ := hx
    have ha1 : 1 ≤ a := by have := x.2.1; omega
    have haN : a ≤ N / 2 := by have := x.2.2; omega
    have hax : x.1 / 2 = a := by omega
    rw [hax]
    have hle := h.2 ⟨a, ha1, haN⟩
    have hdl : deadline k x.1 = deadline (k - 1) a := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [ha, hk', deadline_succ_two_mul]
    rw [hdl]
    exact hle
  · exact Nat.zero_le _

theorem isProperColouring_halfLift (N k m : ℕ) (c' : ℕ → ℕ) (hk : 1 ≤ k) (hN2 : 2 ≤ N)
    (hN : N < 3 ^ k) (hm : 1 ≤ m) (h : IsProperColouring (N / 2) (k - 1) c')
    (hlt : ∀ x : Vertices (N / 2), c' x.1 < m) :
    IsProperColouring N k (halfLift c') ∧ ∀ x : Vertices N, halfLift c' x.1 < m := by
  have _ := hN2
  refine ⟨isProperColouring_halfLift_core N k c' hk hN h, fun x => ?_⟩
  unfold halfLift
  split_ifs with hx
  · obtain ⟨a, ha⟩ := hx
    have ha1 : 1 ≤ a := by have := x.2.1; omega
    have haN : a ≤ N / 2 := by have := x.2.2; omega
    have hax : x.1 / 2 = a := by omega
    rw [hax]
    exact hlt ⟨a, ha1, haN⟩
  · omega

/-! ### Piece 7: threshold arithmetic -/

theorem threshold_lt_three_pow (k : ℕ) (hk : 9 ≤ k) : 35 * 2 ^ k < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ, pow_succ]
    omega

theorem threshold_cmp_three_pow (k : ℕ) :
    (9 ≤ k → 35 * 2 ^ k < 3 ^ k) ∧ (k ≤ 8 → 3 ^ k < 35 * 2 ^ k) := by
  refine ⟨threshold_lt_three_pow k, fun hk => ?_⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem half_threshold (k : ℕ) (hk : 1 ≤ k) :
    (35 * 2 ^ k - 1) / 2 = 35 * 2 ^ (k - 1) - 1 := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    have hpos : 1 ≤ 35 * 2 ^ m := Nat.mul_pos (by decide) (pow_pos (by decide) m)
    omega

end GcdOmegaGraphNestedColouringsThreshold

end
