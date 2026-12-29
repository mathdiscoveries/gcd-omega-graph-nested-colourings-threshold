/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GcdOmegaGraphNestedColouringsThreshold.Basic
public import GcdOmegaGraphNestedColouringsThreshold.CertData

/-!
# Pure-kernel verification of the `k = 8` certificates

Proves `exists_isNested_8959` and `colorable_8960` in pure-kernel Lean 4
(`0 sorry`, `0 native_decide`, standard three axioms):
1. `activeGenFrom 2 8960 8` yields 275 list entries with 163 distinct values.
   Induction on `k` proves that every active vertex (`x ∈ [1, 8960]` with
   `Ω(x) ≥ 8`) occurs. The direct recursion makes 144 calls including the initial one.
2. `isOmega8` tests `Ω(g) = 8` exactly on `1 ≤ g ≤ 4480` by stripping only the
   11 primes `≤ 31` (since `37 * 2^7 = 4736 > 4480`).
3. `decide +kernel` verifies active-vertex completeness, key uniqueness, and properness
   across all monochromatic pairs for both certificates, while checking distinct colour
   constraints for each role:
   - `nestedCert8959` checks vertex deadlines `c(x) ≤ deadline 8 x` (via `pi35`), proving
     the nested colouring `exists_isNested_8959`;
   - `proper12Cert8960` checks the fixed 12-colour palette (`c(x) < 12`, without per-vertex
     deadlines), supplying the separate endpoint proper-colouring bound `colorable_8960`
     used in the online-optimality corollary (`no_online_optimal_colouring`).
-/

@[expose] public section

set_option autoImplicit false

namespace GcdOmegaGraphNestedColouringsThreshold

open ArithmeticFunction

/-! ### Active-set generator and completeness proof -/

private def allPrimesLe70 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem mem_allPrimesLe70 {p : ℕ} (hp : p.Prime) (hle : p ≤ 70) :
    p ∈ allPrimesLe70 := by
  have hall : (List.range 71).all (fun q => !decide q.Prime || decide (q ∈ allPrimesLe70)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp only [hp, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
  exact hmem

private def activeGenFrom : ℕ → ℕ → ℕ → List ℕ
  | _, B, 0 => List.range' 1 B
  | minP, B, k + 1 =>
    (allPrimesLe70.filter (fun p => minP ≤ p ∧ p ^ (k + 1) ≤ B)).flatMap fun p =>
      (activeGenFrom p (B / p) k).map (p * ·)

private theorem mem_activeGenFrom : ∀ (k minP B x : ℕ),
    B ≤ 35 * 2 ^ k →
    1 ≤ x → x ≤ B → k ≤ cardFactors x →
    (∀ q, q.Prime → q ∣ x → minP ≤ q) →
    x ∈ activeGenFrom minP B k
  | 0, _, B, x, _, hx1, hxB, _, _ => by
    simp only [activeGenFrom, List.mem_range'_1]
    exact ⟨hx1, by omega⟩
  | k + 1, minP, B, x, hB, hx1, hxB, hk, hmin => by
    have hx_ne1 : x ≠ 1 := by
      intro h1
      rw [h1, cardFactors_one] at hk
      omega
    set p := x.minFac
    have hp : p.Prime := Nat.minFac_prime hx_ne1
    have hpdvd : p ∣ x := Nat.minFac_dvd x
    have hminP : minP ≤ p := hmin p hp hpdvd
    have hmin_x : ∀ q, q.Prime → q ∣ x → p ≤ q := fun q hq hqdvd =>
      Nat.minFac_le_of_dvd hq.two_le hqdvd
    have hppow : p ^ (k + 1) ≤ B := by
      have h1 : p ^ (k + 1) ≤ p ^ cardFactors x := Nat.pow_le_pow_right hp.one_lt.le hk
      have h2 : p ^ cardFactors x ≤ x := pow_cardFactors_le hx1 hmin_x
      exact (h1.trans h2).trans hxB
    have hp70 : p ≤ 70 := by
      by_contra hgt
      have hge71 : 71 ≤ p := by omega
      have h71pow : 71 * 2 ^ k ≤ p ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul hge71 (Nat.pow_le_pow_left (by omega) k)
      have hB2 : 35 * 2 ^ (k + 1) = 70 * 2 ^ k := by rw [pow_succ']; omega
      have hpowpos : 0 < 2 ^ k := pow_pos (by decide) k
      omega
    have hp_mem : p ∈ allPrimesLe70.filter (fun q => minP ≤ q ∧ q ^ (k + 1) ≤ B) := by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_allPrimesLe70 hp hp70, hminP, hppow⟩
    obtain ⟨y, hy⟩ := hpdvd
    have hy1 : 1 ≤ y := by
      by_contra h0
      have : y = 0 := by omega
      rw [this, Nat.mul_zero] at hy
      omega
    have hyB : y ≤ B / p := by
      exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm]; omega)
    have hBp : B / p ≤ 35 * 2 ^ k := by
      have h1 : B / p ≤ B / 2 := Nat.div_le_div_left hp.two_le (by decide)
      have h2 : B / 2 ≤ (35 * 2 ^ (k + 1)) / 2 := Nat.div_le_div_right hB
      have h3 : (35 * 2 ^ (k + 1)) / 2 = 35 * 2 ^ k := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      omega
    have hycf : k ≤ cardFactors y := by
      have hmul : cardFactors x = cardFactors p + cardFactors y := by
        rw [hy, cardFactors_mul hp.ne_zero (by omega)]
      rw [cardFactors_apply_prime hp] at hmul
      omega
    have hymin : ∀ q, q.Prime → q ∣ y → p ≤ q := fun q hq hqdvd =>
      hmin_x q hq (dvd_trans hqdvd ⟨p, by rw [Nat.mul_comm, hy]⟩)
    have hy_in : y ∈ activeGenFrom p (B / p) k :=
      mem_activeGenFrom k p (B / p) y hBp hy1 hyB hycf hymin
    simp only [activeGenFrom, List.mem_flatMap, List.mem_map]
    exact ⟨p, hp_mem, y, hy_in, hy.symm⟩

private theorem active_mem_activeGen8960 {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 8960) (hcf : 8 ≤ cardFactors x) :
    x ∈ activeGenFrom 2 8960 8 :=
  mem_activeGenFrom 8 2 8960 x (by decide) hx1 hx2 hcf fun _ hq _ => hq.two_le

/-! ### Fast exact `Ω(g) = 8` checker on `1 ≤ g ≤ 4480` -/

private def gcdPrimes8 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem gcdPrimes8_prime : ∀ p ∈ gcdPrimes8, p.Prime := by decide

private theorem mem_gcdPrimes8 {p : ℕ} (hp : p.Prime) (hle : p ≤ 36) :
    p ∈ gcdPrimes8 := by
  have hall : ∀ q ∈ Finset.range 37, q.Prime → q ∈ gcdPrimes8 := by decide
  exact hall p (Finset.mem_range.mpr (by omega)) hp

private def stripOne (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then
      let r := stripOne p fuel (n / p)
      (r.1 + 1, r.2)
    else (0, n)

private theorem stripOne_spec (p : ℕ) (hp : p.Prime) :
    ∀ (fuel n : ℕ), 1 ≤ n → n < p ^ fuel →
      let r := stripOne p fuel n
      1 ≤ r.2 ∧ r.2 ≤ n ∧ r.2 ∣ n ∧ ¬ (p ∣ r.2) ∧
        cardFactors n = r.1 + cardFactors r.2
  | 0, n, hn, hlt => by simp at hlt; omega
  | fuel + 1, n, hn, hlt => by
    simp only [stripOne]
    split_ifs with hmod
    · have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hdiv_lt : n / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
        exact hlt
      have ih := stripOne_spec p hp fuel (n / p) hdiv_pos hdiv_lt
      rcases ih with ⟨h1, h2, h3, h4, h5⟩
      have hn_eq : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
      refine ⟨h1, h2.trans (Nat.div_le_self n p),
        dvd_trans h3 ⟨p, by rw [Nat.mul_comm, hn_eq]⟩, h4, ?_⟩
      have hcf : cardFactors n = cardFactors p + cardFactors (n / p) := by
        conv_lhs => rw [← hn_eq]
        exact cardFactors_mul hp.ne_zero (by omega)
      rw [cardFactors_apply_prime hp, h5] at hcf
      dsimp only
      omega
    · refine ⟨hn, le_rfl, dvd_refl n, fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd), by simp⟩

private def stripList : List ℕ → ℕ → ℕ × ℕ
  | [], n => (0, n)
  | p :: ps, n =>
    let r1 := stripOne p 13 n
    let r2 := stripList ps r1.2
    (r1.1 + r2.1, r2.2)

private theorem stripList_spec : ∀ (ps : List ℕ) (n : ℕ),
    (∀ p ∈ ps, p.Prime) → 1 ≤ n → n ≤ 4480 →
    let r := stripList ps n
    1 ≤ r.2 ∧ r.2 ≤ n ∧ r.2 ∣ n ∧ (∀ p ∈ ps, ¬ (p ∣ r.2)) ∧
      cardFactors n = r.1 + cardFactors r.2
  | [], n, _, hn, _ => by
    simp only [stripList]
    exact ⟨hn, le_rfl, dvd_refl n, (fun _ h => nomatch h), by simp⟩
  | p :: ps, n, hps, hn, hle => by
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hlt : n < p ^ 13 := by
      have h2 : 2 ^ 13 ≤ p ^ 13 := Nat.pow_le_pow_left hp.two_le 13
      have h2val : 2 ^ 13 = 8192 := by decide
      omega
    have hr1 := stripOne_spec p hp 13 n hn hlt
    rcases hr1 with ⟨h1_pos, h1_le, h1_dvd, h1_ndvd, h1_cf⟩
    have hr2 := stripList_spec ps (stripOne p 13 n).2 hps' h1_pos (h1_le.trans hle)
    rcases hr2 with ⟨h2_pos, h2_le, h2_dvd, h2_ndvd, h2_cf⟩
    simp only [stripList]
    refine ⟨h2_pos, h2_le.trans h1_le, dvd_trans h2_dvd h1_dvd, ?_, by omega⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact fun hdvd => h1_ndvd (dvd_trans hdvd h2_dvd)
    · exact h2_ndvd q hq'

private def isOmega8 (g : ℕ) : Bool :=
  if g < 256 then false
  else
    let r := stripList gcdPrimes8 g
    r.1 == 8 && r.2 == 1

private theorem cardFactors_ne_eight_of_isOmega8_false {g : ℕ}
    (hg1 : 1 ≤ g) (hg2 : g ≤ 4480) (hf : isOmega8 g = false) :
    cardFactors g ≠ 8 := by
  intro h8
  have hge256 : 256 ≤ g := by
    have h := two_pow_cardFactors_le hg1
    rw [h8] at h
    exact h
  have hspec := stripList_spec gcdPrimes8 g gcdPrimes8_prime hg1 hg2
  rcases hspec with ⟨hrem1, _, hrem_dvd, hrem_ndvd, hcf_eq⟩
  have hrem_eq1 : (stripList gcdPrimes8 g).2 = 1 := by
    by_contra hne1
    set rem := (stripList gcdPrimes8 g).2
    set q := rem.minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hqdvd_rem : q ∣ rem := Nat.minFac_dvd rem
    have hqdvd_g : q ∣ g := dvd_trans hqdvd_rem hrem_dvd
    have hq_not_mem : q ∉ gcdPrimes8 := fun hm => hrem_ndvd q hm hqdvd_rem
    have hq_ge37 : 37 ≤ q := by
      by_contra hlt
      exact hq_not_mem (mem_gcdPrimes8 hq (by omega))
    obtain ⟨m, hm⟩ := hqdvd_g
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, Nat.mul_zero] at hm
      omega
    have hm_cf : cardFactors m = 7 := by
      have hmul : cardFactors g = cardFactors q + cardFactors m := by
        rw [hm, cardFactors_mul hq.ne_zero (by omega)]
      rw [h8, cardFactors_apply_prime hq] at hmul
      omega
    have hm_ge128 : 128 ≤ m := by
      have := two_pow_cardFactors_le hm1
      rw [hm_cf] at this
      exact this
    have : 37 * 128 ≤ g := hm ▸ Nat.mul_le_mul hq_ge37 hm_ge128
    omega
  have hcnt8 : (stripList gcdPrimes8 g).1 = 8 := by
    rw [hrem_eq1, cardFactors_one, Nat.add_zero] at hcf_eq
    omega
  have ht : isOmega8 g = true := by
    simp only [isOmega8, show ¬ g < 256 by omega, ite_false, hcnt8, hrem_eq1, beq_self_eq_true,
      Bool.and_self]
  rw [ht] at hf
  exact Bool.noConfusion hf

/-! ### Lookup and list-checker soundness -/

private def certLookup : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, v) :: rest, x => if x == k then v else certLookup rest x

private def checkCertPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, cx) :: rest =>
    rest.all (fun p => p.2 != cx || !isOmega8 (Nat.gcd x p.1)) && checkCertPairs rest

private theorem certLookup_eq_of_mem_nodup :
    ∀ {L : List (ℕ × ℕ)} {x c : ℕ},
      (L.map Prod.fst).Nodup → (x, c) ∈ L → certLookup L x = c
  | [], _, _, _, h => nomatch h
  | (k, v) :: rest, x, c, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [certLookup]
    rcases List.mem_cons.mp hmem with h1 | h2
    · injection h1 with hx hc
      subst hx; subst hc
      simp
    · have hxk : x ≠ k := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨(x, c), h2, rfl⟩)
      simp only [beq_eq_false_iff_ne.mpr hxk, Bool.false_eq_true, ite_false]
      exact certLookup_eq_of_mem_nodup hnd.2 h2

private theorem checkCertPairs_sound :
    ∀ {L : List (ℕ × ℕ)} {x cx y cy : ℕ},
      checkCertPairs L = true →
      (x, cx) ∈ L → (y, cy) ∈ L → x ≠ y → cx = cy →
      isOmega8 (Nat.gcd x y) = false
  | [], _, _, _, _, _, h, _, _, _ => nomatch h
  | (k, v) :: rest, x, cx, y, cy, hchk, hx, hy, hne, hceq => by
    simp only [checkCertPairs, Bool.and_eq_true, List.all_eq_true] at hchk
    rcases List.mem_cons.mp hx with hx1 | hx2 <;>
      rcases List.mem_cons.mp hy with hy1 | hy2
    · injection hx1 with hxk _; injection hy1 with hyk _
      exact absurd (hxk.trans hyk.symm) hne
    · injection hx1 with hxk hxc
      subst hxk; subst hxc
      have h := hchk.1 (y, cy) hy2
      simp only [hceq, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at h
      exact h
    · injection hy1 with hyk hyc
      subst hyk; subst hyc
      have h := hchk.1 (x, cx) hx2
      simp only [hceq, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at h
      rwa [Nat.gcd_comm]
    · exact checkCertPairs_sound hchk.2 hx2 hy2 hne hceq

private theorem exists_mem_of_mem_keys :
    ∀ {L : List (ℕ × ℕ)} {x : ℕ},
      (L.any fun p => p.1 == x) = true → ∃ c, (x, c) ∈ L
  | [], _, h => by simp at h
  | (k, v) :: rest, x, h => by
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrest
    · exact ⟨v, by simp⟩
    · rcases exists_mem_of_mem_keys hrest with ⟨c, hc⟩
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

private theorem certLookup_lt_of_all :
    ∀ {L : List (ℕ × ℕ)} {m : ℕ}, 1 ≤ m →
      L.all (fun p => p.2 < m) = true → ∀ x, certLookup L x < m
  | [], _, hm, _, _ => by simp only [certLookup]; omega
  | (k, v) :: rest, m, hm, hall, x => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [certLookup]
    split_ifs
    · exact hall.1
    · exact certLookup_lt_of_all hm hall.2 x

private def pi35 : List ℕ :=
  [0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11]

private theorem pi35_eq_primeCounting :
    ∀ n ∈ Finset.range 36, pi35.getD n 0 = Nat.primeCounting n := by
  decide

private theorem certLookup_le_deadline8 :
    ∀ {L : List (ℕ × ℕ)},
      L.all (fun p => p.1 ≤ 8959 ∧ p.2 ≤ pi35.getD (p.1 / 256) 0) = true →
      ∀ x, certLookup L x ≤ deadline 8 x
  | [], _, _ => by simp [certLookup]
  | (k, v) :: rest, hall, x => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [certLookup]
    split_ifs with hxk
    · have hEq : x = k := beq_iff_eq.mp hxk
      subst hEq
      have hdiv : x / 256 < 36 := by omega
      have hpi := pi35_eq_primeCounting (x / 256) (Finset.mem_range.mpr hdiv)
      have hdl : deadline 8 x = Nat.primeCounting (x / 256) := by
        simp [deadline]
      rw [hdl, ← hpi]
      exact hall.1.2
    · exact certLookup_le_deadline8 hall.2 x

/-! ### Kernel checks for `nestedCert8959` and `proper12Cert8960` -/

private def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

private theorem lt_of_mem_of_isStrictlySorted :
    ∀ {a : ℕ} {l : List ℕ}, isStrictlySorted (a :: l) = true → ∀ b ∈ l, a < b
  | _, [], _, _, h => nomatch h
  | a, c :: rest, hs, b, hmem => by
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact hs.1
    · exact lt_trans hs.1 (lt_of_mem_of_isStrictlySorted hs.2 b hrest)

private theorem nodup_of_isStrictlySorted :
    ∀ {l : List ℕ}, isStrictlySorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: c :: rest, hs => by
    have hlt := lt_of_mem_of_isStrictlySorted hs
    simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl a (hlt a hmem), nodup_of_isStrictlySorted hs.2⟩

private theorem nestedCert8959_nodup : (nestedCert8959.map Prod.fst).Nodup :=
  nodup_of_isStrictlySorted (by decide +kernel)

private theorem nestedCert8959_complete :
    (activeGenFrom 2 8960 8).all (fun x => x == 8960 || nestedCert8959.any (fun p => p.1 == x)) = true := by
  decide +kernel

private theorem nestedCert8959_deadlines :
    nestedCert8959.all (fun p => p.1 ≤ 8959 ∧ p.2 ≤ pi35.getD (p.1 / 256) 0) = true := by
  decide +kernel

private theorem nestedCert8959_pairs : checkCertPairs nestedCert8959 = true := by
  decide +kernel

private theorem proper12Cert8960_nodup : (proper12Cert8960.map Prod.fst).Nodup :=
  nodup_of_isStrictlySorted (by decide +kernel)

private theorem proper12Cert8960_complete :
    (activeGenFrom 2 8960 8).all (fun x => proper12Cert8960.any (fun p => p.1 == x)) = true := by
  decide +kernel

private theorem proper12Cert8960_lt12 :
    proper12Cert8960.all (fun p => p.2 < 12) = true := by
  decide +kernel

private theorem proper12Cert8960_pairs : checkCertPairs proper12Cert8960 = true := by
  decide +kernel

/-! ### Main certificate theorems -/

/-- Piece 8 (certificate): a nested colouring of `G_8959^(8)` exists. -/
theorem exists_isNested_8959 : ∃ c, IsNested 8959 8 c := by
  refine ⟨certLookup nestedCert8959, ?_, fun x => certLookup_le_deadline8 nestedCert8959_deadlines x.1⟩
  intro x y ⟨hne, hcf⟩ hceq
  have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
  have hxact : 8 ≤ cardFactors x.1 :=
    hcf ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_left x.1 y.1) (by have := x.2.1; omega)
  have hyact : 8 ≤ cardFactors y.1 :=
    hcf ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_right x.1 y.1) (by have := y.2.1; omega)
  have hxgen : x.1 ∈ activeGenFrom 2 8960 8 :=
    active_mem_activeGen8960 x.2.1 (by have := x.2.2; omega) hxact
  have hygen : y.1 ∈ activeGenFrom 2 8960 8 :=
    active_mem_activeGen8960 y.2.1 (by have := y.2.2; omega) hyact
  have hall := List.all_eq_true.mp nestedCert8959_complete
  have hxany : (nestedCert8959.any fun p => p.1 == x.1) = true := by
    have h := hall x.1 hxgen
    have hne8960 : (x.1 == 8960) = false := beq_eq_false_iff_ne.mpr (by have := x.2.2; omega)
    simpa [hne8960] using h
  have hyany : (nestedCert8959.any fun p => p.1 == y.1) = true := by
    have h := hall y.1 hygen
    have hne8960 : (y.1 == 8960) = false := beq_eq_false_iff_ne.mpr (by have := y.2.2; omega)
    simpa [hne8960] using h
  obtain ⟨cx, hcx⟩ := exists_mem_of_mem_keys hxany
  obtain ⟨cy, hcy⟩ := exists_mem_of_mem_keys hyany
  have hcx_eq : certLookup nestedCert8959 x.1 = cx :=
    certLookup_eq_of_mem_nodup nestedCert8959_nodup hcx
  have hcy_eq : certLookup nestedCert8959 y.1 = cy :=
    certLookup_eq_of_mem_nodup nestedCert8959_nodup hcy
  have hce : cx = cy := by omega
  have hfalse := checkCertPairs_sound nestedCert8959_pairs hcx hcy hne_val hce
  have hg1 : 1 ≤ Nat.gcd x.1 y.1 := Nat.gcd_pos_of_pos_left y.1 (by have := x.2.1; omega)
  have hg2 : Nat.gcd x.1 y.1 ≤ 4480 := by
    have := gcd_le_half_of_ne x.2.1 (by have := x.2.2; omega) y.2.1 (by have := y.2.2; omega) hne_val
    omega
  exact cardFactors_ne_eight_of_isOmega8_false hg1 hg2 hfalse hcf

/-- Certificate for the corollary: `G_8960^(8)` has a proper 12-colouring. -/
theorem colorable_8960 : (G 8960 8).Colorable 12 := by
  have hlt : ∀ x, certLookup proper12Cert8960 x < 12 :=
    certLookup_lt_of_all (by decide) proper12Cert8960_lt12
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨certLookup proper12Cert8960 x.1, hlt x.1⟩) ?_⟩
  intro x y ⟨hne, hcf⟩ hceq
  have hceq_val : certLookup proper12Cert8960 x.1 = certLookup proper12Cert8960 y.1 :=
    congrArg Fin.val hceq
  have hne_val : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
  have hxact : 8 ≤ cardFactors x.1 :=
    hcf ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_left x.1 y.1) (by have := x.2.1; omega)
  have hyact : 8 ≤ cardFactors y.1 :=
    hcf ▸ cardFactors_le_of_dvd (Nat.gcd_dvd_right x.1 y.1) (by have := y.2.1; omega)
  have hxgen : x.1 ∈ activeGenFrom 2 8960 8 :=
    active_mem_activeGen8960 x.2.1 x.2.2 hxact
  have hygen : y.1 ∈ activeGenFrom 2 8960 8 :=
    active_mem_activeGen8960 y.2.1 y.2.2 hyact
  have hall := List.all_eq_true.mp proper12Cert8960_complete
  obtain ⟨cx, hcx⟩ := exists_mem_of_mem_keys (hall x.1 hxgen)
  obtain ⟨cy, hcy⟩ := exists_mem_of_mem_keys (hall y.1 hygen)
  have hcx_eq : certLookup proper12Cert8960 x.1 = cx :=
    certLookup_eq_of_mem_nodup proper12Cert8960_nodup hcx
  have hcy_eq : certLookup proper12Cert8960 y.1 = cy :=
    certLookup_eq_of_mem_nodup proper12Cert8960_nodup hcy
  have hce : cx = cy := by omega
  have hfalse := checkCertPairs_sound proper12Cert8960_pairs hcx hcy hne_val hce
  have hg1 : 1 ≤ Nat.gcd x.1 y.1 := Nat.gcd_pos_of_pos_left y.1 (by have := x.2.1; omega)
  have hg2 : Nat.gcd x.1 y.1 ≤ 4480 := by
    have := gcd_le_half_of_ne x.2.1 x.2.2 y.2.1 y.2.2 hne_val
    omega
  exact cardFactors_ne_eight_of_isOmega8_false hg1 hg2 hfalse hcf

end GcdOmegaGraphNestedColouringsThreshold

end
