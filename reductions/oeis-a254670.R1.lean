import OMAStatements.S_oeis_a254670

/-!
# Structural Reduction of OEIS A254670 (Yellowstone Counts Equal to the Corresponding Prime)

Target: `OMA.S_oeis_a254670.main : terms.Infinite`.

In the Yellowstone permutation `yellowstone` (OEIS A098550), `a254669 n` counts even values
`≤ 2 * prime n` occurring at positions `1 .. position (2 * prime n)`. Because `yellowstone`
is injective on positive indices, `a254669 n = prime n` holds precisely when `2 * prime n`
occurs in `yellowstone` and every positive even integer `< 2 * prime n` appears strictly
before `2 * prime n`.

This reduction proves unconditionally inside Lean 4:
1. Core invariants of `reversedPrefix` and `yellowstone`: length, head/second-element
   recurrence, prefix membership, nonemptiness of the admissible candidate set at every step,
   strict positivity, adjacent coprimality, two-step non-coprimality, greedy minimality, and
   injectivity on positive indices.
2. Greedy even-blocking lemma (`even_before_of_coprime`): whenever `yellowstone (t - 2)` is
   even and `yellowstone t = 2 * p`, every positive even integer `2 * m < 2 * p` with
   `Nat.gcd m (yellowstone (t - 1)) = 1` must already have appeared before index `t`.
3. Even-anchor consequence of Sloane's first-multiple conjecture (`two_dvd_pred_two_of_H2`):
   if the first multiple of a prime `p > 97` is `2 * p`, then its two-step predecessor is even.
4. Exact cardinality bridge (`a254669_eq_prime_of_all_evens_before`): converting all even
   values `< 2 * p` appearing before `2 * p` into `selected (Nat.count Nat.Prime p + 1)`
   and `p ∈ terms`.

This splits `OMA.S_oeis_a254670.main` into three independent hypotheses:
- `H1`: Yellowstone surjectivity onto positive integers (Applegate et al. 2015, Theorem 1).
- `H2`: Sloane's first-multiple conjecture for primes `p > 97` (verified through `3 * 10^8` terms).
- `H3`: Infinitely many primes `p` have all earlier even numbers `2 * m < 2 * p` sharing a
  factor with the immediate predecessor of `2 * p` already exhausted before `2 * p`.
-/

namespace OMA.R_oeis_a254670_R1

open OMA.S_oeis_a254670

/-- Every positive integer occurs in the Yellowstone permutation A098550
    (Applegate-Havermann-Selcoe-Shevelev-Sloane-Zumkeller 2015, Theorem 1). -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ yellowstone i = m

/-- Sloane's first-multiple conjecture for A098550: for every prime `p > 97`,
    the first term of the Yellowstone permutation divisible by `p` is `2 * p`. -/
def H2 : Prop :=
  ∀ p j : ℕ, Nat.Prime p → 97 < p → 1 ≤ j → p ∣ yellowstone j →
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ yellowstone i) → yellowstone j = 2 * p

/-- Infinitely many primes `p` have every positive even number `2 * m < 2 * p` that shares
    a factor with the immediate predecessor of `2 * p` already appearing before `2 * p`. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ Nat.Prime p ∧
    ∀ t : ℕ, 1 ≤ t → yellowstone t = 2 * p →
      ∀ m : ℕ, 1 ≤ m → m < p → 1 < Nat.gcd m (yellowstone (t - 1)) →
        ∃ i : ℕ, 1 ≤ i ∧ i < t ∧ yellowstone i = 2 * m

theorem yellowstone_first :
    yellowstone 1 = 1 ∧ yellowstone 2 = 2 ∧ yellowstone 3 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [yellowstone]

theorem reversedPrefix_length (n : ℕ) : (reversedPrefix n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reversedPrefix, ih]

theorem yellowstone_add_three (n : ℕ) :
    yellowstone (n + 3) = (reversedPrefix n).headD 0 := by
  cases n with
  | zero => simp [yellowstone, reversedPrefix]
  | succ n =>
    simp only [yellowstone, show ¬ (n + 1 + 3 ≤ 3) by omega, ↓reduceIte,
      show n + 1 + 3 - 3 = n + 1 by omega]

theorem yellowstone_add_four (n : ℕ) :
    yellowstone (n + 4) = sInf {k : ℕ | admissible (reversedPrefix n) k} := by
  simpa [reversedPrefix] using yellowstone_add_three (n + 1)

theorem reversedPrefix_getD_zero (n : ℕ) :
    (reversedPrefix n).getD 0 0 = yellowstone (n + 3) := by
  rw [yellowstone_add_three]
  cases h : reversedPrefix n <;> simp

theorem reversedPrefix_getD_one (n : ℕ) :
    (reversedPrefix n).getD 1 0 = yellowstone (n + 2) := by
  cases n with
  | zero => simp [reversedPrefix, yellowstone]
  | succ n =>
    simp only [reversedPrefix, List.getD_cons_succ]
    simpa [Nat.add_assoc] using reversedPrefix_getD_zero n

theorem mem_reversedPrefix {n x : ℕ} :
    x ∈ reversedPrefix n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 3 ∧ yellowstone i = x := by
  induction n with
  | zero =>
    constructor
    · intro hx
      simp only [reversedPrefix, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨3, by omega, by omega, yellowstone_first.2.2⟩
      · exact ⟨2, by omega, by omega, yellowstone_first.2.1⟩
      · exact ⟨1, by omega, by omega, yellowstone_first.1⟩
    · rintro ⟨i, hi1, hi3, rfl⟩
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl
      · simp [reversedPrefix, yellowstone_first.1]
      · simp [reversedPrefix, yellowstone_first.2.1]
      · simp [reversedPrefix, yellowstone_first.2.2]
  | succ n ih =>
    rw [reversedPrefix, List.mem_cons, ← yellowstone_add_four, ih]
    constructor
    · rintro (rfl | ⟨i, hi1, hin, rfl⟩)
      · exact ⟨n + 4, by omega, by omega, rfl⟩
      · exact ⟨i, hi1, by omega, rfl⟩
    · rintro ⟨i, hi1, hin, hix⟩
      by_cases h : i = n + 4
      · exact Or.inl (h ▸ hix.symm)
      · exact Or.inr ⟨i, hi1, by omega, hix⟩

theorem admissible_exists (n : ℕ)
    (h1 : 1 < yellowstone (n + 2))
    (h2 : 0 < yellowstone (n + 3))
    (hc : Nat.Coprime (yellowstone (n + 3)) (yellowstone (n + 2))) :
    ∃ k : ℕ, admissible (reversedPrefix n) k := by
  let B := (reversedPrefix n).sum
  let q := yellowstone (n + 3) * (B + 1) + 1
  have hq : B < q := by
    dsimp [q]
    have hmul := Nat.mul_le_mul_right (B + 1) (show 1 ≤ yellowstone (n + 3) by omega)
    simp only [one_mul] at hmul
    omega
  let k := yellowstone (n + 2) * q
  have hk : q ≤ k := by
    dsimp [k]
    simpa using Nat.mul_le_mul_right q (show 1 ≤ yellowstone (n + 2) by omega)
  refine ⟨k, by omega, ?_, ?_, ?_⟩
  · intro hm
    have hle : k ≤ B := List.le_sum_of_mem hm
    omega
  · rw [reversedPrefix_getD_one]
    have hdvd : yellowstone (n + 2) ∣ Nat.gcd k (yellowstone (n + 2)) :=
      Nat.dvd_gcd (dvd_mul_right _ _) (dvd_refl _)
    have hpos : 0 < Nat.gcd k (yellowstone (n + 2)) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    exact lt_of_lt_of_le h1 (Nat.le_of_dvd hpos hdvd)
  · rw [reversedPrefix_getD_zero]
    have hcop : Nat.Coprime k (yellowstone (n + 3)) :=
      Nat.coprime_mul_iff_left.mpr
        ⟨hc.symm, (Nat.coprime_mul_left_add_left _ _ _).mpr (Nat.coprime_one_left _)⟩
    exact hcop.gcd_eq_one

theorem state (n : ℕ) :
    1 < yellowstone (n + 2) ∧ 1 < yellowstone (n + 3) ∧
      Nat.Coprime (yellowstone (n + 3)) (yellowstone (n + 2)) ∧
      admissible (reversedPrefix n) (yellowstone (n + 4)) := by
  induction n with
  | zero =>
    have h2 : yellowstone (0 + 2) = 2 := yellowstone_first.2.1
    have h3 : yellowstone (0 + 3) = 3 := yellowstone_first.2.2
    have hc : Nat.Coprime (yellowstone (0 + 3)) (yellowstone (0 + 2)) := by
      rw [h3, h2]
      decide
    refine ⟨by omega, by omega, hc, ?_⟩
    rw [yellowstone_add_four]
    exact Nat.sInf_mem (admissible_exists 0 (by omega) (by omega) hc)
  | succ n ih =>
    obtain ⟨_, h3, _, hadm⟩ := ih
    have hg1 : 1 < Nat.gcd (yellowstone (n + 4)) (yellowstone (n + 2)) := by
      have h := hadm.2.2.1
      rwa [reversedPrefix_getD_one] at h
    have h4 : 1 < yellowstone (n + 4) := by
      by_contra hle
      have hpos : 0 < yellowstone (n + 4) := hadm.1
      have heq : yellowstone (n + 4) = 1 := by omega
      rw [heq, Nat.gcd_one_left] at hg1
      omega
    have hc : Nat.Coprime (yellowstone (n + 4)) (yellowstone (n + 3)) := by
      have h := hadm.2.2.2
      rwa [reversedPrefix_getD_zero] at h
    have h3' : 1 < yellowstone (n + 1 + 2) := by
      simpa [show n + 1 + 2 = n + 3 by omega] using h3
    have h4' : 1 < yellowstone (n + 1 + 3) := by
      simpa [show n + 1 + 3 = n + 4 by omega] using h4
    have hc' : Nat.Coprime (yellowstone (n + 1 + 3)) (yellowstone (n + 1 + 2)) := by
      simpa [show n + 1 + 3 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega] using hc
    refine ⟨h3', h4', hc', ?_⟩
    rw [yellowstone_add_four]
    exact Nat.sInf_mem (admissible_exists (n + 1) h3' (by omega) hc')

theorem yellowstone_admissible (n : ℕ) :
    admissible (reversedPrefix n) (yellowstone (n + 4)) :=
  (state n).2.2.2

theorem yellowstone_greedy {n k : ℕ} (hk : admissible (reversedPrefix n) k) :
    yellowstone (n + 4) ≤ k := by
  rw [yellowstone_add_four]
  exact Nat.sInf_le hk

theorem yellowstone_pos {i : ℕ} (hi : 1 ≤ i) : 0 < yellowstone i := by
  by_cases h3 : i ≤ 3
  · simp [yellowstone, h3]
    omega
  · have h := (yellowstone_admissible (i - 4)).1
    simpa [show i - 4 + 4 = i by omega] using h

theorem yellowstone_coprime_succ {i : ℕ} (hi : 2 ≤ i) :
    Nat.Coprime (yellowstone (i + 1)) (yellowstone i) := by
  have h := (state (i - 2)).2.2.1
  simpa [show i - 2 + 3 = i + 1 by omega, show i - 2 + 2 = i by omega] using h

theorem yellowstone_gcd_add_two {i : ℕ} (hi : 2 ≤ i) :
    1 < Nat.gcd (yellowstone (i + 2)) (yellowstone i) := by
  have h := (yellowstone_admissible (i - 2)).2.2.1
  rw [reversedPrefix_getD_one] at h
  simpa [show i - 2 + 4 = i + 2 by omega, show i - 2 + 2 = i by omega] using h

theorem yellowstone_distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    yellowstone i ≠ yellowstone j := by
  intro heq
  by_cases hj : j ≤ 3
  · have h1 := yellowstone_first.1
    have h2 := yellowstone_first.2.1
    have h3 := yellowstone_first.2.2
    have hcases : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · have hadm := yellowstone_admissible (j - 4)
    have hmem : yellowstone (j - 4 + 4) ∈ reversedPrefix (j - 4) := by
      rw [show j - 4 + 4 = j by omega, ← heq]
      exact mem_reversedPrefix.mpr ⟨i, hi, by omega, rfl⟩
    exact hadm.2.1 hmem

theorem yellowstone_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (heq : yellowstone i = yellowstone j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (yellowstone_distinct hi h heq)
  · exact h
  · exact False.elim (yellowstone_distinct hj h heq.symm)

theorem position_eq {v t : ℕ} (ht1 : 1 ≤ t) (ht : yellowstone t = v) :
    position v = t := by
  have hne : {i : ℕ | 0 < i ∧ yellowstone i = v}.Nonempty := ⟨t, by omega, ht⟩
  have hmem : 0 < position v ∧ yellowstone (position v) = v := Nat.sInf_mem hne
  exact yellowstone_inj (by omega) ht1 (hmem.2.trans ht.symm)

/-- Greedy even-blocking lemma: when `yellowstone (t - 2)` is even and `yellowstone t = 2 * p`,
    every positive even number `2 * m < 2 * p` whose half `m` is coprime to `yellowstone (t - 1)`
    must already have appeared before index `t`. -/
theorem even_before_of_coprime {t p m : ℕ} (ht : 4 ≤ t)
    (hp : yellowstone t = 2 * p)
    (heven : 2 ∣ yellowstone (t - 2))
    (hm1 : 1 ≤ m) (hmp : m < p)
    (hcop : Nat.gcd m (yellowstone (t - 1)) = 1) :
    ∃ i : ℕ, 1 ≤ i ∧ i < t ∧ yellowstone i = 2 * m := by
  by_contra hno
  push Not at hno
  let n := t - 4
  have hn4 : n + 4 = t := by omega
  have hn3 : n + 3 = t - 1 := by omega
  have hn2 : n + 2 = t - 2 := by omega
  have hnotmem : 2 * m ∉ reversedPrefix n := by
    rw [mem_reversedPrefix]
    rintro ⟨i, hi1, hin, hi⟩
    exact hno i hi1 (by omega) hi
  have hgcd2 : 1 < Nat.gcd (2 * m) (reversedPrefix n |>.getD 1 0) := by
    rw [reversedPrefix_getD_one, hn2]
    have hdvd : 2 ∣ Nat.gcd (2 * m) (yellowstone (t - 2)) :=
      Nat.dvd_gcd (dvd_mul_right 2 m) heven
    have hpos : 0 < Nat.gcd (2 * m) (yellowstone (t - 2)) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    exact lt_of_lt_of_le (by omega : 1 < 2) (Nat.le_of_dvd hpos hdvd)
  have hcop2 : Nat.Coprime 2 (yellowstone (t - 1)) := by
    have hcs := yellowstone_coprime_succ (i := t - 2) (by omega)
    rw [show t - 2 + 1 = t - 1 by omega] at hcs
    exact (hcs.coprime_dvd_right heven).symm
  have hgcd1 : Nat.gcd (2 * m) ((reversedPrefix n).getD 0 0) = 1 := by
    rw [reversedPrefix_getD_zero, hn3]
    have hcm : Nat.Coprime m (yellowstone (t - 1)) := hcop
    exact (Nat.coprime_mul_iff_left.mpr ⟨hcop2, hcm⟩).gcd_eq_one
  have hadm : admissible (reversedPrefix n) (2 * m) :=
    ⟨by omega, hnotmem, hgcd2, hgcd1⟩
  have hle := yellowstone_greedy hadm
  rw [hn4, hp] at hle
  omega

/-- Under Sloane's first-multiple conjecture `H2`, whenever a prime `p > 97` appears as
    `yellowstone t = 2 * p`, we have `4 ≤ t` and `yellowstone (t - 2)` is even. -/
theorem two_dvd_pred_two_of_H2 (h2 : H2) {p t : ℕ}
    (hp : Nat.Prime p) (hp97 : 97 < p) (ht1 : 1 ≤ t) (ht : yellowstone t = 2 * p) :
    4 ≤ t ∧ 2 ∣ yellowstone (t - 2) := by
  have ht4 : 4 ≤ t := by
    by_contra hlt
    have hle : t ≤ 3 := by omega
    have hy : yellowstone t = t := by simp [yellowstone, hle]
    omega
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ p ∣ yellowstone k}
  have hSne : S.Nonempty := ⟨t, ht1, ht ▸ dvd_mul_left p 2⟩
  let j := sInf S
  have hjmem : j ∈ S := Nat.sInf_mem hSne
  have hjmin : ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ yellowstone i := by
    intro i hi1 hij hdiv
    have hle : j ≤ i := Nat.sInf_le ⟨hi1, hdiv⟩
    omega
  have hyj : yellowstone j = 2 * p := h2 p j hp hp97 hjmem.1 hjmem.2 hjmin
  have hjt : j = t := yellowstone_inj hjmem.1 ht1 (hyj.trans ht.symm)
  have hndvd : ¬ p ∣ yellowstone (t - 2) := hjmin (t - 2) (by omega) (by omega)
  have hgcd : 1 < Nat.gcd (yellowstone t) (yellowstone (t - 2)) := by
    simpa [show t - 2 + 2 = t by omega] using yellowstone_gcd_add_two (i := t - 2) (by omega)
  rw [ht] at hgcd
  obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (2 * p) (yellowstone (t - 2)) ≠ 1)
  have hq2p : q ∣ 2 * p := hqdvd.trans (Nat.gcd_dvd_left _ _)
  have hqy : q ∣ yellowstone (t - 2) := hqdvd.trans (Nat.gcd_dvd_right _ _)
  rcases hqp.dvd_mul.mp hq2p with hq2 | hqpp
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2
    exact ⟨ht4, hqeq ▸ hqy⟩
  · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqpp
    exact False.elim (hndvd (hqeq ▸ hqy))

/-- If `yellowstone t = 2 * p` for a prime `p` and every positive even integer `< 2 * p`
    appears before index `t`, then `p` is selected in A254670 and belongs to `terms`. -/
theorem selected_of_all_evens_before {p t : ℕ}
    (hp : Nat.Prime p) (ht1 : 1 ≤ t) (ht : yellowstone t = 2 * p)
    (hall : ∀ m : ℕ, 1 ≤ m → m < p → ∃ i : ℕ, 1 ≤ i ∧ i < t ∧ yellowstone i = 2 * m) :
    p ∈ terms := by
  let n := Nat.count Nat.Prime p + 1
  have hn1 : 1 ≤ n := by omega
  have hprime : prime n = p := by
    simpa [prime, n] using Nat.nth_count hp
  have hpos : position (2 * prime n) = t := by
    rw [hprime]
    exact position_eq ht1 ht
  have hcard : a254669 n = p := by
    classical
    unfold a254669
    rw [hpos, hprime]
    have hbij :
        ((Finset.Icc 1 t).filter (fun i => yellowstone i % 2 = 0 ∧ yellowstone i ≤ 2 * p)).card =
          (Finset.Icc 1 p).card := by
      refine Finset.card_bij (fun i _ => yellowstone i / 2) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        have hpos_i : 0 < yellowstone i := yellowstone_pos hi.1.1
        omega
      · intro i hi j hj heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
        have hyeq : yellowstone i = yellowstone j := by omega
        exact yellowstone_inj hi.1.1 hj.1.1 hyeq
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        by_cases hmp : m = p
        · refine ⟨t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨ht1, le_rfl⟩, by omega, by omega⟩
          · omega
        · obtain ⟨i, hi1, hit, hyi⟩ := hall m hm.1 (by omega)
          refine ⟨i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hi1, by omega⟩, by omega, by omega⟩
          · omega
    rw [hbij]
    simp
  refine ⟨n, ⟨hn1, ?_⟩, ?_⟩
  · rw [hcard, hprime]
  · exact hcard.symm

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254670.main := by
  intro h1 h2 h3
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨p, hpN, hp, hclear⟩ := h3 (max N 97)
  have hp97 : 97 < p := lt_of_le_of_lt (le_max_right N 97) hpN
  have hNlt : N < p := lt_of_le_of_lt (le_max_left N 97) hpN
  obtain ⟨t, ht1, ht⟩ := h1 (2 * p) (by have := hp.two_le; omega)
  obtain ⟨ht4, heven⟩ := two_dvd_pred_two_of_H2 h2 hp hp97 ht1 ht
  have hall : ∀ m : ℕ, 1 ≤ m → m < p → ∃ i : ℕ, 1 ≤ i ∧ i < t ∧ yellowstone i = 2 * m := by
    intro m hm1 hmp
    by_cases hcop : Nat.gcd m (yellowstone (t - 1)) = 1
    · exact even_before_of_coprime ht4 ht heven hm1 hmp hcop
    · have hgpos : 0 < Nat.gcd m (yellowstone (t - 1)) := Nat.gcd_pos_of_pos_left _ (by omega)
      exact hclear t ht1 ht m hm1 hmp (by omega)
  exact ⟨p, selected_of_all_evens_before hp ht1 ht hall, hNlt⟩

end OMA.R_oeis_a254670_R1
