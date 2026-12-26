import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1

/-!
# Proof of Fibonacci-Branch Small-Cofactor Prime-Power Uniqueness (`R1.H3.R2.H1.R1.H1`)

We prove `OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1.H1`:
for any Fibonacci-branch normalized Markov triple `(1, b, c)` with `610 ≤ c` and any competing
normalized Markov triple `(a', b', c)` with `2 ≤ a'`, neither `3 * c + 2` nor `3 * c - 2` can
have an odd prime-power divisor `q^e` with small cofactor `d` satisfying
`(75 * a' + 86) * d ≤ 39 * (15 * a' - 1)` (plus case) or
`5 * (5 * a' + 4) * d ≤ 13 * (15 * a' - 1)` (minus case).

Key ingredients:
1. Sharp Fibonacci-branch convergent bound `610 * b ≤ 233 * c` for `610 ≤ c`, giving the
   homogeneous bound `13 * (b + 1) < 5 * c`.
2. Vieta-descent companion ratio bound `5 * a' ≤ 2 * b'` for every normalized Markov triple
   `(a', b', c)` with `2 ≤ a'`, sharpening the companion inequality to `(15 * a' - 1) * b' ≤ 5 * c`.
3. Odd prime-power quadratic congruence matching on `((b ± 1)^2 + c^2)` and `((b' ± a')^2 + c^2)`
   modulo `q^e`, forcing `a' = 1` and contradicting `2 ≤ a'`.

The companion inequality `companion_bound` and the matching lemma `matching_under_bound` are the
ones already proved in the reduction `R1.H3.R2`, opened here with `open private`.
-/

section

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers

open private companion_bound matching_under_bound from
  OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2

/-- Fibonacci-branch bound: `610 * b ≤ 233 * c`, hence `13 * (b + 1) < 5 * c`. -/
private theorem fib_bound {b c : ℕ} (h : IsNormalizedMarkovTriple 1 b c)
    (hc : 610 ≤ c) : 13 * ((b : ℤ) + 1) < 5 * c := by
  have hcZ : (610 : ℤ) ≤ c := mod_cast hc
  have hbc : (b : ℤ) ≤ c := mod_cast h.2.2.1
  have heq : (1 : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * 1 * b * c := mod_cast h.2.2.2
  have : 610 * (b : ℤ) ≤ 233 * c := by nlinarith only [heq, hbc, hcZ]
  linarith only [this, hcZ]

/-- Vieta descent: `5 * a ≤ 2 * b` for a normalized Markov triple with `2 ≤ a`. -/
private theorem companion_ratio_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : 5 * (a : ℤ) ≤ 2 * b := by
  have haZ : (2 : ℤ) ≤ a := mod_cast ha
  have hab : (a : ℤ) ≤ b := mod_cast h.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := mod_cast h.2.2.2
  have h5bc : 5 * (b : ℤ) < c := by nlinarith only [companion_bound h ha, haZ, hab]
  have hc_lt : c < 3 * a * b := by
    have : (c : ℤ) ^ 2 < 3 * a * b * c := by nlinarith only [heq, haZ, hab]
    have : (c : ℤ) < 3 * a * b := by nlinarith only [this, h5bc, hab, haZ]
    exact_mod_cast this
  -- the Vieta companion `c' = 3 * a * b - c`
  obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le hc_lt.le
  have hc'Z : (3 * a * b : ℤ) = c + c' := mod_cast hc'
  have hcc' : (c : ℤ) * c' = a ^ 2 + b ^ 2 := by nlinarith only [heq, hc'Z]
  have hc'ltb : c' < b := by
    have : (c : ℤ) * c' < c * b := by nlinarith only [hcc', h5bc, haZ, hab]
    have : (c' : ℤ) < b := by nlinarith only [this, h5bc, haZ, hab]
    exact_mod_cast this
  have heq' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c' : ℤ) ^ 2 = 3 * a * b * c' := by
    nlinarith only [hcc', hc'Z]
  by_cases hac' : a ≤ c'
  · have ht' : IsNormalizedMarkovTriple a c' b :=
      ⟨by omega, hac', hc'ltb.le, by zify; linarith only [heq']⟩
    have hac'Z : (a : ℤ) ≤ c' := mod_cast hac'
    nlinarith only [companion_bound ht' ha, haZ, hac'Z]
  have ht' : IsNormalizedMarkovTriple c' a b :=
    ⟨by omega, by omega, h.2.1, by zify; linarith only [heq']⟩
  by_cases hc'2 : 2 ≤ c'
  · have hc'2Z : (2 : ℤ) ≤ c' := mod_cast hc'2
    nlinarith only [companion_bound ht' hc'2, hc'2Z, haZ]
  -- the Fibonacci triple `(1, a, b)`: `(2 * b - 5 * a) * (2 * b - a) = a ^ 2 - 4`
  obtain rfl : c' = 1 := by omega
  push_cast at heq'
  nlinarith only [heq', haZ, hab]

/-- Sharp companion bound `(15 * a - 1) * b ≤ 5 * c` for `2 ≤ a`. -/
private theorem sharp_companion_bound {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c)
    (ha : 2 ≤ a) : (15 * (a : ℤ) - 1) * b ≤ 5 * c := by
  have haZ : (2 : ℤ) ≤ a := mod_cast ha
  have hab : (a : ℤ) ≤ b := mod_cast h.2.1
  have hbc : (b : ℤ) ≤ c := mod_cast h.2.2.1
  have heq : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := mod_cast h.2.2.2
  have hsq : 25 * (a : ℤ) ^ 2 ≤ 4 * (b : ℤ) ^ 2 := by
    nlinarith only [companion_ratio_bound h ha, haZ, hab]
  -- `(5 * c - b) * (5 * c - (15 * a - 1) * b) = (15 * a - 26) * b ^ 2 - 25 * a ^ 2`
  nlinarith only [heq, hsq, mul_nonneg (sub_nonneg.2 haZ) (sq_nonneg (b : ℤ)),
    (by linarith only [haZ, hab, hbc] : 0 < 5 * (c : ℤ) - b)]

theorem OMA.solution :
    OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1.H1 := by
  intro b c a' b' h h' ha' hc hcase
  have ha'Z : (2 : ℤ) ≤ a' := mod_cast ha'
  have hfib := fib_bound h hc
  have hs := sharp_companion_bound h' ha'
  rcases hcase with ⟨q, e, d, hq, hq2, he, hd, hcof⟩ | ⟨q, e, d, hq, hq2, he, hd, hcof⟩
  · -- plus case: `(b + 1) + (b' + a') < q ^ e`, so the matching lemma forces `a' = 1`
    have h1 : 13 * (15 * (a' : ℤ) - 1) * (b + 1 + (b' + a')) < (75 * a' + 86) * c := by
      nlinarith only [hfib, companion_ratio_bound h' ha', hs, ha'Z]
    have hlt : (b : ℤ) + 1 + (b' + a') < (q : ℤ) ^ e := by
      refine lt_of_mul_lt_mul_left ?_ d.cast_nonneg
      rw [← hd]
      nlinarith only [mul_le_mul_of_nonneg_left h1.le d.cast_nonneg,
        mul_le_mul_of_nonneg_right hcof c.cast_nonneg, ha'Z]
    have := matching_under_bound h h' (Or.inl rfl) hq hq2 he ⟨d, by linarith⟩
      (by simpa only [one_mul, Nat.cast_one] using hlt)
    omega
  · -- minus case: `(b - 1) + (b' - a') < q ^ e`, so the matching lemma forces `a' = 1`
    have h1 : 13 * (15 * (a' : ℤ) - 1) * (b - 1 + (b' - a')) <
        (75 * a' + 60) * c - 39 * (15 * a' - 1) := by
      nlinarith only [hfib, hs, ha'Z]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp at hd
      omega
    have hlt : (b : ℤ) - 1 + (b' - a') < (q : ℤ) ^ e := by
      refine lt_of_mul_lt_mul_left ?_ d.cast_nonneg
      rw [← hd]
      nlinarith only [mul_le_mul_of_nonneg_left h1.le d.cast_nonneg,
        mul_le_mul_of_nonneg_right hcof c.cast_nonneg, ha'Z, (by omega : (1 : ℤ) ≤ d)]
    have := matching_under_bound h h' (Or.inr rfl) hq hq2 he ⟨d, by linarith⟩
      (by simpa only [neg_mul, one_mul, Nat.cast_one, ← sub_eq_add_neg] using hlt)
    omega

end
