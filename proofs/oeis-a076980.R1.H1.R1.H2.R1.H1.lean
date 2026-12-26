import OMAReductions.R_oeis_a076980_R1_H1_R1_H2_R1

/-!
Proof of `oeis-a076980.R1.H1.R1.H2.R1.H1`.
For every `k ∈ [100, 300]`, let `y₀(k) = (k * 11832947) / 10000000 + 1`.
We verify by kernel computation that `7 ^ (y₀ - 1) + (y₀ - 1) ^ 7 < 10 ^ k` and
`10 ^ k + k ^ 10 ≤ 7 ^ y₀ + y₀ ^ 7`. Monotonicity of `y ↦ 7 ^ y + y ^ 7` then
implies that any `y` satisfying `10 ^ k ≤ 7 ^ y + y ^ 7` must satisfy `y₀ ≤ y`,
and hence `10 ^ k + k ^ 10 ≤ 7 ^ y + y ^ 7`.
-/

private def y0 (k : ℕ) : ℕ :=
  (k * 11832947) / 10000000 + 1

private def checkOne (k : ℕ) : Bool :=
  let m := (k * 11832947) / 10000000
  let p := 7 ^ m
  let t := 10 ^ k
  decide (p + m ^ 7 < t) && decide (t + k ^ 10 ≤ 7 * p + (m + 1) ^ 7)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne lo && checkRange (lo + 1) n

private lemma checkRange_sound :
    ∀ n lo k, checkRange lo n = true → lo ≤ k → k < lo + n → checkOne k = true
  | 0, _, _, _, hlo, hhi => by omega
  | n + 1, lo, k, h, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hEq : k = lo
    · subst hEq; exact h.1
    · exact checkRange_sound n (lo + 1) k h.2 (by omega) (by omega)

private lemma checkOne_sound (k : ℕ) (h : checkOne k = true) :
    7 ^ (y0 k - 1) + (y0 k - 1) ^ 7 < 10 ^ k ∧
      10 ^ k + k ^ 10 ≤ 7 ^ y0 k + y0 k ^ 7 := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · simpa [y0] using h.1
  · have hpow : 7 ^ y0 k = 7 * 7 ^ ((k * 11832947) / 10000000) := by
      simp [y0, pow_succ, mul_comm]
    rw [hpow]
    simpa [y0] using h.2

private lemma chunk1 : checkRange 100 50 = true := by decide +kernel
private lemma chunk2 : checkRange 150 50 = true := by decide +kernel
private lemma chunk3 : checkRange 200 50 = true := by decide +kernel
private lemma chunk4 : checkRange 250 51 = true := by decide +kernel

private lemma check_all (k : ℕ) (hlo : 100 ≤ k) (hhi : k ≤ 300) : checkOne k = true := by
  by_cases h1 : k < 150
  · exact checkRange_sound 50 100 k chunk1 hlo h1
  · by_cases h2 : k < 200
    · exact checkRange_sound 50 150 k chunk2 (by omega) h2
    · by_cases h3 : k < 250
      · exact checkRange_sound 50 200 k chunk3 (by omega) h3
      · exact checkRange_sound 51 250 k chunk4 (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H2_R1.H1 := by
  intro k y hhi hlo _ _ _ _ hle
  obtain ⟨hprev, hnext⟩ := checkOne_sound k (check_all k hlo hhi)
  by_cases hy : y0 k ≤ y
  · have h1 : 7 ^ y0 k ≤ 7 ^ y := Nat.pow_le_pow_right (by omega) hy
    have h2 : y0 k ^ 7 ≤ y ^ 7 := Nat.pow_le_pow_left hy 7
    omega
  · have hyle : y ≤ y0 k - 1 := by
      have : 1 ≤ y0 k := by simp [y0]
      omega
    have h1 : 7 ^ y ≤ 7 ^ (y0 k - 1) := Nat.pow_le_pow_right (by omega) hyle
    have h2 : y ^ 7 ≤ (y0 k - 1) ^ 7 := Nat.pow_le_pow_left hyle 7
    omega
