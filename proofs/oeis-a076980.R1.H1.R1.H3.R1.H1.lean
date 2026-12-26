import OMAReductions.R_oeis_a076980_R1_H1_R1_H3_R1

/-!
Proof of `OMA.R_oeis_a076980_R1_H1_R1_H3_R1.H1`.

For each `k ∈ [100, 300]`, we exhibit `y0 k = (1047951637 * k) / 1000000000 + 1`
such that `9 ^ (y0 k - 1) + (y0 k - 1) ^ 9 < 10 ^ k` and
`10 ^ k + k ^ 10 ≤ 9 ^ (y0 k) + (y0 k) ^ 9`. By monotonicity of `y ↦ 9 ^ y + y ^ 9`,
any `y` with `10 ^ k ≤ 9 ^ y + y ^ 9` satisfies `y0 k ≤ y`, hence
`10 ^ k + k ^ 10 ≤ 9 ^ y + y ^ 9`.
-/

namespace OMA.Proof_oeis_a076980_R1_H1_R1_H3_R1_H1

private def f (y : ℕ) : ℕ :=
  9 ^ y + y ^ 9

private def y0 (k : ℕ) : ℕ :=
  (1047951637 * k) / 1000000000 + 1

private def checkK (k : ℕ) : Bool :=
  let y := y0 k
  decide (f (y - 1) < 10 ^ k) && decide (10 ^ k + k ^ 10 ≤ f y)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkK (lo + n) && checkRange lo n

private lemma f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b :=
  Nat.add_le_add (Nat.pow_le_pow_right (by omega) h) (Nat.pow_le_pow_left h 9)

private lemma checkRange_spec {lo n k : ℕ} (h : checkRange lo n = true)
    (hlo : lo ≤ k) (hhi : k < lo + n) : checkK k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : k = lo + n
    · subst heq
      exact h.1
    · exact ih h.2 (by omega)

private lemma check_100_150 : checkRange 100 50 = true := by decide +kernel
private lemma check_150_200 : checkRange 150 50 = true := by decide +kernel
private lemma check_200_250 : checkRange 200 50 = true := by decide +kernel
private lemma check_250_301 : checkRange 250 51 = true := by decide +kernel

private lemma checkK_of_bounds {k : ℕ} (hlo : 100 ≤ k) (hhi : k ≤ 300) :
    checkK k = true := by
  by_cases h1 : k < 150
  · exact checkRange_spec check_100_150 hlo h1
  · by_cases h2 : k < 200
    · exact checkRange_spec check_150_200 (by omega) h2
    · by_cases h3 : k < 250
      · exact checkRange_spec check_200_250 (by omega) h3
      · exact checkRange_spec check_250_301 (by omega) (by omega)

end OMA.Proof_oeis_a076980_R1_H1_R1_H3_R1_H1

open OMA.Proof_oeis_a076980_R1_H1_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H3_R1.H1 := by
  intro k y hle300 hge100 _ _ _ _ hpow
  have hchk := checkK_of_bounds hge100 hle300
  simp only [checkK, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hlt, hge⟩
  have hy : y0 k ≤ y := by
    by_contra hnot
    have hyle : y ≤ y0 k - 1 := by omega
    have hfm : f y ≤ f (y0 k - 1) := f_mono hyle
    change 10 ^ k ≤ f y at hpow
    omega
  have hfm : f (y0 k) ≤ f y := f_mono hy
  change 10 ^ k + k ^ 10 ≤ f y
  omega
