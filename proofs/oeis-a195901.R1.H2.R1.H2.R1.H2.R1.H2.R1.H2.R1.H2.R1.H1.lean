import OMAReductions.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Direct proof of oeis-a195901.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- Explicit coprime witnesses k < n with max partial quotient <= 5 for all 900 < n <= 1050.

open OMA.S_oeis_a195901

private def checkOne (n k : ℕ) : Bool :=
  decide (1 ≤ k) && decide (k < n) && (Nat.gcd k n == 1) &&
  decide ((quots n k).foldr max 0 ≤ 5)

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: rest => checkOne n k && checkChunk (n + 1) rest

private lemma checkChunk_sound :
    ∀ (ks : List ℕ) (n0 n : ℕ),
      checkChunk n0 ks = true → n0 ≤ n → n < n0 + ks.length →
        ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5
  | [], _, _, _, _, hlt => by simp at hlt; omega
  | k :: rest, n0, n, hc, hle, hlt => by
      unfold checkChunk at hc
      simp only [Bool.and_eq_true] at hc
      by_cases heq : n = n0
      · subst heq
        have h1 := hc.1
        unfold checkOne at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
        exact ⟨k, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      · exact checkChunk_sound rest (n0 + 1) n hc.2 (by omega) (by simp at hlt; omega)

private def w0 : List ℕ := [154, 171, 160, 159, 161, 155, 155, 157, 161, 159, 158, 157, 156, 157, 157, 159, 157, 157, 157, 163, 158, 171, 162, 193, 162, 165, 160, 161, 159, 197, 167, 161, 163, 163, 162, 161, 161, 165, 163, 161, 161, 161, 162, 165, 169, 181, 164, 163, 163, 163, 166, 163, 164, 163, 167, 165, 172, 177, 164, 173, 165, 167, 167, 169, 166, 167, 166, 179, 172, 167, 166, 167, 170, 169, 167]
private def w1 : List ℕ := [167, 168, 169, 168, 181, 170, 169, 168, 169, 169, 171, 172, 173, 171, 191, 176, 173, 170, 179, 172, 179, 173, 175, 172, 171, 171, 175, 175, 181, 172, 179, 173, 173, 175, 173, 173, 177, 174, 187, 176, 177, 175, 189, 175, 179, 178, 177, 188, 175, 177, 179, 179, 183, 178, 181, 177, 179, 179, 185, 179, 177, 180, 181, 180, 179, 178, 183, 179, 181, 179, 179, 179, 181, 182, 193]

private lemma w0_len : w0.length = 75 := rfl
private lemma w1_len : w1.length = 75 := rfl

private lemma ok0 : checkChunk 901 w0 = true := by decide +kernel
private lemma ok1 : checkChunk 976 w1 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h975 : n ≤ 975
  · exact checkChunk_sound w0 901 n ok0 (by omega) (by rw [w0_len]; omega)
  · exact checkChunk_sound w1 976 n ok1 (by omega) (by rw [w1_len]; omega)
