import OMAReductions.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a336744.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a336744.R1.H2.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ b : ℕ, 6 ≤ b → b ≤ 306 → b % 4 = 2 → (b ^ 2 + 1).Prime →     b % 17 ≠ 8 → b % 17 ≠ 15 → b % 53 ≠ 24 → b % 53 ≠ 42 →     ((∃ u v : ℕ, b = u ^ 2 + v ^ 2) ∨       (∃ u v : ℕ, b = u ^ 2 + v ^ 2 + 1) ∨       ∃ x y : ℕ, 0 < x ∧ x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = b ^ 2 ∧         ((∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2) ∨           ∃ u v : ℕ, x * b + y = u ^ 2 + v ^ 2 + 1)) →     ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

namespace DigitCycles
open OMA.S_oeis_a336744

-- Peel off d digits. The fallback on the remaining quotient makes the
-- computation correct even when there are more than d digits.
private def run (b : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 0 else Ssq b n
  | d+1, n => (n % b)^2 + run b d (n / b)

private lemma run_eq (b d : ℕ) (hb : 1 < b) : run b d = Ssq b := by
  induction d with
  | zero =>
    funext n
    by_cases hn : n = 0
    · simp [run, hn, Ssq]
    · simp [run, hn]
  | succ d ih =>
    funext n
    rw [run, ih]
    by_cases hn : n = 0
    · simp [hn, Ssq]
    · unfold Ssq
      rw [Nat.digits_def' hb (Nat.pos_of_ne_zero hn)]
      simp

private def bases : List ℕ := [6, 10, 14, 26, 54, 74, 90, 94, 126, 146, 150, 170, 206, 210, 230, 250, 306]

private def factor (b : ℕ) : ℕ :=
  ([5, 37, 101, 197, 5, 5, 677, 17, 13, 5, 5, 29, 41, 2917, 5, 5, 4357, 13, 5477, 5, 5, 13, 8101, 8837, 5, 5, 17, 12101, 41, 5, 5, 15877, 16901, 17957, 5, 5, 21317, 22501, 37, 5, 5, 17, 28901, 13, 5, 5, 29, 13, 61, 5, 5, 42437, 44101, 41, 5, 5, 13, 52901, 17, 5, 5, 73, 62501, 149, 5, 5, 173, 72901, 193, 5, 5, 157, 37, 13, 5, 5, 93637] : List ℕ).getD (b/4) 0

private def classified (b : ℕ) : Bool :=
  decide (b < 6 ∨ b % 4 ≠ 2 ∨ b % 17 = 8 ∨ b % 17 = 15 ∨ b % 53 = 24 ∨
    b % 53 = 42 ∨ b ∈ bases ∨ (1 < factor b ∧ factor b < b^2 + 1 ∧ factor b ∣ b^2 + 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 307).all classified = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem cycles (b : ℕ) (hl : 6 ≤ b) (hu : b ≤ 306) (hr : b % 4 = 2)
    (hp : (b^2 + 1).Prime) (h₁ : b % 17 ≠ 8) (h₂ : b % 17 ≠ 15)
    (h₃ : b % 53 ≠ 24) (h₄ : b % 53 ≠ 42) :
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m := by
  have h := List.all_eq_true.mp checked b (List.mem_range.mpr (by omega))
  simp only [classified, decide_eq_true_eq] at h
  have mem : b ∈ bases := by
    rcases h with h | h | h | h | h | h | h | h
    · omega
    · exact (h hr).elim
    · exact (h₁ h).elim
    · exact (h₂ h).elim
    · exact (h₃ h).elim
    · exact (h₄ h).elim
    · exact h
    · rcases (Nat.dvd_prime hp).mp h.2.2 with h1 | h2 <;> omega
  simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨5, by decide, by decide, 8, by decide, ?_⟩
    rw [← run_eq 6 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 6 4 5 = 25 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 25 = 17 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 17 = 29 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 29 = 41 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 41 = 26 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 26 = 20 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 20 = 13 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 6 4 13 = 5 by decide +kernel]
    rfl
  · refine ⟨4, by decide, by decide, 8, by decide, ?_⟩
    rw [← run_eq 10 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 10 4 4 = 16 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 16 = 37 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 37 = 58 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 58 = 89 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 89 = 145 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 145 = 42 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 42 = 20 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 10 4 20 = 4 by decide +kernel]
    rfl
  · refine ⟨37, by decide, by decide, 2, by decide, ?_⟩
    rw [← run_eq 14 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 14 4 37 = 85 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 14 4 85 = 37 by decide +kernel]
    rfl
  · refine ⟨17, by decide, by decide, 9, by decide, ?_⟩
    rw [← run_eq 26 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 26 4 17 = 289 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 289 = 130 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 130 = 25 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 25 = 625 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 625 = 577 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 577 = 509 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 509 = 586 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 586 = 680 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 26 4 680 = 17 by decide +kernel]
    rfl
  · refine ⟨464, by decide, by decide, 2, by decide, ?_⟩
    rw [← run_eq 54 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 54 4 464 = 1088 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 54 4 1088 = 464 by decide +kernel]
    rfl
  · refine ⟨1395, by decide, by decide, 5, by decide, ?_⟩
    rw [← run_eq 74 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 74 4 1395 = 4293 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 74 4 4293 = 3365 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 74 4 3365 = 3250 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 74 4 3250 = 6473 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 74 4 6473 = 1395 by decide +kernel]
    rfl
  · refine ⟨580, by decide, by decide, 2, by decide, ?_⟩
    rw [← run_eq 90 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 90 4 580 = 1636 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 90 4 1636 = 580 by decide +kernel]
    rfl
  · refine ⟨4941, by decide, by decide, 6, by decide, ?_⟩
    rw [← run_eq 94 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 94 4 4941 = 5513 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 94 4 5513 = 7085 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 94 4 7085 = 6850 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 94 4 6850 = 11908 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 94 4 11908 = 5121 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 94 4 5121 = 4941 by decide +kernel]
    rfl
  · refine ⟨26, by decide, by decide, 4, by decide, ?_⟩
    rw [← run_eq 126 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 126 4 26 = 676 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 126 4 676 = 2141 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 126 4 2141 = 15881 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 126 4 15881 = 26 by decide +kernel]
    rfl
  · refine ⟨5252, by decide, by decide, 4, by decide, ?_⟩
    rw [← run_eq 146 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 146 4 5252 = 21389 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 146 4 21389 = 5330 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 146 4 5330 = 6772 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 146 4 6772 = 5252 by decide +kernel]
    rfl
  · refine ⟨5331, by decide, by decide, 4, by decide, ?_⟩
    rw [← run_eq 150 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 150 4 5331 = 7786 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 150 4 7786 = 21097 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 150 4 21097 = 29009 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 150 4 29009 = 5331 by decide +kernel]
    rfl
  · refine ⟨2113, by decide, by decide, 2, by decide, ?_⟩
    rw [← run_eq 170 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 170 4 2113 = 5473 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 170 4 5473 = 2113 by decide +kernel]
    rfl
  · refine ⟨7577, by decide, by decide, 7, by decide, ?_⟩
    rw [← run_eq 206 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 206 4 7577 = 27217 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 27217 = 18049 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 18049 = 23698 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 23698 = 13289 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 13289 = 15121 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 15121 = 12218 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 206 4 12218 = 7577 by decide +kernel]
    rfl
  · refine ⟨1326, by decide, by decide, 54, by decide, ?_⟩
    rw [← run_eq 210 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 210 4 1326 = 4392 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 4392 = 37264 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 37264 = 40165 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 40165 = 39506 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 39506 = 36020 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 36020 = 41341 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 41341 = 71177 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 71177 = 55194 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 55194 = 32981 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 32981 = 24770 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 24770 = 53689 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 53689 = 21347 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 21347 = 28970 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 28970 = 58769 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 58769 = 36803 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 36803 = 33434 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 33434 = 27217 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 27217 = 32770 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 32770 = 24436 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 24436 = 19232 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 19232 = 23165 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 23165 = 16325 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 16325 = 29954 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 29954 = 38120 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 38120 = 44861 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 44861 = 17171 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 17171 = 32482 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 32482 = 43880 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 43880 = 83264 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 83264 = 45413 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 45413 = 2846 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 2846 = 13625 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 13625 = 38321 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 38321 = 43325 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 43325 = 46661 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 46661 = 1826 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 1826 = 21380 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 21380 = 39101 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 39101 = 36277 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 36277 = 54233 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 54233 = 5114 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 5114 = 6052 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 6052 = 30368 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 30368 = 37120 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 37120 = 56576 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 56576 = 10878 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 10878 = 30825 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 30825 = 48541 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 48541 = 1403 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 1403 = 20485 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 20485 = 22634 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 22634 = 38345 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 38345 = 48749 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 210 4 48749 = 1326 by decide +kernel]
    rfl
  · refine ⟨6425, by decide, by decide, 6, by decide, ?_⟩
    rw [← run_eq 230 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 230 4 6425 = 46954 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 230 4 46954 = 42772 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 230 4 42772 = 83509 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 230 4 83509 = 18051 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 230 4 18051 = 18405 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 230 4 18405 = 6425 by decide +kernel]
    rfl
  · refine ⟨36401, by decide, by decide, 2, by decide, ?_⟩
    rw [← run_eq 250 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 250 4 36401 = 43826 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 250 4 43826 = 36401 by decide +kernel]
    rfl
  · refine ⟨48841, by decide, by decide, 5, by decide, ?_⟩
    rw [← run_eq 306 4 (by decide)]
    rw [Function.iterate_succ_apply, show run 306 4 48841 = 60250 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 306 4 60250 = 113492 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 306 4 113492 = 78081 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 306 4 78081 = 67626 by decide +kernel]
    rw [Function.iterate_succ_apply, show run 306 4 67626 = 48841 by decide +kernel]
    rfl

end DigitCycles

theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b hl hu hr hp h₁ h₂ h₃ h₄ _
  exact DigitCycles.cycles b hl hu hr hp h₁ h₂ h₃ h₄
