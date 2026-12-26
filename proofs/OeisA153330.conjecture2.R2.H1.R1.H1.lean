import OMAReductions.R_OeisA153330_conjecture2_R2_H1_R1

-- Step OeisA153330.conjecture2.R2.H1.R1.H1: finite check. K lists the first time the Collatz orbit of n reaches 1 (n <= 300).
-- The kernel checks that the orbit reaches 1 at step K n, not before, and the inequality at
-- k = K n. collatzSteps n = some k forces k = K n (sInf of the hitting times).

open OeisA153330

private def K : List ℕ := [0, 0, 1, 7, 2, 5, 8, 16, 3, 19, 6, 14, 9, 9, 17, 17, 4, 12, 20, 20, 7, 7, 15, 15, 10, 23, 10, 111, 18, 18, 18, 106, 5, 26, 13, 13, 21, 21, 21, 34, 8, 109, 8, 29, 16, 16, 16, 104, 11, 24, 24, 24, 11, 11, 112, 112, 19, 32, 19, 32, 19, 19, 107, 107, 6, 27, 27, 27, 14, 14, 14, 102, 22, 115, 22, 14, 22, 22, 35, 35, 9, 22, 110, 110, 9, 9, 30, 30, 17, 30, 17, 92, 17, 17, 105, 105, 12, 118, 25, 25, 25, 25, 25, 87, 12, 38, 12, 100, 113, 113, 113, 69, 20, 12, 33, 33, 20, 20, 33, 33, 20, 95, 20, 46, 108, 108, 108, 46, 7, 121, 28, 28, 28, 28, 28, 41, 15, 90, 15, 41, 15, 15, 103, 103, 23, 116, 116, 116, 23, 23, 15, 15, 23, 36, 23, 85, 36, 36, 36, 54, 10, 98, 23, 23, 111, 111, 111, 67, 10, 49, 10, 124, 31, 31, 31, 80, 18, 31, 31, 31, 18, 18, 93, 93, 18, 44, 18, 44, 106, 106, 106, 44, 13, 119, 119, 119, 26, 26, 26, 119, 26, 18, 26, 39, 26, 26, 88, 88, 13, 39, 39, 39, 13, 13, 101, 101, 114, 26, 114, 52, 114, 114, 70, 70, 21, 52, 13, 13, 34, 34, 34, 127, 21, 83, 21, 127, 34, 34, 34, 52, 21, 21, 96, 96, 21, 21, 47, 47, 109, 47, 109, 65, 109, 109, 47, 47, 8, 122, 122, 122, 29, 29, 29, 78, 29, 122, 29, 21, 29, 29, 42, 42, 16, 29, 91, 91, 16, 16, 42, 42, 16, 42, 16, 60, 104, 104, 104, 42, 24, 29, 117, 117, 117, 117, 117, 55, 24, 73, 24, 117, 16]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem key : ∀ n < 301, 0 < n →
    (collatzStep^[K.getD n 0] n = 1 ∧ (∀ j < K.getD n 0, collatzStep^[j] n ≠ 1) ∧
      3 * 2 ^ (K.getD n 0 - ((Finset.range (K.getD n 0)).filter
        (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range (K.getD n 0)).filter
        (fun i => collatzStep^[i] n % 2 = 1)).card * n)) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA153330_conjecture2_R2_H1_R1.H1 := by
  intro n k hn h0 h
  obtain ⟨h1, h2, h3⟩ := key n (by omega) h0
  have hk : k = K.getD n 0 := by
    unfold collatzSteps at h
    rw [if_neg (by omega), if_pos ⟨_, h1⟩] at h
    have hk : sInf {k : ℕ | collatzStep^[k] n = 1} = k := Option.some.inj h
    have hmem : collatzStep^[sInf {k : ℕ | collatzStep^[k] n = 1}] n = 1 :=
      Nat.sInf_mem (s := {k : ℕ | collatzStep^[k] n = 1}) ⟨_, h1⟩
    have hle : sInf {k : ℕ | collatzStep^[k] n = 1} ≤ K.getD n 0 :=
      Nat.sInf_le (s := {k : ℕ | collatzStep^[k] n = 1}) h1
    rw [hk] at hmem hle
    by_contra hne
    exact h2 k (by omega) hmem
  subst hk
  exact h3
