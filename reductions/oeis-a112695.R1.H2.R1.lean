import OMAReductions.R_oeis_a112695_R1

/-!
# Reduction oeis-a112695.R1.H2.R1: the Collatz tail reduced to descent in four residue classes mod 32

Every `n ≥ 1000` reaches `4, 2, 1` once every `n ≥ 1000` has some iterate below `n`
(strong induction, with the finite check below `1000` as base). Descent is proved here for every
residue class modulo `32` except `7, 15, 27, 31`:
`n` even (1 step), `n ≡ 1 mod 4` (3 steps), `n ≡ 3 mod 16` (6 steps), `n ≡ 11, 23 mod 32` (8 steps).

* `H1`: descent for `n ≥ 1000` with `n ≡ 7, 15, 31 (mod 32)`.
* `H2`: descent for `n ≥ 1000` with `n ≡ 27 (mod 32)`.
-/

-- Reduction oeis-a112695.R1.H2.R1 of step oeis-a112695.R1.H2
-- Credit: @SirMacke
-- The finite check below 1000 follows proofs/oeis-a112695.R1.H1.lean of this repository.

namespace OMA.R_oeis_a112695_R1_H2_R1

open OMA.S_oeis_a112695

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 31) → ∃ k : ℕ, collatz^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 32 = 27 → ∃ k : ℕ, collatz^[k] n < n

lemma collatz_eq (n : ℕ) : collatz n = if n % 2 = 0 then n / 2 else 3 * n + 1 := by
  unfold collatz
  by_cases h : n % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h]
  · rw [if_neg (by rwa [Nat.even_iff]), if_neg h]

lemma collatz_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ collatz n := by
  rw [collatz_eq]; split_ifs <;> omega

lemma iterate_pos {n : ℕ} (h : 1 ≤ n) : ∀ k, 1 ≤ collatz^[k] n := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact collatz_pos ih

lemma descent_11 (a : ℕ) : collatz^[8] (32 * a + 11) < 32 * a + 11 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show collatz (32 * a + 11) = 96 * a + 34 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (96 * a + 34) = 48 * a + 17 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (48 * a + 17) = 144 * a + 52 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (144 * a + 52) = 72 * a + 26 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (72 * a + 26) = 36 * a + 13 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (36 * a + 13) = 108 * a + 40 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (108 * a + 40) = 54 * a + 20 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (54 * a + 20) = 27 * a + 10 by rw [collatz_eq]; split_ifs <;> omega]
  omega

lemma descent_23 (a : ℕ) : collatz^[8] (32 * a + 23) < 32 * a + 23 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show collatz (32 * a + 23) = 96 * a + 70 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (96 * a + 70) = 48 * a + 35 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (48 * a + 35) = 144 * a + 106 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (144 * a + 106) = 72 * a + 53 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (72 * a + 53) = 216 * a + 160 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (216 * a + 160) = 108 * a + 80 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (108 * a + 80) = 54 * a + 40 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (54 * a + 40) = 27 * a + 20 by rw [collatz_eq]; split_ifs <;> omega]
  omega

lemma descent_1 (a : ℕ) (ha : 1 ≤ a) : collatz^[3] (4 * a + 1) < 4 * a + 1 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show collatz (4 * a + 1) = 12 * a + 4 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (12 * a + 4) = 6 * a + 2 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (6 * a + 2) = 3 * a + 1 by rw [collatz_eq]; split_ifs <;> omega]
  omega

lemma descent_3 (a : ℕ) : collatz^[6] (16 * a + 3) < 16 * a + 3 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [show collatz (16 * a + 3) = 48 * a + 10 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (48 * a + 10) = 24 * a + 5 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (24 * a + 5) = 72 * a + 16 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (72 * a + 16) = 36 * a + 8 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (36 * a + 8) = 18 * a + 4 by rw [collatz_eq]; split_ifs <;> omega]
  rw [show collatz (18 * a + 4) = 9 * a + 2 by rw [collatz_eq]; split_ifs <;> omega]
  omega

/-- Descent for every residue class modulo `32` other than `7, 15, 27, 31`. -/
lemma descent_easy (n : ℕ) (h : 2 ≤ n) (h7 : n % 32 ≠ 7) (h15 : n % 32 ≠ 15)
    (h27 : n % 32 ≠ 27) (h31 : n % 32 ≠ 31) : ∃ k : ℕ, collatz^[k] n < n := by
  have e0 : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 32 = 11 ∨ n % 32 = 23 := by omega
  rcases e0 with e | e | e | e | e
  · refine ⟨1, ?_⟩
    simp only [Function.iterate_one, collatz_eq]
    split_ifs <;> omega
  · exact ⟨3, by have := descent_1 (n / 4) (by omega); rwa [show 4 * (n / 4) + 1 = n by omega] at this⟩
  · exact ⟨6, by have := descent_3 (n / 16); rwa [show 16 * (n / 16) + 3 = n by omega] at this⟩
  · exact ⟨8, by have := descent_11 (n / 32); rwa [show 32 * (n / 32) + 11 = n by omega] at this⟩
  · exact ⟨8, by have := descent_23 (n / 32); rwa [show 32 * (n / 32) + 23 = n by omega] at this⟩

/-- Finite check below `1000` (the same computation as `proofs/oeis-a112695.R1.H1.lean`). -/
lemma small_case : ∀ n < 1000, 1 ≤ n →
    (Nat.rec (fun _ => false) (fun _ f n => n == 1 || f (collatz n)) 200 : ℕ → Bool) n = true := by
  decide +kernel

lemma chk_sound : ∀ f n,
    (Nat.rec (fun _ => false) (fun _ f n => n == 1 || f (collatz n)) f : ℕ → Bool) n = true →
    ∃ k, collatz^[k] n = 1 := by
  intro f
  induction f with
  | zero => intro n h; simp at h
  | succ f ih =>
    intro n h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem main : H1 → H2 → OMA.R_oeis_a112695_R1.H2 := by
  intro h1 h2
  have key : ∀ n, 1 ≤ n → ∃ k, IsInCollatzCycle (collatz^[k] n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hs : n < 1000
      · obtain ⟨k, hk⟩ := chk_sound 200 n (small_case n hs hn)
        exact ⟨k, by rw [hk]; right; right; rfl⟩
      · have hd : ∃ k : ℕ, collatz^[k] n < n := by
          by_cases a : n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 31
          · exact h1 n (by omega) a
          · by_cases b : n % 32 = 27
            · exact h2 n (by omega) b
            · exact descent_easy n (by omega) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨k, hk⟩ := hd
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  intro n hn
  exact key n (by omega)

end OMA.R_oeis_a112695_R1_H2_R1
