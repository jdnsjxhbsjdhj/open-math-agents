import OMAReductions.R_oeis_a076980_R1_H1_R1_H1_R1

/-!
Proof of `OMA.R_oeis_a076980_R1_H1_R1_H1_R1.H1` by monotonicity of `y ↦ 3 ^ y + y ^ 3`
and kernel-verified incremental evaluation over `100 ≤ k ≤ 300`.
-/

namespace OMA.Proof_oeis_a076980_R1_H1_R1_H1_R1_H1

private def f (y : ℕ) : ℕ := 3 ^ y + y ^ 3

private theorem f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b :=
  Nat.add_le_add (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_left h 3)

private theorem step_of_bracket {k y0 y : ℕ}
    (hlt : f y0 < 10 ^ k) (hge : 10 ^ k + k ^ 10 ≤ f (y0 + 1)) (h : 10 ^ k ≤ f y) :
    10 ^ k + k ^ 10 ≤ f y := by
  have hy : y0 + 1 ≤ y := by
    by_contra hlt'
    have hle : y ≤ y0 := by omega
    have := f_mono hle
    omega
  exact le_trans hge (f_mono hy)

private def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | steps + 1, k, p10, y, p3 =>
    if p3 * 9 + (y + 2) ^ 3 < p10 then
      decide (p10 + k ^ 10 ≤ p3 * 27 + (y + 3) ^ 3) &&
        check steps (k + 1) (p10 * 10) (y + 3) (p3 * 27)
    else
      decide (p3 * 3 + (y + 1) ^ 3 < p10) &&
        decide (p10 + k ^ 10 ≤ p3 * 9 + (y + 2) ^ 3) &&
        check steps (k + 1) (p10 * 10) (y + 2) (p3 * 9)

private theorem check_sound :
    ∀ steps k p10 y p3,
      p10 = 10 ^ k → p3 = 3 ^ y → check steps k p10 y p3 = true →
      ∀ m, k ≤ m → m < k + steps → ∀ z, 10 ^ m ≤ f z → 10 ^ m + m ^ 10 ≤ f z
  | 0, k, _, _, _, _, _, _, m, hlo, hhi, _, _ => by omega
  | steps + 1, k, p10, y, p3, hp10, hp3, hchk, m, hlo, hhi, z, hz => by
    unfold check at hchk
    split at hchk
    · rename_i hlt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hge, hnext⟩
      by_cases hm : m = k
      · subst hm
        have hp3_2 : 3 ^ (y + 2) = p3 * 9 := by rw [hp3, Nat.pow_add]
        have hp3_3 : 3 ^ (y + 2 + 1) = p3 * 27 := by rw [hp3, Nat.pow_add, Nat.pow_succ]; omega
        have hlt' : f (y + 2) < 10 ^ m := by
          unfold f; rw [hp3_2, ← hp10]; exact hlt
        have hge' : 10 ^ m + m ^ 10 ≤ f (y + 2 + 1) := by
          unfold f; rw [hp3_3, ← hp10]; exact hge
        exact step_of_bracket hlt' hge' hz
      · exact check_sound steps (k + 1) (p10 * 10) (y + 3) (p3 * 27)
          (by rw [hp10, Nat.pow_succ])
          (by rw [hp3, Nat.pow_add])
          hnext m (by omega) (by omega) z hz
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlt, hge⟩, hnext⟩
      by_cases hm : m = k
      · subst hm
        have hp3_1 : 3 ^ (y + 1) = p3 * 3 := by rw [hp3, Nat.pow_succ]
        have hp3_2 : 3 ^ (y + 1 + 1) = p3 * 9 := by rw [hp3, Nat.pow_succ, Nat.pow_succ]; omega
        have hlt' : f (y + 1) < 10 ^ m := by
          unfold f; rw [hp3_1, ← hp10]; exact hlt
        have hge' : 10 ^ m + m ^ 10 ≤ f (y + 1 + 1) := by
          unfold f; rw [hp3_2, ← hp10]; exact hge
        exact step_of_bracket hlt' hge' hz
      · exact check_sound steps (k + 1) (p10 * 10) (y + 2) (p3 * 9)
          (by rw [hp10, Nat.pow_succ])
          (by rw [hp3, Nat.pow_add])
          hnext m (by omega) (by omega) z hz

private theorem check_201 : check 201 100 (10 ^ 100) 208 (3 ^ 208) = true := by
  decide +kernel

end OMA.Proof_oeis_a076980_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H1_R1.H1 := by
  intro k y hhi hlo _ _ _ _ h
  exact OMA.Proof_oeis_a076980_R1_H1_R1_H1_R1_H1.check_sound
    201 100 (10 ^ 100) 208 (3 ^ 208) rfl rfl
    OMA.Proof_oeis_a076980_R1_H1_R1_H1_R1_H1.check_201
    k hlo (by omega) y h
