import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1

-- Reduction Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H3.R1.H2.R1
-- Credit: @aasper03
--
-- Applies exact color-reversal symmetry `a'(i, j) = (2n - 2) - a(i, j)` to halve the
-- endpoint range `1 ≤ a(0, N-1) ≤ 2n - 3` to `1 ≤ a(0, N-1) ≤ n - 1` (since reversing
-- colors preserves (TB), (NZ), (WAR), and (WAL)), and separates the finite settled
-- orders n = 6 (endpoint ∈ {2, 3, 4, 5}, bound 40) and n = 7 (endpoint ∈ {1..6}, bound 80)
-- from the remaining regime n ≥ 8 (endpoint ∈ {1..n-1}).

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1

/-- Color-reversal map on `Fin (2 * n - 1)`. -/
private def flipColor {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n - 1)) : Fin (2 * n - 1) :=
  ⟨2 * n - 2 - x.val, by omega⟩

private lemma flipColor_val {n : ℕ} (hn : 1 ≤ n) (x : Fin (2 * n - 1)) :
    (flipColor hn x).val = 2 * n - 2 - x.val := rfl

private theorem normalize_endpoint {n N : ℕ} (hn : 6 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hInt : 1 ≤ (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∧
      (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ 2 * n - 3) :
    ∃ a' : Fin N → Fin N → Fin (2 * n - 1),
      (∀ i j k : Fin N, i < j → j < k →
        (a' i j ≤ a' i k ∧ a' i k ≤ a' j k) ∨ (a' j k ≤ a' i k ∧ a' i k ≤ a' i j)) ∧
      (∀ i j k : Fin N, i < j → j < k →
        (a' i j : ℕ) + 2 ≤ a' j k ∨ (a' j k : ℕ) + 2 ≤ a' i j) ∧
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a' j k₁ : ℕ) = 0 ∧ (a' j k₂ : ℕ) = 2 * n - 2)) ∧
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a' i₁ j : ℕ) = 0 ∧ (a' i₂ j : ℕ) = 2 * n - 2)) ∧
      (1 ≤ (a' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∧
        (a' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ n - 1) ∧
      ((a' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) = (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∨
        (a' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) =
          2 * n - 2 - (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ)) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hle : (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ n - 1
  · exact ⟨a, hTB, hNZ, hWAR, hWAL, ⟨hInt.1, hle⟩, Or.inl rfl⟩
  · let a' : Fin N → Fin N → Fin (2 * n - 1) := fun i j => flipColor hn1 (a i j)
    refine ⟨a', ?_, ?_, ?_, ?_, ?_, Or.inr rfl⟩
    · intro i j k hij hjk
      rcases hTB i j k hij hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        change (flipColor hn1 (a j k)).val ≤ (flipColor hn1 (a i k)).val ∧
          (flipColor hn1 (a i k)).val ≤ (flipColor hn1 (a i j)).val
        simp only [flipColor_val]
        have := (a i j).isLt; have := (a i k).isLt; have := (a j k).isLt
        have : (a i j).val ≤ (a i k).val := h1
        have : (a i k).val ≤ (a j k).val := h2
        omega
      · left
        change (flipColor hn1 (a i j)).val ≤ (flipColor hn1 (a i k)).val ∧
          (flipColor hn1 (a i k)).val ≤ (flipColor hn1 (a j k)).val
        simp only [flipColor_val]
        have := (a i j).isLt; have := (a i k).isLt; have := (a j k).isLt
        have : (a j k).val ≤ (a i k).val := h1
        have : (a i k).val ≤ (a i j).val := h2
        omega
    · intro i j k hij hjk
      rcases hNZ i j k hij hjk with h1 | h2
      · right
        simp only [a', flipColor_val]
        have := (a i j).isLt; have := (a j k).isLt; omega
      · left
        simp only [a', flipColor_val]
        have := (a i j).isLt; have := (a j k).isLt; omega
    · intro j k₁ k₂ hjk₁ hjk₂ ⟨h0, hM⟩
      simp only [a', flipColor_val] at h0 hM
      have := (a j k₁).isLt; have := (a j k₂).isLt
      exact hWAR j k₂ k₁ hjk₂ hjk₁ ⟨by omega, by omega⟩
    · intro i₁ i₂ j hi₁ hi₂ ⟨h0, hM⟩
      simp only [a', flipColor_val] at h0 hM
      have := (a i₁ j).isLt; have := (a i₂ j).isLt
      exact hWAL i₂ i₁ j hi₂ hi₁ ⟨by omega, by omega⟩
    · simp only [a', flipColor_val]; omega

/-- `n = 6` interior case, halved by color-reversal symmetry to endpoints `2..5`. -/
def H1 : Prop :=
  ∀ {N : ℕ}, (hN : 2 ≤ N) → ∀ (a : Fin N → Fin N → Fin 11),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) →
    (2 ≤ (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∧
      (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ 5) →
    N ≤ 40

/-- `n = 7` interior case, halved by color-reversal symmetry to endpoints `1..6`. -/
def H2 : Prop :=
  ∀ {N : ℕ}, (hN : 2 ≤ N) → ∀ (a : Fin N → Fin N → Fin 13),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 12)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 12)) →
    (1 ≤ (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∧
      (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ 6) →
    N ≤ 80

/-- `n ≥ 8` interior case, halved by color-reversal symmetry to endpoints `1..n-1`. -/
def H3 : Prop :=
  ∀ {n N : ℕ}, (hn : 8 ≤ n) → (hN : 2 ≤ N) →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
      (1 ≤ (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ∧
        (a ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) ≤ n - 1) →
      N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1.H2 := by
  intro h6 h7 h8 n N hn hN a hTB hNZ hWAR hWAL hInt hNe6
  obtain ⟨a', hTB', hNZ', hWAR', hWAL', hInt', hval⟩ :=
    normalize_endpoint hn hN a hTB hNZ hWAR hWAL hInt
  by_cases hn6 : n = 6
  · subst n
    have ⟨hne1, hne9⟩ := hNe6 rfl
    have h2 : 2 ≤ (a' ⟨0, by omega⟩ ⟨N - 1, by omega⟩ : ℕ) := by
      rcases hval with hv | hv <;> omega
    exact h6 hN a' hTB' hNZ' hWAR' hWAL' ⟨h2, hInt'.2⟩
  by_cases hn7 : n = 7
  · subst n
    exact h7 hN a' hTB' hNZ' hWAR' hWAL' hInt'
  exact h8 (by omega) hN a' hTB' hNZ' hWAR' hWAL' hInt'

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1
