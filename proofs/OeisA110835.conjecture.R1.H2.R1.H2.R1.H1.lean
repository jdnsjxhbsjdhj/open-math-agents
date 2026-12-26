import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H2_R1

-- Step OeisA110835.conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA110835.conjecture.R1.H2.R1.H2.R1
-- Credit: @seionwon

namespace OMA_OeisA110835_R1_H2_R1_H2_R1_H1

private lemma gap_le_14 : ∀ p < 301, ∃ d < 14, (p + d + 1).Prime := by decide +kernel

private lemma gap_le_8 : ∀ p < 108, ∃ d < 8, (p + d + 1).Prime := by decide +kernel

end OMA_OeisA110835_R1_H2_R1_H2_R1_H1

open OMA_OeisA110835_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p q hp300 _ _ _ hno n hn9 hpn _
  have hmod : p % n < n := Nat.mod_lt p (by omega)
  by_cases hn13 : 13 ≤ n
  · obtain ⟨d, hd, hpr⟩ := gap_le_14 p (by omega)
    have hqle : q ≤ p + d + 1 := by
      by_contra hlt
      exact hno (p + d + 1) (by omega) (by omega) hpr
    omega
  · have hp108 : p < 108 := by
      have h1 : n ≤ 12 := by omega
      have h2 : n * (n - 3) ≤ 12 * 9 := Nat.mul_le_mul h1 (by omega)
      omega
    obtain ⟨d, hd, hpr⟩ := gap_le_8 p hp108
    have hqle : q ≤ p + d + 1 := by
      by_contra hlt
      exact hno (p + d + 1) (by omega) (by omega) hpr
    omega
