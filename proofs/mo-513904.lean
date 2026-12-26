import OMAStatements.S_mo_513904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513904.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    have h1 : |4 * A ^ 3| = 4 * |A| ^ 3 := by rw [abs_mul, abs_pow]; norm_num
    have h2 : |27 * B ^ 2| = 27 * B ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg B)]; norm_num
    have htri : |4 * A ^ 3 + 27 * B ^ 2| ≤ 4 * |A| ^ 3 + 27 * B ^ 2 := by
      calc |4 * A ^ 3 + 27 * B ^ 2|
          ≤ |4 * A ^ 3| + |27 * B ^ 2| := abs_add_le _ _
        _ = 4 * |A| ^ 3 + 27 * B ^ 2 := by rw [h1, h2]
    have hle1 : 4 * |A| ^ 3 ≤ max (4 * |A| ^ 3) (27 * B ^ 2) := le_max_left _ _
    have hle2 : 27 * B ^ 2 ≤ max (4 * |A| ^ 3) (27 * B ^ 2) := le_max_right _ _
    calc |-16 * (4 * A ^ 3 + 27 * B ^ 2)|
        = 16 * |4 * A ^ 3 + 27 * B ^ 2| := by rw [abs_mul]; norm_num
      _ ≤ 16 * (4 * |A| ^ 3 + 27 * B ^ 2) := by linarith
      _ ≤ 32 * max (4 * |A| ^ 3) (27 * B ^ 2) := by linarith
  · intro u A B
    have hu12_nn : 0 ≤ u ^ 12 := by
      have : u ^ 12 = (u ^ 6) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hu4_nn : 0 ≤ u ^ 4 := by
      have : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    constructor
    · rw [abs_mul, abs_of_nonneg hu4_nn]
      rw [show 4 * (u ^ 4 * |A|) ^ 3 = u ^ 12 * (4 * |A| ^ 3) by ring,
          show 27 * (u ^ 6 * B) ^ 2 = u ^ 12 * (27 * B ^ 2) by ring,
          mul_max_of_nonneg _ _ hu12_nn]
    · ring
  · intro X
    refine (Set.Finite.prod (Set.finite_Icc (-X) X) (Set.finite_Icc (-X) X)).subset ?_
    rintro ⟨A, B⟩ hAB
    have hA : 4 * |A| ^ 3 ≤ X := le_trans (le_max_left _ _) hAB
    have hB : 27 * B ^ 2 ≤ X := le_trans (le_max_right _ _) hAB
    have hA_le : |A| ≤ X := by
      have hcube : |A| ≤ |A| ^ 3 := by
        have hnn : 0 ≤ |A| := abs_nonneg A
        by_cases h0 : |A| = 0
        · simp [h0]
        · have h1 : 1 ≤ |A| := by omega
          have hsqA : |A| ≤ |A| ^ 2 := by nlinarith
          nlinarith
      nlinarith [abs_nonneg A]
    have hB_le : |B| ≤ X := by
      have hsq : |B| ≤ B ^ 2 := by
        have hnn : 0 ≤ |B| := abs_nonneg B
        by_cases h0 : |B| = 0
        · simp [h0, sq_nonneg]
        · have h1 : 1 ≤ |B| := by omega
          have : B ^ 2 = |B| ^ 2 := (sq_abs B).symm
          rw [this]; nlinarith
      nlinarith [abs_nonneg B]
    exact ⟨abs_le.mp hA_le, abs_le.mp hB_le⟩
