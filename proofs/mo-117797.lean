import OMAStatements.S_mo_117797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117797.main := by
  dsimp only
  have hev1 : ∀ g : ℕ, 2 ∣ g * (g + 1) := fun g ↦ by
    rcases Nat.even_or_odd g with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hdiff : ∀ g : ℕ, 2 ≤ g →
      g * (g + 1) / 2 - (2 * g - 1) = (g - 1) * (g - 2) / 2 := fun g hg ↦ by
    have hev2 : 2 ∣ (g - 1) * (g - 2) := by
      have h := hev1 (g - 2)
      have heq : g - 2 + 1 = g - 1 := by omega
      rw [heq, mul_comm] at h; exact h
    obtain ⟨a, ha⟩ := hev1 g
    obtain ⟨b, hb⟩ := hev2
    have hmul : 2 * a = 2 * (b + (2 * g - 1)) := by
      rw [← ha, show 2 * (b + (2 * g - 1)) = (g - 1) * (g - 2) + 2 * (2 * g - 1) by omega]
      zify [hg, show 1 ≤ g by omega, show 1 ≤ 2 * g by omega]; ring
    have ha_div : g * (g + 1) / 2 = a := by omega
    have hb_div : (g - 1) * (g - 2) / 2 = b := by omega
    omega
  have hdiffM : ∀ g : ℕ, 2 ≤ g →
      g * (g + 1) / 2 - (3 * g - 3) = (g - 2) * (g - 3) / 2 := fun g hg ↦ by
    by_cases hg2 : g = 2
    · subst hg2; decide
    · have hg3 : 3 ≤ g := by omega
      have hev2 : 2 ∣ (g - 2) * (g - 3) := by
        have h := hev1 (g - 3)
        have heq : g - 3 + 1 = g - 2 := by omega
        rw [heq, mul_comm] at h; exact h
      obtain ⟨a, ha⟩ := hev1 g
      obtain ⟨b, hb⟩ := hev2
      have hmul : 2 * a = 2 * (b + (3 * g - 3)) := by
        rw [← ha, show 2 * (b + (3 * g - 3)) = (g - 2) * (g - 3) + 2 * (3 * g - 3) by omega]
        zify [hg, hg3, show 3 ≤ 3 * g by omega]; ring
      have ha_div : g * (g + 1) / 2 = a := by omega
      have hb_div : (g - 2) * (g - 3) / 2 = b := by omega
      omega
  refine ⟨fun g hg ↦ ?_, by decide, by decide, by decide, fun g hg ↦ ?_⟩
  · have hM_le : 3 * g - 3 ≤ g * (g + 1) / 2 := by
      obtain ⟨a, ha⟩ := hev1 g
      have hmul : 2 * (3 * g - 3) ≤ g * (g + 1) := by
        have hgZ : (2 : ℤ) ≤ g := by exact_mod_cast hg
        zify [show 3 ≤ 3 * g by omega]
        have hnn : (0 : ℤ) ≤ ((g : ℤ) - 2) * ((g : ℤ) - 3) := by
          by_cases hg2 : g = 2
          · subst hg2; norm_num
          · exact mul_nonneg (by omega) (by omega)
        nlinarith [hnn]
      omega
    exact ⟨by omega, hM_le, by omega, hdiff g hg, hdiffM g hg⟩
  · rw [hdiff g hg]
    constructor
    · intro h3
      have hge : 6 ≤ (g - 1) * (g - 2) := by omega
      have hlt : (g - 1) * (g - 2) < 8 := by omega
      have hle4 : g ≤ 4 := by
        by_contra h5; push Not at h5
        have : 12 ≤ (g - 1) * (g - 2) := Nat.mul_le_mul (show 4 ≤ g - 1 by omega) (show 3 ≤ g - 2 by omega)
        omega
      interval_cases g <;> omega
    · rintro rfl; decide
