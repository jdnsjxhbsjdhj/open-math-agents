import OMAStatements.S_mo_401049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401049.main := by
  constructor
  · intro C P X f g
    refine ⟨fun hsurj ⟨p₁, p₂, hne⟩ ↦ ?_, fun ⟨c₁, c₂, hne⟩ hinj ↦ ⟨c₁, c₂, fun h ↦ hne (hinj h)⟩⟩
    obtain ⟨c₁, hc₁⟩ := hsurj p₁
    obtain ⟨c₂, hc₂⟩ := hsurj p₂
    exact ⟨c₁, c₂, by rw [hc₁, hc₂]; exact hne⟩
  · intro d
    by_cases hd : d ≤ 5
    · interval_cases d <;> decide
    · have hge : 12 ≤ (d - 1) * (d - 2) :=
        Nat.mul_le_mul (show 4 ≤ d - 1 by omega) (show 3 ≤ d - 2 by omega)
      omega
