import OMAStatements.S_mo_240275
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_240275.main := by
  dsimp only
  have hev : ∀ d : ℕ, 2 ∣ (d - 1) * (d - 2) := fun d ↦ by
    by_cases hd : d ≤ 1
    · have : d - 1 = 0 := by omega
      simp [this]
    · rcases Nat.even_or_odd (d - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨(d - 1) * m, by rw [hm]; ring⟩
      · have h1 : d - 1 = 2 * (m + 1) := by omega
        exact ⟨(m + 1) * (d - 2), by rw [h1]; ring⟩
  have h2g : ∀ d : ℕ, 1 ≤ d → 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) := fun d _ ↦ by
    obtain ⟨k, hk⟩ := hev d; omega
  refine ⟨by decide, fun d₁ d₂ _ h12 ↦ ?_, fun d₁ d₂ hd1 h12 ↦ ?_, h2g,
    fun δ hδ ↦ ⟨fun h1 ↦ by change 3 - δ ≤ 2; omega, fun h2 ↦ by change 3 - δ ≤ 1; omega⟩,
    fun X C mem gen B hcov B' hBB x ↦ ?_⟩
  · have hmul : (d₁ - 1) * (d₁ - 2) ≤ (d₂ - 1) * (d₂ - 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have h1 : 2 * ((d₁ - 1) * (d₁ - 2) / 2) = (d₁ - 1) * (d₁ - 2) := h2g d₁ (by omega)
    have h2 : 2 * ((d₂ - 1) * (d₂ - 2) / 2) = (d₂ - 1) * (d₂ - 2) := h2g d₂ (by omega)
    have hlt : (d₁ - 1) * (d₁ - 2) < (d₂ - 1) * (d₂ - 2) := by
      have ha : d₁ - 1 < d₂ - 1 := by omega
      have hb : d₁ - 2 ≤ d₂ - 2 := by omega
      have hc : 0 < d₂ - 2 := by omega
      nlinarith
    omega
  · obtain ⟨c, hxc, hcb⟩ := hcov x
    exact ⟨c, hxc, le_trans hcb hBB⟩
