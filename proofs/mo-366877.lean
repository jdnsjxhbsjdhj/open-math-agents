import OMAStatements.S_mo_366877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366877.main := by
  constructor
  · intro a b n ha hb
    dsimp only
    have h2u : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
    have hval : ∃ _ : Unit, (Even n → (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = 1) ∧
        (Odd n → (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = -1) := by
      refine ⟨(), ?_, ?_⟩
      · rintro ⟨k, rfl⟩
        rw [show k + k = 2 * k by ring, zpow_mul, h2u, one_zpow]; rfl
      · rintro ⟨k, rfl⟩
        rw [zpow_add, zpow_mul, h2u, one_zpow, one_mul, zpow_one]; rfl
    obtain ⟨_, hev, hod⟩ := hval
    have hcases : (Even n ∧ (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = 1) ∨
        (Odd n ∧ (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = -1) :=
      (Int.even_or_odd n).elim (fun h ↦ Or.inl ⟨h, hev h⟩) (fun h ↦ Or.inr ⟨h, hod h⟩)
    have hab : a * b = 1 ∨ a * b = -1 := sq_eq_one_iff.mp (by rw [mul_pow, ha, hb]; norm_num)
    rcases hcases with ⟨he, hε⟩ | ⟨ho, hε⟩
    · have hno : ¬ Odd n := Int.not_odd_iff_even.mpr he
      rcases hab with h1 | h1 <;> simp [h1, hε, he, hno]
    · have hne : ¬ Even n := Int.not_even_iff_odd.mpr ho
      rcases hab with h1 | h1 <;> simp [h1, hε, ho, hne]
  · intro K G ι _ _ η L
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      have h := hc 1 1
      simp [map_one] at h
      exact h
    · intro x g h
      simp [map_mul, Units.val_mul]; ring
    · intro c₁ c₂ t hc₁ hc₂ hL₁ hL₂
      have h1_0 : c₁ 1 = 0 := by have h := hc₁ 1 1; simp [map_one] at h; exact h
      have h2_0 : c₂ 1 = 0 := by have h := hc₂ 1 1; simp [map_one] at h; exact h
      refine ⟨fun g h ↦ ⟨by rw [h1_0, h2_0]; ring, ?_⟩, fun i g hg ↦ by rw [hL₁ i g hg, hL₂ i g hg]; ring⟩
      rw [hc₁ g h, hc₂ g h]; ring
    · intro x
      constructor
      · intro h
        by_cases hx : x = 0
        · exact Or.inl hx
        · refine Or.inr fun i g hg ↦ ?_
          have := h i g hg
          have hsub : ((η g : K) - 1) * x = 0 := by linear_combination this
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hx)
      · rintro (rfl | h) i g hg
        · ring
        · rw [h i g hg]; ring
