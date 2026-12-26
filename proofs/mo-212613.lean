import OMAStatements.S_mo_212613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212613.main := by
  have hχ : ∀ (d : ℕ) (h : ℕ → ℤ), h 0 = 1 → (∀ i : ℕ, 1 ≤ i → i ≤ d → h i = 0) →
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * h i = 1 := by
    intro d h h0 hz
    rw [Finset.sum_range_succ']
    have hsum0 : ∑ k ∈ Finset.range d, (-1 : ℤ) ^ (k + 1) * h (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hz (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), mul_zero]
    rw [hsum0, zero_add]; simp [h0]
  refine ⟨hχ, ?_, ?_, ?_, fun g i hg hi ↦ by omega⟩
  · intro d h h0 hne
    by_contra hall
    push Not at hall
    exact hne (hχ d h h0 hall)
  · intro g h hsym hpure i hi hlt
    have h0i : h 0 i = 0 := hpure 0 i (by omega) (by omega)
    exact ⟨h0i, by rw [hsym, h0i]⟩
  · intro g
    constructor
    · rintro ⟨i, hi, hlt⟩; omega
    · intro hg; exact ⟨1, by omega, by omega⟩
