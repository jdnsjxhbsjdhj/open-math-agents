import OMAReductions.R_oeis_a070993_R1

namespace OMA.R_oeis_a070993_R1_H2_R1

open OMA.S_oeis_a070993

/-- Exact `n = 1` hit `1 → 4 → 2` (with `1` odd step) and proof that every hit for `n ≥ 2` requires `i ≥ 3` steps. -/
def H1 : Prop :=
  (T^[2] 1 = 1 + 1 ∧ ((Finset.range 2).filter fun j => T^[j] 1 % 2 ≠ 0).card ≤ 1) ∧
  (∀ n i : ℕ, 2 ≤ n → T^[i] n = n + 1 → 3 ≤ i)

/-- Uniform odd-step bound restricted to `n ≥ 2` and path lengths `i ≥ 3`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → (∃ i : ℕ, 3 ≤ i ∧ T^[i] n = n + 1) →
    ∃ i : ℕ, T^[i] n = n + 1 ∧ ((Finset.range i).filter fun j => T^[j] n % 2 ≠ 0).card ≤ K

theorem main : H1 → H2 → OMA.R_oeis_a070993_R1.H2 := by
  rintro ⟨⟨h1hit, h1card⟩, hmin⟩ ⟨K, hK⟩
  refine ⟨max K 1, fun n hn ⟨i, hi⟩ => ?_⟩
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · exact ⟨2, h1hit, le_trans h1card (le_max_right K 1)⟩
  · obtain ⟨j, hj, hle⟩ := hK n hn2 ⟨i, hmin n i hn2 hi, hi⟩
    exact ⟨j, hj, le_trans hle (le_max_left K 1)⟩

end OMA.R_oeis_a070993_R1_H2_R1
