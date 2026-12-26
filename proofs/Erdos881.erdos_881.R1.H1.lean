import OMAReductions.R_Erdos881_erdos_881_R1

-- Credit: @Haruzame0
-- The reduction suggests removing a tail of multiples of three.

open Filter Set
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos881_erdos_881_R1.H1 := by
  intro k A hA hk
  obtain rfl : k = 1 := by
    have := hA.1.ne_zero
    omega
  have h : ∀ᶠ n in atTop, n ∈ A := by
    have h := hA.1
    change ∀ᶠ n in Filter.cofinite, n ∈ (1 : ℕ) • A at h
    rwa [Filter.cofinite_eq_atTop, one_nsmul] at h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  have hb : Function.Injective fun t => 3 * (M + t) := fun t u h => by simp at h; omega
  refine ⟨Set.range fun t => 3 * (M + t), ?_, Set.infinite_range_of_injective hb, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hM _ (show M ≤ 3 * (M + t) by omega)
  change ∀ᶠ n in Filter.cofinite, n ∈ (2 : ℕ) • _
  rw [Filter.cofinite_eq_atTop, two_nsmul]
  have hmem (z : ℕ) (hz : M ≤ z) (hz3 : z % 3 ≠ 0) :
      z ∈ A \ Set.range fun t => 3 * (M + t) :=
    ⟨hM z hz, by rintro ⟨t, h⟩; dsimp only at h; omega⟩
  filter_upwards [eventually_ge_atTop (4 * M + 2)] with n hn
  obtain ⟨x, h1, h2, h3, h4, h5⟩ : ∃ x, M ≤ x ∧ x % 3 ≠ 0 ∧ M ≤ n - x ∧ (n - x) % 3 ≠ 0 ∧ x ≤ n := by
    by_cases h : n % 3 = 1
    exacts [⟨3 * M + 2, by omega⟩, ⟨3 * M + 1, by omega⟩]
  exact ⟨x, hmem x h1 h2, n - x, hmem _ h3 h4, Nat.add_sub_of_le h5⟩
