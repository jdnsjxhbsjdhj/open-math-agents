import OMAReductions.R_Erdos774_erdos_774_R1

namespace OMA.R_Erdos774_erdos_774_R1_H2_R2

/-- Finite minimax followed by dyadic approximation. For fixed F the number
of possible rows is finite, so rounding errors decay exponentially in n. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ F : Finset ℕ,
    (∀ w : ℕ → ℝ, (∀ x ∈ F, 0 ≤ w x) →
      ∃ S ⊆ F, Set.IsDissociated (↑S : Set ℕ) ∧
        (∑ x ∈ S, w x) ≥ δ * (∑ x ∈ F, w x)) →
    ∀ N : ℕ, ∃ n ≥ N,
    ∃ D : Fin (2 ^ n) → Finset ℕ,
      (∀ i, D i ⊆ F ∧ Set.IsDissociated (↑(D i) : Set ℕ)) ∧
      ∀ x ∈ F, δ * (1 - 1 / (2 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n ≤
        ∑ i, if x ∈ D i then (1 : ℝ) else 0

/-- One-step rounding conjecture. Halve the number of rows with incidence
density loss at most δ / (2(n+1)(n+2)). Rows may be reorganized. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ F : Finset ℕ,
    (∃ D : Fin (2 ^ (n + 1)) → Finset ℕ,
      (∀ i, D i ⊆ F ∧ Set.IsDissociated (↑(D i) : Set ℕ)) ∧
      ∀ x ∈ F, δ * (1 - 1 / (2 * ((↑(n + 1 : ℕ) : ℝ) + 1))) * (2 : ℝ) ^ (n + 1) ≤
        ∑ i, if x ∈ D i then (1 : ℝ) else 0) →
    ∃ D : Fin (2 ^ n) → Finset ℕ,
      (∀ i, D i ⊆ F ∧ Set.IsDissociated (↑(D i) : Set ℕ)) ∧
      ∀ x ∈ F, δ * (1 - 1 / (2 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n ≤
        ∑ i, if x ∈ D i then (1 : ℝ) else 0

theorem main : H1 → H2 → OMA.R_Erdos774_erdos_774_R1.H2 := by
  intro average halve δ hδ
  obtain ⟨N, step⟩ := halve δ hδ
  refine ⟨2 ^ N, by positivity, ?_⟩
  intro F hw
  obtain ⟨n, hn, h⟩ := average δ hδ F hw N
  let P : ℕ → Prop := fun n =>
    ∃ D : Fin (2 ^ n) → Finset ℕ,
      (∀ i, D i ⊆ F ∧ Set.IsDissociated (↑(D i) : Set ℕ)) ∧
      ∀ x ∈ F, δ * (1 - 1 / (2 * ((n : ℝ) + 1))) * (2 : ℝ) ^ n ≤
        ∑ i, if x ∈ D i then (1 : ℝ) else 0
  change P n at h
  have base : P N := by
    induction hn with
    | refl => exact h
    | step hle ih => exact ih (step _ hle F h)
  obtain ⟨D, hd, count⟩ := base
  refine ⟨fun i => ↑(D i), fun i => (hd i).2, ?_⟩
  intro x hx
  apply Set.mem_iUnion.mpr
  by_contra hmiss
  have absent (i : Fin (2 ^ N)) : x ∉ D i := fun hi => hmiss ⟨i, hi⟩
  have bound := count x hx
  simp only [absent, if_false, Finset.sum_const_zero] at bound
  have hp : 0 < δ * (1 - 1 / (2 * ((N : ℝ) + 1))) := by
    apply mul_pos hδ
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < 2 * ((N : ℝ) + 1))]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact (not_lt_of_ge bound) (mul_pos hp (by positivity))

end OMA.R_Erdos774_erdos_774_R1_H2_R2
