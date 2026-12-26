import OMAReductions.R_Erdos120_erdos_120_R2_H2_R2

/-!
A grid deletion reduction. Anchor a positive copy at its first point y.
At each requested accuracy only finitely many terms need to be tested.
The mesh d for marking spatial cells is independent of the log cover mesh ρ.
-/

namespace OMA.R_Erdos120_erdos_120_R2_H2_R2_H2_R1

open Set Filter Topology MeasureTheory

/-- Single-window hitting problem. Mark a sparse set of cells so every
positive prefix anchored in the unit interval hits a mark, except on
a cheap family of log intervals. Cells outside the unit interval may be marked. -/
def H1 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∀ k : ℕ, ∃ m : ℕ, 2 ≤ m ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∃ S : Finset ℤ, S.card * d < δ ∧
      ∃ N : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Finset ℝ,
        (C.card : ℝ) ^ m * (2 * ρ) ^ (m - 1) < ε ∧
        ∀ u ∈ Icc (-(k : ℝ) - 1) (-(k : ℝ) + 2), ∀ y ∈ Icc (0 : ℝ) 1,
          (∃ c ∈ C, u ∈ Icc c (c + ρ)) ∨
          ∃ n ≤ N, ⌊(y + Real.exp u * (b n - 1)) / d⌋ ∈ S

/-- Countable symmetric grid deletion. Summable budgets suffice since
each half-open cell and its reflection admit open enlargements of total
length at most four times the mesh. -/
def H2 : Prop :=
  ∃ δ : ℕ × ℕ → ℝ, (∀ i, 0 < δ i) ∧
    ∀ (d : ℕ × ℕ → ℝ) (S : ℕ × ℕ → Finset ℤ),
      (∀ i, 0 < d i) → (∀ i, (S i).card * d i < δ i) →
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Icc (0 : ℝ) 1 ∧ 0 < volume K ∧
        ∀ i : ℕ × ℕ, ∀ z ∈ K, ⌊z / d i⌋ ∉ S i ∧ ⌊(1 - z) / d i⌋ ∉ S i

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2_H2_R2.H2 := by
  intro hit del b hb hp h0 hh ht
  obtain ⟨δ, hδ, keep⟩ := del
  choose m hm test using hit b hb hp h0 hh ht
  have stages := fun i : ℕ × ℕ =>
    test i.1 (δ i) (1 / ((i.2 : ℝ) + 1)) (hδ i) (by positivity)
  choose d hd S hS N ρ hρ C cost cover using stages
  obtain ⟨K, hc, hi, hv, avoid⟩ := keep d S hd hS
  refine ⟨K, hc, hi, hv, ?_⟩
  intro k
  refine ⟨m k, hm k, ?_⟩
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let i : ℕ × ℕ := (k, j)
  refine ⟨ρ i, hρ i, C i, ?_, (cost i).trans hj⟩
  rintro u hu ⟨x, hx | hx⟩
  · have pts (n : ℕ) : Real.exp u * b n + x ∈ K := hx ⟨_, ⟨n, rfl⟩, rfl⟩
    rcases cover i u hu _ (hi (pts 0)) with good | ⟨n, _, bad⟩
    · exact good
    · rw [h0, show Real.exp u * 1 + x + Real.exp u * (b n - 1) =
          Real.exp u * b n + x by ring] at bad
      exact ((avoid i _ (pts n)).1 bad).elim
  · have pts (n : ℕ) : -(Real.exp u) * b n + x ∈ K := hx ⟨_, ⟨n, rfl⟩, rfl⟩
    have hy : 1 - (-(Real.exp u) * b 0 + x) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hi (pts 0)).2, sub_le_self _ (hi (pts 0)).1⟩
    rcases cover i u hu _ hy with good | ⟨n, _, bad⟩
    · exact good
    · rw [h0, show 1 - (-(Real.exp u) * 1 + x) + Real.exp u * (b n - 1) =
          1 - (-(Real.exp u) * b n + x) by ring] at bad
      exact ((avoid i _ (pts n)).2 bad).elim

end OMA.R_Erdos120_erdos_120_R2_H2_R2_H2_R1
