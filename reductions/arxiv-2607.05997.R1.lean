import OMAStatements.S_arxiv_2607_05997

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2607_05997_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (α : ℝ) (P : OMA.S_arxiv_2607_05997.Polynomial n),
    (α ≤ 0 ∨ (n : ℝ) < α) →
    2 ≤ m → m ≤ n →
    (∀ x : OMA.S_arxiv_2607_05997.RealCoordinates n,
      ‖x‖ < 1 → OMA.S_arxiv_2607_05997.evaluate P x ≠ 0) →
    let boundaryZeros : Set (OMA.S_arxiv_2607_05997.RealCoordinates n) :=
      {x | ‖x‖ = 1 ∧ OMA.S_arxiv_2607_05997.evaluate P x = 0}
    OMA.S_arxiv_2607_05997.ContainsPatch boundaryZeros (m - 1) →
    (∀ d : ℕ, m - 1 < d → ¬ OMA.S_arxiv_2607_05997.ContainsPatch boundaryZeros d) →
    (OMA.S_arxiv_2607_05997.IsCyclic α P ↔ α ≤ (2 * (n : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2)

def H2 : Prop :=
  ∀ (n m : ℕ) (α : ℝ) (P : OMA.S_arxiv_2607_05997.Polynomial n),
    (0 < α ∧ α ≤ (n : ℝ)) →
    2 ≤ m → m ≤ n →
    (∀ x : OMA.S_arxiv_2607_05997.RealCoordinates n,
      ‖x‖ < 1 → OMA.S_arxiv_2607_05997.evaluate P x ≠ 0) →
    let boundaryZeros : Set (OMA.S_arxiv_2607_05997.RealCoordinates n) :=
      {x | ‖x‖ = 1 ∧ OMA.S_arxiv_2607_05997.evaluate P x = 0}
    OMA.S_arxiv_2607_05997.ContainsPatch boundaryZeros (m - 1) →
    (∀ d : ℕ, m - 1 < d → ¬ OMA.S_arxiv_2607_05997.ContainsPatch boundaryZeros d) →
    (OMA.S_arxiv_2607_05997.IsCyclic α P ↔ α ≤ (2 * (n : ℝ) - ((m - 1 : ℕ) : ℝ)) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_05997.main := by
  intro h1 h2 n m α P hm hmn hnozero boundaryZeros hpatch hmax
  rcases le_or_gt α 0 with hα0 | hα0
  · exact h1 n m α P (Or.inl hα0) hm hmn hnozero hpatch hmax
  · rcases le_or_gt α (n : ℝ) with hαn | hαn
    · exact h2 n m α P ⟨hα0, hαn⟩ hm hmn hnozero hpatch hmax
    · exact h1 n m α P (Or.inr hαn) hm hmn hnozero hpatch hmax

end OMA.R_arxiv_2607_05997_R1
