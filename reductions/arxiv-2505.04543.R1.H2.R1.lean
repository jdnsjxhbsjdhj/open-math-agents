import OMAReductions.R_arxiv_2505_04543_R1

/-!
Split tail 0 < h at h = 300.
-/

namespace OMA.R_arxiv_2505_04543_R1_H2_R1

def H1 : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ 300 → ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      G.Connected →
      h * G.maxDegree + 1 < Fintype.card V →
      ¬ (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
          ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
            G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

def H2 : Prop :=
  ∀ h : ℕ, 300 < h → ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      G.Connected →
      h * G.maxDegree + 1 < Fintype.card V →
      ¬ (∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          {j : Fin (Fintype.card V) | j < i ∧ G.Adj (e j) (e i)}.ncard ≤ h ∧
          ∀ j₁ j₂ : Fin (Fintype.card V), j₁ < i → j₂ < i → j₁ ≠ j₂ →
            G.Adj (e j₁) (e i) → G.Adj (e j₂) (e i) → G.Adj (e j₁) (e j₂)) →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card

theorem main : H1 → H2 → OMA.R_arxiv_2505_04543_R1.H2 := by
  intro h1 h2 h hlo
  by_cases hle : h ≤ 300
  · exact h1 h hlo hle
  · exact h2 h (by omega)

end OMA.R_arxiv_2505_04543_R1_H2_R1
