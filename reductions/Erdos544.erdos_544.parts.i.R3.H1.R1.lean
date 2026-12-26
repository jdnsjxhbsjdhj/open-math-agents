import OMAReductions.R_Erdos544_erdos_544_parts_i_R3

/-!
Split H1 at d = 300.
-/

namespace OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1

open SimpleGraph Filter

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∀ᶠ k : ℕ in atTop, ∃ (o r : ℕ) (C : SimpleGraph (Fin o))
    (N : Fin r → Finset (Fin o)) (F : Finset (Finset (Fin o))) (p : Finset (Fin o) → ℝ),
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ F, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∀ᶠ k : ℕ in atTop, ∃ (o r : ℕ) (C : SimpleGraph (Fin o))
    (N : Fin r → Finset (Fin o)) (F : Finset (Finset (Fin o))) (p : Finset (Fin o) → ℝ),
    classicalRamsey 3 k + d ≤ o + 2*r + 1 ∧ C.CliqueFree 3 ∧
    (∀ i, Cᶜ.IsClique ↑(N i)) ∧
    (∀ W ∈ F, 0 ≤ p W ∧ p W < 1 ∧
      2 ≤ (2 : ℝ)^W.card * p W *
        ∏ V ∈ (F.erase W).filter (fun V => ¬ Disjoint W V), (1 - p V)) ∧
    ∀ T : Finset (Fin o), Cᶜ.IsClique ↑T →
      T.card < k ∧
      (T.card + 1 = k → ∀ i, ∃ x ∈ T, x ∈ N i) ∧
      ∀ B : Finset (Fin r), T.card + B.card = k + 1 →
        (∃ x ∈ T, ∃ i ∈ B, x ∈ N i ∧ ∀ j, x ∈ N j → i = j) ∨
        ∃ W ∈ F, ∀ x ∈ W, x ∈ T ∧ ∃ i ∈ B, x ∈ N i

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R3.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_Erdos544_erdos_544_parts_i_R3_H1_R1
