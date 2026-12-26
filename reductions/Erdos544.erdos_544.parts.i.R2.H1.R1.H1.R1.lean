import OMAReductions.R_Erdos544_erdos_544_parts_i_R2_H1_R1

/-!
Split H1 interval 4 ≤ d at d = 304.
-/

namespace OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1_H1_R1

open SimpleGraph Filter Finset

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 304 → ∀ᶠ k : ℕ in atTop,
    ∃ (o r m t b : ℕ) (G : SimpleGraph (Fin o))
      (L : Fin o → Fin m → Option (Fin r))
      (B : Fin t → Fin o → Finset (Fin m)) (c : Fin t → Fin o)
      (D : Finset (Fin t)) (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ),
    0 < m ∧ classicalRamsey 3 k + d + b ≤ o + 2*r + 3 ∧
    G.CliqueFree 3 ∧
    (∀ x y u v a, L x u = some a → L y v = some a → ¬ G.Adj x y) ∧
    (∀ s : Finset (Fin o ⊕ Fin r), s.card = k →
      (∀ x y, Sum.inl x ∈ s → Sum.inl y ∈ s → ¬ G.Adj x y) →
      ∃ i, Sum.inl (c i) ∈ s ∧ ∀ x u, u ∉ B i x →
        Sum.inl x ∈ s ∧ ∃ a, Sum.inr a ∈ s ∧ L x u = some a) ∧
    (∀ i, N i ⊆ D ∧ i ∉ N i) ∧
    (∀ i j, j ∈ D → i ≠ j → j ∉ N i → ∀ x, B i x = univ ∨ B i x ⊆ B j x) ∧
    (∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1)) ∧
    (∀ i, (↑(∏ x, (B i x).card) : ℚ) ≤
      p i * (∏ j ∈ N i, (1 - p j)) * ↑(m^o)) ∧
    (∑ i ∈ Dᶜ, p i) < (b : ℚ) + 1

def H2 : Prop :=
  ∀ d : ℕ, 304 < d → ∀ᶠ k : ℕ in atTop,
    ∃ (o r m t b : ℕ) (G : SimpleGraph (Fin o))
      (L : Fin o → Fin m → Option (Fin r))
      (B : Fin t → Fin o → Finset (Fin m)) (c : Fin t → Fin o)
      (D : Finset (Fin t)) (N : Fin t → Finset (Fin t)) (p : Fin t → ℚ),
    0 < m ∧ classicalRamsey 3 k + d + b ≤ o + 2*r + 3 ∧
    G.CliqueFree 3 ∧
    (∀ x y u v a, L x u = some a → L y v = some a → ¬ G.Adj x y) ∧
    (∀ s : Finset (Fin o ⊕ Fin r), s.card = k →
      (∀ x y, Sum.inl x ∈ s → Sum.inl y ∈ s → ¬ G.Adj x y) →
      ∃ i, Sum.inl (c i) ∈ s ∧ ∀ x u, u ∉ B i x →
        Sum.inl x ∈ s ∧ ∃ a, Sum.inr a ∈ s ∧ L x u = some a) ∧
    (∀ i, N i ⊆ D ∧ i ∉ N i) ∧
    (∀ i j, j ∈ D → i ≠ j → j ∉ N i → ∀ x, B i x = univ ∨ B i x ⊆ B j x) ∧
    (∀ i, 0 ≤ p i ∧ (i ∈ D → p i < 1)) ∧
    (∀ i, (↑(∏ x, (B i x).card) : ℚ) ≤
      p i * (∏ j ∈ N i, (1 - p j)) * ↑(m^o)) ∧
    (∑ i ∈ Dᶜ, p i) < (b : ℚ) + 1

theorem main : H1 → H2 → OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 304
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R1_H1_R1
